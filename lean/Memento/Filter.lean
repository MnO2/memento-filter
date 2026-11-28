import Memento.Abstract
import Memento.Box
import Memento.Layout

/-!
# The physical filter and its correctness

This file connects the three layers:

* `table P s` is the *canonical table* of a state: entries are grouped by
  quotient into runs, within a run by fingerprint field into keepsake boxes
  (`boxesOf`), boxes are encoded into slots (`Box.encode`) and runs are laid out
  with rank-and-select metadata (`layout`). The Rust implementation maintains
  exactly this table incrementally; the differential tests compare the two bit
  for bit.
* `physProbe` answers a probe from the table alone, the way the implementation
  does: locate the run by rank and select, parse its boxes, compare fingerprint
  fields, query the matching boxes.
* `physProbe_table` proves that this equals the abstract `probe`, and the
  theorems at the end lift the abstract guarantees to the physical filter over
  arbitrary sequences of operations.
-/

namespace Memento

/-! ## Fingerprint fields -/

/-- Number of trailing zero bits (0 for 0). -/
def ctz (n : Nat) : Nat :=
  if _h : n = 0 ∨ n % 2 = 1 then 0 else ctz (n / 2) + 1
termination_by n
decreasing_by omega

theorem ctz_odd_mul (b a : Nat) : ctz ((2 * b + 1) * 2 ^ a) = a := by
  induction a with
  | zero =>
    rw [ctz]
    simp
  | succ a ih =>
    have hX : 0 < (2 * b + 1) * 2 ^ a := Nat.mul_pos (by omega) (Nat.two_pow_pos a)
    have hn : (2 * b + 1) * 2 ^ (a + 1) = (2 * b + 1) * 2 ^ a * 2 := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [ctz, hn]
    have hc : ¬ ((2 * b + 1) * 2 ^ a * 2 = 0 ∨ (2 * b + 1) * 2 ^ a * 2 % 2 = 1) := by omega
    simp only [hc, ↓reduceDIte]
    have hdiv : (2 * b + 1) * 2 ^ a * 2 / 2 = (2 * b + 1) * 2 ^ a := by omega
    rw [hdiv, ih]

/-- The field stored for entry `e` in a table with `q` quotient bits: the bits
of `e.v` above the quotient, a marker bit, then one zero per fingerprint bit the
entry has already given up to expansions. -/
def phiOf (f q : Nat) (e : Entry) : Nat := (2 * (e.v / 2 ^ q) + 1) * 2 ^ (f - (e.n - q))

/-- The field a hash value `x` would get if inserted now. -/
def freshField (f q x : Nat) : Nat := 2 * (x / 2 ^ q % 2 ^ f) + 1

/-- Does the stored field `phi` agree with the query field `qf` on the bits
`phi` still has? (`(qf << ctz phi) & mask == phi` in the implementation.) -/
def fieldMatches (f qf phi : Nat) : Bool := decide (qf * 2 ^ ctz phi % 2 ^ (f + 1) = phi)

theorem odd_mod_two_mul (x y : Nat) (hy : 0 < y) : (2 * x + 1) % (2 * y) = 2 * (x % y) + 1 := by
  have h1 := Nat.div_add_mod x y
  have h2 := Nat.mod_lt x hy
  have h3 : 2 * x + 1 = (2 * (x % y) + 1) + 2 * y * (x / y) := by
    rw [Nat.mul_assoc]
    omega
  rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem fieldMatches_iff (f L hfp bits : Nat) (hL : L ≤ f) :
    fieldMatches f (2 * hfp + 1) ((2 * bits + 1) * 2 ^ (f - L)) = true ↔ hfp % 2 ^ L = bits := by
  unfold fieldMatches
  rw [ctz_odd_mul, decide_eq_true_eq]
  have hpow : 2 ^ (f + 1) = 2 ^ (L + 1) * 2 ^ (f - L) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.mul_mod_mul_right, h2, odd_mod_two_mul _ _ (Nat.two_pow_pos L)]
  constructor
  · intro h
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (f - L)) h
    omega
  · intro h; rw [h]

theorem mod_pow_add_iff (x v q L : Nat) :
    (x % 2 ^ q = v % 2 ^ q ∧ x / 2 ^ q % 2 ^ L = v / 2 ^ q) ↔ x % 2 ^ (q + L) = v := by
  rw [Nat.pow_add]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_mul, h1, h2]
    exact Nat.mod_add_div v (2 ^ q)
  · intro h
    subst h
    exact ⟨by rw [Nat.mod_mul_right_mod], by rw [Nat.mod_mul_right_div_self]⟩

/-- **Quotient plus field identify exactly the covered hashes.** A hash value
`x` lands in the entry's run and matches its field iff it agrees with the
entry on all `n` known bits. -/
theorem match_iff (f q n v x : Nat) (hq : q ≤ n) (hn : n ≤ q + f) :
    (x % 2 ^ q = v % 2 ^ q ∧
        fieldMatches f (freshField f q x) ((2 * (v / 2 ^ q) + 1) * 2 ^ (f - (n - q))) = true) ↔
      x % 2 ^ n = v := by
  obtain ⟨L, rfl⟩ : ∃ L, n = q + L := ⟨n - q, by omega⟩
  have hL : L ≤ f := by omega
  rw [Nat.add_sub_cancel_left]
  unfold freshField
  rw [fieldMatches_iff f L _ _ hL, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hL)]
  exact mod_pow_add_iff x v q L

/-! ## Grouping entries into boxes -/

def insertSorted (m : Nat) : List Nat → List Nat
  | [] => [m]
  | x :: xs => if m ≤ x then m :: x :: xs else x :: insertSorted m xs

/-- Adds memento `m` under field `phi`, keeping fields in ascending order. -/
def insertBox (phi m : Nat) : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => [(phi, [m])]
  | (p, ms) :: bs =>
    if phi < p then (phi, [m]) :: (p, ms) :: bs
    else if phi = p then (p, insertSorted m ms) :: bs
    else (p, ms) :: insertBox phi m bs

/-- Groups `(field, memento)` pairs by field. -/
def boxesOf : List (Nat × Nat) → List (Nat × List Nat)
  | [] => []
  | (phi, m) :: es => insertBox phi m (boxesOf es)

theorem mem_insertSorted (m x : Nat) (l : List Nat) : x ∈ insertSorted m l ↔ x = m ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp
    · simp [ih, or_left_comm]

theorem insertSorted_ne_nil (m : Nat) (l : List Nat) : insertSorted m l ≠ [] := by
  cases l with
  | nil => simp [insertSorted]
  | cons y ys =>
    simp only [insertSorted]
    split <;> simp

theorem insertSorted_sorted (m : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    (insertSorted m l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · rename_i hle
      rw [List.pairwise_cons]
      refine ⟨?_, h⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hle
      · exact Nat.le_trans hle (List.rel_of_pairwise_cons h hx)
    · rename_i hnle
      rw [List.pairwise_cons]
      refine ⟨?_, ih (List.Pairwise.of_cons h)⟩
      intro x hx
      rcases (mem_insertSorted m x ys).mp hx with rfl | hx
      · omega
      · exact List.rel_of_pairwise_cons h hx

theorem inBoxes_cons (a : Nat) (b : List Nat) (bs : List (Nat × List Nat)) (p x : Nat) :
    (∃ ms, (p, ms) ∈ (a, b) :: bs ∧ x ∈ ms) ↔
      (p = a ∧ x ∈ b) ∨ ∃ ms, (p, ms) ∈ bs ∧ x ∈ ms := by
  constructor
  · rintro ⟨ms, hmem, hx⟩
    rcases List.mem_cons.mp hmem with h | h
    · left
      cases h
      exact ⟨rfl, hx⟩
    · right; exact ⟨ms, h, hx⟩
  · rintro (⟨rfl, hx⟩ | ⟨ms, h, hx⟩)
    · exact ⟨b, List.mem_cons_self, hx⟩
    · exact ⟨ms, List.mem_cons_of_mem _ h, hx⟩

theorem insertBox_spec (phi m : Nat) (bs : List (Nat × List Nat)) (p x : Nat) :
    (∃ ms, (p, ms) ∈ insertBox phi m bs ∧ x ∈ ms) ↔
      (p = phi ∧ x = m) ∨ ∃ ms, (p, ms) ∈ bs ∧ x ∈ ms := by
  induction bs with
  | nil =>
    rw [show insertBox phi m [] = [(phi, [m])] from rfl, inBoxes_cons]
    simp
  | cons b bs ih =>
    obtain ⟨p', ms'⟩ := b
    simp only [insertBox]
    split
    · rw [inBoxes_cons]; simp
    · split
      · rename_i heq
        subst heq
        rw [inBoxes_cons, inBoxes_cons, mem_insertSorted]
        constructor
        · rintro (⟨h1, h2 | h2⟩ | h)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
          · exact Or.inl ⟨h1, Or.inl h2⟩
          · exact Or.inl ⟨h1, Or.inr h2⟩
          · exact Or.inr h
      · rw [inBoxes_cons, ih, inBoxes_cons]
        exact or_left_comm

/-- The boxes hold exactly the given pairs. -/
theorem boxesOf_spec (es : List (Nat × Nat)) (p x : Nat) :
    (∃ ms, (p, ms) ∈ boxesOf es ∧ x ∈ ms) ↔ (p, x) ∈ es := by
  induction es with
  | nil => simp [boxesOf]
  | cons e es ih =>
    obtain ⟨phi, m⟩ := e
    simp only [boxesOf]
    rw [insertBox_spec, ih]
    simp [List.mem_cons, Prod.mk.injEq]

theorem insertBox_inv (phi m : Nat) (bs : List (Nat × List Nat))
    (h : ∀ b ∈ bs, b.2 ≠ [] ∧ b.2.Pairwise (· ≤ ·)) :
    ∀ b ∈ insertBox phi m bs, b.2 ≠ [] ∧ b.2.Pairwise (· ≤ ·) := by
  induction bs with
  | nil =>
    intro b hb
    simp only [insertBox, List.mem_singleton] at hb
    subst hb
    simp
  | cons b0 bs ih =>
    obtain ⟨p', ms'⟩ := b0
    have h0 := h (p', ms') List.mem_cons_self
    have hrest : ∀ b ∈ bs, b.2 ≠ [] ∧ b.2.Pairwise (· ≤ ·) :=
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    intro b hb
    simp only [insertBox] at hb
    split at hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · exact h b hb
    · split at hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨insertSorted_ne_nil _ _, insertSorted_sorted _ _ h0.2⟩
        · exact hrest b hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact h0
        · exact ih hrest b hb

/-- Every box is non-empty and sorted. -/
theorem boxesOf_inv (es : List (Nat × Nat)) :
    ∀ b ∈ boxesOf es, b.2 ≠ [] ∧ b.2.Pairwise (· ≤ ·) := by
  induction es with
  | nil => simp [boxesOf]
  | cons e es ih =>
    obtain ⟨phi, m⟩ := e
    exact insertBox_inv phi m _ ih

/-! ## The canonical table -/

/-- Slot width: fingerprint bits, marker bit, memento bits. -/
def slotBits (P : Params) : Nat := P.f + 1 + P.r

/-- The `(field, memento)` pairs of the entries whose quotient is `j`. -/
def pairsAt (P : Params) (s : State) (j : Nat) : List (Nat × Nat) :=
  (s.entries.filter fun e => e.v % 2 ^ s.q == j).map fun e => (phiOf P.f s.q e, e.m)

/-- The keepsake boxes of quotient `j`, ordered by field. -/
def boxesAt (P : Params) (s : State) (j : Nat) : List (Nat × Box) :=
  (boxesOf (pairsAt P s j)).map fun b => (b.1, Box.ofList b.2)

/-- The slots of the run of quotient `j`. -/
def runAt (P : Params) (s : State) (j : Nat) : List Nat :=
  (boxesAt P s j).flatMap fun b => b.2.encode P.r (slotBits P) b.1

/-- **The canonical table** of a state. -/
def table (P : Params) (s : State) : Table :=
  layout ((List.range (2 ^ s.q)).map (runAt P s))

/-- A probe answered from the table: find the run of the prefix's quotient,
parse its boxes, and query those whose field matches. -/
def physProbe (P : Params) (q : Nat) (T : Table) (p a b : Nat) : Bool :=
  if T.occ[P.h p % 2 ^ q]? = some true then
    (parseRun P.r (slotBits P) (T.run (P.h p % 2 ^ q)).length (T.run (P.h p % 2 ^ q))).any
      fun bx => fieldMatches P.f (freshField P.f q (P.h p)) bx.1 && bx.2.query a b
  else false

theorem boxesAt_wf (P : Params) (s : State) (hwf : s.WF P) (j : Nat) :
    ∀ b ∈ boxesAt P s j, 0 < b.1 ∧ b.2.WF P.r := by
  intro b hb
  obtain ⟨⟨phi, ms⟩, hmem, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hne, hsorted⟩ := boxesOf_inv _ _ hmem
  simp only at hne hsorted ⊢
  have hfrom : ∀ x ∈ ms, ∃ e ∈ s.entries, phiOf P.f s.q e = phi ∧ e.m = x := by
    intro x hx
    have hp := (boxesOf_spec _ phi x).mp ⟨ms, hmem, hx⟩
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hp
    exact ⟨e, (List.mem_filter.mp he).1, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
  constructor
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ms hne
    obtain ⟨e, _, hphi, _⟩ := hfrom x hx
    rw [← hphi]
    exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  · apply Box.ofList_WF ms hne hsorted
    intro x hx
    obtain ⟨e, he, _, hm⟩ := hfrom x hx
    rw [← hm]
    exact (hwf e he).2.2.2

/-- Querying the boxes of the prefix's quotient is the abstract probe. -/
theorem boxesAt_any (P : Params) (s : State) (hwf : s.WF P) (p a b : Nat) :
    ((boxesAt P s (P.h p % 2 ^ s.q)).any fun bx =>
        fieldMatches P.f (freshField P.f s.q (P.h p)) bx.1 && bx.2.query a b) =
      probe P s.entries p a b := by
  rw [Bool.eq_iff_iff, probe_iff]
  simp only [List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨bx, hbx, hfm, hquery⟩
    obtain ⟨⟨phi, ms⟩, hmem, rfl⟩ := List.mem_map.mp hbx
    obtain ⟨hne, hsorted⟩ := boxesOf_inv _ _ hmem
    simp only at hne hsorted hfm hquery
    rw [Box.query_eq _ _ _ (by rw [Box.ofList_mementos ms hne]; exact hsorted),
      Box.ofList_mementos ms hne, List.any_eq_true] at hquery
    obtain ⟨x, hx, hin⟩ := hquery
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hin
    have hp := (boxesOf_spec _ phi x).mp ⟨ms, hmem, hx⟩
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hp
    obtain ⟨he, hquot⟩ := List.mem_filter.mp he
    have hphi : phiOf P.f s.q e = phi := (Prod.mk.inj heq).1
    have hm : e.m = x := (Prod.mk.inj heq).2
    have hquot' : P.h p % 2 ^ s.q = e.v % 2 ^ s.q :=
      (by simpa using hquot : e.v % 2 ^ s.q = P.h p % 2 ^ s.q).symm
    obtain ⟨h1, h2, -, -⟩ := hwf e he
    refine ⟨e, he, ?_, by omega, by omega⟩
    refine (match_iff P.f s.q e.n e.v (P.h p) h1 h2).mp ⟨hquot', ?_⟩
    rw [← hphi] at hfm
    exact hfm
  · rintro ⟨e, he, hh, ha, hb⟩
    obtain ⟨h1, h2, -, -⟩ := hwf e he
    obtain ⟨hquot, hfm⟩ := (match_iff P.f s.q e.n e.v (P.h p) h1 h2).mpr hh
    have hpair : (phiOf P.f s.q e, e.m) ∈ pairsAt P s (P.h p % 2 ^ s.q) := by
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
      simpa using hquot.symm
    obtain ⟨ms, hmem, hx⟩ := (boxesOf_spec _ _ _).mpr hpair
    obtain ⟨hne, hsorted⟩ := boxesOf_inv _ _ hmem
    simp only at hne hsorted
    refine ⟨(phiOf P.f s.q e, Box.ofList ms), List.mem_map.mpr ⟨_, hmem, rfl⟩, hfm, ?_⟩
    simp only
    rw [Box.query_eq _ _ _ (by rw [Box.ofList_mementos ms hne]; exact hsorted),
      Box.ofList_mementos ms hne, List.any_eq_true]
    exact ⟨e.m, hx, by simp [inRange, ha, hb]⟩

theorem length_le_flatMap {α β : Type} (f : α → List β) (l : List α)
    (h : ∀ a ∈ l, 0 < (f a).length) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem boxesAt_length_le (P : Params) (s : State) (j : Nat) :
    (boxesAt P s j).length ≤ (runAt P s j).length :=
  length_le_flatMap _ _ fun _ _ => Box.encode_length_pos _ _ _ _

/-- **The table is decoded correctly.** A probe answered from the canonical
table (rank/select, box parsing, field matching, box query) equals the abstract
probe on the entries. -/
theorem physProbe_table (P : Params) (hr : 0 < P.r) (s : State) (hwf : s.WF P) (p a b : Nat) :
    physProbe P s.q (table P s) p a b = probe P s.entries p a b := by
  rw [← boxesAt_any P s hwf p a b]
  have hjlt : P.h p % 2 ^ s.q < 2 ^ s.q := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hget : ((List.range (2 ^ s.q)).map (runAt P s))[P.h p % 2 ^ s.q]? =
      some (runAt P s (P.h p % 2 ^ s.q)) := by
    simp [hjlt]
  have hocc := layout_occ _ _ _ hget
  have hlen := boxesAt_length_le P s (P.h p % 2 ^ s.q)
  unfold physProbe table
  rw [hocc]
  by_cases hrun : runAt P s (P.h p % 2 ^ s.q) = []
  · have hb : boxesAt P s (P.h p % 2 ^ s.q) = [] := by
      rw [hrun] at hlen
      exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [hrun, hb]
  · have hne : (!(runAt P s (P.h p % 2 ^ s.q)).isEmpty) = true := by
      cases h : runAt P s (P.h p % 2 ^ s.q) with
      | nil => exact absurd h hrun
      | cons _ _ => rfl
    rw [hne, layout_run _ _ _ hget hrun]
    simp only [ite_true]
    have hparse : parseRun P.r (slotBits P) (runAt P s (P.h p % 2 ^ s.q)).length
        (runAt P s (P.h p % 2 ^ s.q)) = boxesAt P s (P.h p % 2 ^ s.q) :=
      parseRun_encode hr (by unfold slotBits; omega) _ (boxesAt_wf P s hwf _) _ hlen
    rw [hparse]

/-! ## The filter -/

/-- A range query answered from a table with `q` quotient bits. -/
def queryOn (P : Params) (q : Nat) (T : Table) (lo hi : Nat) : Bool :=
  rangeWith P.r (physProbe P q T) lo hi

/-- A range query answered from the canonical table of a state. -/
def query (P : Params) (s : State) (lo hi : Nat) : Bool := queryOn P s.q (table P s) lo hi

/-- The query as the implementation runs it: a range touching `cap` or more
additional prefixes is not probed and answers `true` for a non-empty filter. -/
def queryCappedOn (P : Params) (cap q : Nat) (nonempty : Bool) (T : Table) (lo hi : Nat) : Bool :=
  if hi < lo then false
  else if lo / 2 ^ P.r ≠ hi / 2 ^ P.r ∧ cap ≤ hi / 2 ^ P.r - lo / 2 ^ P.r then nonempty
  else queryOn P q T lo hi

def queryCapped (P : Params) (cap : Nat) (s : State) (lo hi : Nat) : Bool :=
  queryCappedOn P cap s.q (!s.entries.isEmpty) (table P s) lo hi

/-- **Exact characterization of the physical filter's answers.** -/
theorem query_iff (P : Params) (hr : 0 < P.r) (s : State) (hwf : s.WF P) (lo hi : Nat) :
    query P s lo hi = true ↔ ∃ e ∈ s.entries, ∃ k, lo ≤ k ∧ k ≤ hi ∧ e.covers P k := by
  unfold query queryOn
  have : physProbe P s.q (table P s) = probe P s.entries := by
    funext p a b
    exact physProbe_table P hr s hwf p a b
  rw [this]
  exact rangeWith_probe_iff P s.entries (fun e he => (hwf e he).2.2.2) lo hi

/-- The operations of the filter. -/
inductive Op where
  | insert (k : Nat)
  | remove (k : Nat)
  | expand

/-- One operation on a state together with the multiset of keys it holds.
Removing a key that is not present is outside the filter's contract (as for
every fingerprint filter) and is modelled as a no-op. -/
def step (P : Params) : State × List Nat → Op → State × List Nat
  | (s, S), .insert k => (s.insert P k, k :: S)
  | (s, S), .remove k => if k ∈ S then (s.remove P k, S.erase k) else (s, S)
  | (s, S), .expand => if s.canExpand then (s.expand, S) else (s, S)

/-- Runs a sequence of operations on an empty filter with `q0` quotient bits. -/
def exec (P : Params) (q0 : Nat) (ops : List Op) : State × List Nat :=
  ops.foldl (step P) (⟨q0, []⟩, [])

theorem step_inv (P : Params) (st : State × List Nat) (op : Op)
    (h : st.1.WF P ∧ Tracks P st.2 st.1.entries) :
    (step P st op).1.WF P ∧ Tracks P (step P st op).2 (step P st op).1.entries := by
  obtain ⟨s, S⟩ := st
  obtain ⟨hwf, hT⟩ := h
  cases op with
  | insert k => exact ⟨hwf.insert k, hT.insert k⟩
  | remove k =>
    simp only [step]
    split
    · rename_i hk
      exact ⟨hwf.remove k, hT.remove_state hk⟩
    · exact ⟨hwf, hT⟩
  | expand =>
    simp only [step]
    split
    · rename_i hc
      exact ⟨hwf.expand hc, hT⟩
    · exact ⟨hwf, hT⟩

theorem foldl_inv (P : Params) (ops : List Op) (st : State × List Nat)
    (h : st.1.WF P ∧ Tracks P st.2 st.1.entries) :
    (ops.foldl (step P) st).1.WF P ∧
      Tracks P (ops.foldl (step P) st).2 (ops.foldl (step P) st).1.entries := by
  induction ops generalizing st with
  | nil => exact h
  | cons op ops ih => exact ih _ (step_inv P st op h)

/-- Every reachable state is well formed and tracks its keys. -/
theorem exec_inv (P : Params) (q0 : Nat) (ops : List Op) :
    (exec P q0 ops).1.WF P ∧ Tracks P (exec P q0 ops).2 (exec P q0 ops).1.entries :=
  foldl_inv P ops _ ⟨fun _ h => by simp at h, Tracks.nil P⟩

/-- **No false negatives.** After any sequence of insertions, deletions of
present keys and expansions, a range containing a stored key is reported. -/
theorem filter_no_false_negatives (P : Params) (hr : 0 < P.r) (q0 : Nat) (ops : List Op)
    {k lo hi : Nat} (hk : k ∈ (exec P q0 ops).2) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    query P (exec P q0 ops).1 lo hi = true := by
  obtain ⟨hwf, hT⟩ := exec_inv P q0 ops
  obtain ⟨e, he, hc⟩ := hT.covered hk
  exact (query_iff P hr _ hwf lo hi).mpr ⟨e, he, k, hlo, hhi, hc⟩

/-- The capped query has no false negatives either. -/
theorem filter_no_false_negatives_capped (P : Params) (hr : 0 < P.r) (cap q0 : Nat)
    (ops : List Op) {k lo hi : Nat} (hk : k ∈ (exec P q0 ops).2) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    queryCapped P cap (exec P q0 ops).1 lo hi = true := by
  unfold queryCapped queryCappedOn
  have hle : ¬ hi < lo := by omega
  simp only [hle, ite_false]
  split
  · obtain ⟨-, hT⟩ := exec_inv P q0 ops
    obtain ⟨e, he, -⟩ := hT.covered hk
    cases h : (exec P q0 ops).1.entries with
    | nil => rw [h] at he; simp at he
    | cons _ _ => rfl
  · exact filter_no_false_negatives P hr q0 ops hk hlo hhi

/-- **False positives are hash collisions.** If the filter reports a range,
then some key `x` of the range collides with a stored key `k`: they have the
same memento, and their prefix hashes agree on `n` bits, where `n` is at least
the current number of quotient bits. -/
theorem filter_positive_is_collision (P : Params) (hr : 0 < P.r) (q0 : Nat) (ops : List Op)
    {lo hi : Nat} (hq : query P (exec P q0 ops).1 lo hi = true) :
    ∃ k ∈ (exec P q0 ops).2, ∃ x, lo ≤ x ∧ x ≤ hi ∧ x % 2 ^ P.r = k % 2 ^ P.r ∧
      ∃ n, (exec P q0 ops).1.q ≤ n ∧
        P.h (x / 2 ^ P.r) % 2 ^ n = P.h (k / 2 ^ P.r) % 2 ^ n := by
  obtain ⟨hwf, hT⟩ := exec_inv P q0 ops
  obtain ⟨e, he, x, hlo, hhi, hx⟩ := (query_iff P hr _ hwf lo hi).mp hq
  obtain ⟨k, hk, hkc⟩ := hT.witness he
  exact ⟨k, hk, x, hlo, hhi, hx.2.trans hkc.2.symm, e.n, (hwf e he).1, hx.1.trans hkc.1.symm⟩

end Memento
