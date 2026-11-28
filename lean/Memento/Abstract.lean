import Memento.Basic

/-!
# The abstract Memento filter

The filter is modelled as a multiset of *entries*. An entry remembers the low
`n` bits `v` of the hash of a key's prefix, together with the key's memento
`m`. It *covers* every key whose prefix hash agrees with `v` on those `n` bits
and whose memento is `m`.

This file proves, for an arbitrary hash function:

* `rangeWith_probe_iff`: a range query answers `true` exactly when some entry
  covers some key of the range;
* `Tracks.insert`, `Tracks.remove_state`: insertions and deletions maintain a
  one-to-one assignment of stored keys to entries covering them. For deletion
  this needs the rule "remove the covering entry with the longest
  fingerprint";
* `no_false_negatives` and `positive_is_collision` as corollaries.

Expansion does not appear here as an operation on entries, because it is the
identity on them: it only changes how many of an entry's known bits are used
as the table address (`State.expand`).
-/

namespace Memento

/-- What a stored key leaves behind: `n` known hash bits `v`, and a memento. -/
structure Entry where
  n : Nat
  v : Nat
  m : Nat
  deriving DecidableEq, Repr

/-- Filter parameters. The hash `h` is arbitrary: nothing below depends on it. -/
structure Params where
  /-- memento bits -/
  r : Nat
  /-- fingerprint bits of a freshly inserted entry -/
  f : Nat
  /-- hash of a prefix -/
  h : Nat → Nat

/-- `e` covers key `k`: the filter cannot tell `k` from the key `e` stands for. -/
def Entry.covers (P : Params) (e : Entry) (k : Nat) : Prop :=
  P.h (k / 2 ^ P.r) % 2 ^ e.n = e.v ∧ k % 2 ^ P.r = e.m

instance (P : Params) (e : Entry) (k : Nat) : Decidable (e.covers P k) := by
  unfold Entry.covers; infer_instance

/-- Does some entry match prefix `p` with a memento in `[a, b]`? -/
def probe (P : Params) (A : List Entry) (p a b : Nat) : Bool :=
  A.any fun e => decide (P.h p % 2 ^ e.n = e.v) && (decide (a ≤ e.m) && decide (e.m ≤ b))

theorem probe_iff (P : Params) (A : List Entry) (p a b : Nat) :
    probe P A p a b = true ↔ ∃ e ∈ A, P.h p % 2 ^ e.n = e.v ∧ a ≤ e.m ∧ e.m ≤ b := by
  simp [probe, List.any_eq_true]

/-- The range query, for any way `probe` of probing one prefix: the range
`[lo, hi]` is cut into the prefixes it touches; the first and the last are
probed with a restricted memento range, the ones in between with all mementos. -/
def rangeWith (r : Nat) (probe : Nat → Nat → Nat → Bool) (lo hi : Nat) : Bool :=
  if hi < lo then false
  else if lo / 2 ^ r = hi / 2 ^ r then probe (lo / 2 ^ r) (lo % 2 ^ r) (hi % 2 ^ r)
  else
    probe (lo / 2 ^ r) (lo % 2 ^ r) (2 ^ r - 1) || probe (hi / 2 ^ r) 0 (hi % 2 ^ r) ||
      (List.range' (lo / 2 ^ r + 1) (hi / 2 ^ r - lo / 2 ^ r - 1)).any fun p => probe p 0 (2 ^ r - 1)

/-- `rangeWith` probes every prefix of the range with the right memento bounds. -/
theorem rangeWith_iff (r : Nat) (probe : Nat → Nat → Nat → Bool) (lo hi : Nat) :
    rangeWith r probe lo hi = true ↔
      lo ≤ hi ∧ ∃ p, lo / 2 ^ r ≤ p ∧ p ≤ hi / 2 ^ r ∧
        probe p (if p = lo / 2 ^ r then lo % 2 ^ r else 0)
          (if p = hi / 2 ^ r then hi % 2 ^ r else 2 ^ r - 1) = true := by
  unfold rangeWith
  generalize 2 ^ r = R
  by_cases hlt : hi < lo
  · simp only [hlt, ite_true]
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; omega
  · simp only [hlt, ite_false]
    have hle : lo ≤ hi := Nat.le_of_not_lt hlt
    have hdiv : lo / R ≤ hi / R := Nat.div_le_div_right hle
    by_cases heq : lo / R = hi / R
    · simp only [heq, ite_true]
      constructor
      · intro h
        exact ⟨hle, hi / R, Nat.le_refl _, Nat.le_refl _, by simpa using h⟩
      · rintro ⟨_, p, h1, h2, h3⟩
        have hp : p = hi / R := by omega
        subst hp
        simpa using h3
    · simp only [heq, ite_false, Bool.or_eq_true, List.any_eq_true]
      constructor
      · rintro ((h | h) | ⟨p, hp, h⟩)
        · refine ⟨hle, lo / R, Nat.le_refl _, hdiv, ?_⟩
          simpa [heq] using h
        · refine ⟨hle, hi / R, hdiv, Nat.le_refl _, ?_⟩
          have : ¬ hi / R = lo / R := fun h => heq h.symm
          simpa [this] using h
        · rw [List.mem_range'_1] at hp
          refine ⟨hle, p, by omega, by omega, ?_⟩
          have h1 : ¬ p = lo / R := by omega
          have h2 : ¬ p = hi / R := by omega
          simpa [h1, h2] using h
      · rintro ⟨_, p, h1, h2, h3⟩
        by_cases hp1 : p = lo / R
        · subst hp1
          left; left
          simpa [heq] using h3
        · by_cases hp2 : p = hi / R
          · subst hp2
            left; right
            simpa [hp1] using h3
          · right
            refine ⟨p, ?_, by simpa [hp1, hp2] using h3⟩
            rw [List.mem_range'_1]
            omega

/-- **Characterization of range queries.** A range query answers `true`
exactly when some entry covers some key of the range. -/
theorem rangeWith_probe_iff (P : Params) (A : List Entry) (hA : ∀ e ∈ A, e.m < 2 ^ P.r)
    (lo hi : Nat) :
    rangeWith P.r (probe P A) lo hi = true ↔
      ∃ e ∈ A, ∃ k, lo ≤ k ∧ k ≤ hi ∧ e.covers P k := by
  rw [rangeWith_iff]
  have hR : 0 < 2 ^ P.r := Nat.two_pow_pos _
  simp only [probe_iff, Entry.covers]
  generalize 2 ^ P.r = R at *
  constructor
  · rintro ⟨_, p, hp1, hp2, e, he, hh, ha, hb⟩
    have hm := hA e he
    obtain ⟨hd, hmod⟩ := split_mk (R := R) p e.m hm
    refine ⟨e, he, p * R + e.m, ?_, ?_, ?_, hmod⟩
    · rw [le_iff_lex hR, hd, hmod]
      by_cases h : p = lo / R
      · right; exact ⟨h.symm, by simpa [h] using ha⟩
      · left; omega
    · rw [le_iff_lex hR, hd, hmod]
      by_cases h : p = hi / R
      · right; exact ⟨h, by simpa [h] using hb⟩
      · left; omega
    · rw [hd]; exact hh
  · rintro ⟨e, he, k, hk1, hk2, hh, hm⟩
    have h1 := (le_iff_lex hR lo k).mp hk1
    have h2 := (le_iff_lex hR k hi).mp hk2
    have hlt := Nat.mod_lt k hR
    refine ⟨Nat.le_trans hk1 hk2, k / R, by omega, by omega, e, he, hh, ?_, ?_⟩
    · split <;> omega
    · split <;> omega

/-! ## States and operations -/

/-- A filter state: the number of quotient bits and the stored entries. -/
structure State where
  q : Nat
  entries : List Entry

/-- The entry created by inserting `k` into a table with `q` quotient bits. -/
def fresh (P : Params) (q k : Nat) : Entry :=
  ⟨q + P.f, P.h (k / 2 ^ P.r) % 2 ^ (q + P.f), k % 2 ^ P.r⟩

theorem fresh_covers (P : Params) (q k : Nat) : (fresh P q k).covers P k := ⟨rfl, rfl⟩

def State.insert (P : Params) (s : State) (k : Nat) : State :=
  { s with entries := fresh P s.q k :: s.entries }

/-- An entry with the largest number of known bits, i.e. the longest fingerprint. -/
def longest : List Entry → Option Entry
  | [] => none
  | e :: es =>
    match longest es with
    | none => some e
    | some e' => if e'.n ≤ e.n then some e else some e'

theorem longest_spec {es : List Entry} {e : Entry} (h : longest es = some e) :
    e ∈ es ∧ ∀ e' ∈ es, e'.n ≤ e.n := by
  induction es generalizing e with
  | nil => simp [longest] at h
  | cons x xs ih =>
    unfold longest at h
    cases hx : longest xs with
    | none =>
      rw [hx] at h
      have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          unfold longest at hx
          split at hx
          · cases hx
          · split at hx <;> cases hx
      cases h
      subst hnil
      simp
    | some e' =>
      rw [hx] at h
      obtain ⟨hm, hmax⟩ := ih hx
      by_cases hle : e'.n ≤ x.n
      · simp only [hle, ite_true] at h
        cases h
        refine ⟨List.mem_cons_self, ?_⟩
        intro e'' he''
        rcases List.mem_cons.mp he'' with rfl | he''
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax e'' he'') hle
      · simp only [hle, ite_false] at h
        cases h
        refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
        intro e'' he''
        rcases List.mem_cons.mp he'' with rfl | he''
        · omega
        · exact hmax e'' he''

theorem longest_ne_none {es : List Entry} (h : es ≠ []) : ∃ e, longest es = some e := by
  cases es with
  | nil => exact absurd rfl h
  | cons x xs =>
    unfold longest
    cases longest xs with
    | none => exact ⟨x, rfl⟩
    | some e' =>
      by_cases hle : e'.n ≤ x.n
      · exact ⟨x, by simp [hle]⟩
      · exact ⟨e', by simp [hle]⟩

/-- Deletion: remove the covering entry with the longest fingerprint. -/
def State.remove (P : Params) (s : State) (k : Nat) : State :=
  match longest (s.entries.filter fun e => decide (e.covers P k)) with
  | none => s
  | some e => { s with entries := s.entries.erase e }

/-- Expansion is possible when every entry still has a fingerprint bit to give. -/
def State.canExpand (s : State) : Bool := s.entries.all fun e => decide (s.q < e.n)

/-- Expansion moves one bit of every entry from the fingerprint to the quotient.
The entries themselves do not change. -/
def State.expand (s : State) : State := { s with q := s.q + 1 }

/-! ## The coverage invariant -/

/-- `Tracks P S A`: the keys `S` and the entries `A` can be paired off so that
every key is covered by its entry. -/
def Tracks (P : Params) (S : List Nat) (A : List Entry) : Prop :=
  ∃ ps : List (Nat × Entry),
    (ps.map Prod.fst).Perm S ∧ (ps.map Prod.snd).Perm A ∧ ∀ p ∈ ps, p.2.covers P p.1

theorem Tracks.nil (P : Params) : Tracks P [] [] := ⟨[], by simp, by simp, by simp⟩

theorem Tracks.covered {P : Params} {S : List Nat} {A : List Entry} (hT : Tracks P S A)
    {k : Nat} (hk : k ∈ S) : ∃ e ∈ A, e.covers P k := by
  obtain ⟨ps, hS, hA, hc⟩ := hT
  obtain ⟨⟨k', e⟩, hmem, hfst⟩ := List.mem_map.mp (hS.mem_iff.mpr hk)
  simp only at hfst
  subst hfst
  exact ⟨e, hA.mem_iff.mp (List.mem_map.mpr ⟨_, hmem, rfl⟩), hc _ hmem⟩

theorem Tracks.witness {P : Params} {S : List Nat} {A : List Entry} (hT : Tracks P S A)
    {e : Entry} (he : e ∈ A) : ∃ k ∈ S, e.covers P k := by
  obtain ⟨ps, hS, hA, hc⟩ := hT
  obtain ⟨⟨k, e'⟩, hmem, hsnd⟩ := List.mem_map.mp (hA.mem_iff.mpr he)
  simp only at hsnd
  subst hsnd
  exact ⟨k, hS.mem_iff.mp (List.mem_map.mpr ⟨_, hmem, rfl⟩), hc _ hmem⟩

theorem Tracks.cons {P : Params} {S : List Nat} {A : List Entry} (hT : Tracks P S A)
    {k : Nat} {e : Entry} (h : e.covers P k) : Tracks P (k :: S) (e :: A) := by
  obtain ⟨ps, hS, hA, hc⟩ := hT
  refine ⟨(k, e) :: ps, hS.cons k, hA.cons e, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hc p hp

theorem Tracks.insert {P : Params} {S : List Nat} {s : State} (hT : Tracks P S s.entries)
    (k : Nat) : Tracks P (k :: S) (s.insert P k).entries :=
  hT.cons (fresh_covers P s.q k)

theorem map_erase_perm {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) {a : α}
    {l : List α} (h : a ∈ l) : ((l.erase a).map f).Perm ((l.map f).erase (f a)) := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x = a
    · subst hx; simp
    · have ha : a ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      have hfa : f a ∈ xs.map f := List.mem_map.mpr ⟨a, ha, rfl⟩
      simp only [List.erase_cons, List.map_cons, beq_iff_eq, hx, ite_false]
      by_cases hf : f x = f a
      · simp only [hf, ite_true]
        exact ((ih ha).cons (f a)).trans (List.perm_cons_erase hfa).symm
      · simp only [hf, ite_false]
        exact (ih ha).cons (f x)

/-- An entry with fewer known bits covers everything a compatible longer one covers. -/
theorem covers_of_longer {P : Params} {e1 e2 : Entry} {k z : Nat} (hle : e1.n ≤ e2.n)
    (h1 : e1.covers P k) (h2k : e2.covers P k) (h2z : e2.covers P z) : e1.covers P z := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2k
  obtain ⟨a3, b3⟩ := h2z
  refine ⟨?_, by omega⟩
  have hd : 2 ^ e1.n ∣ 2 ^ e2.n := Nat.pow_dvd_pow 2 hle
  have hz := Nat.mod_mod_of_dvd (P.h (z / 2 ^ P.r)) hd
  have hk := Nat.mod_mod_of_dvd (P.h (k / 2 ^ P.r)) hd
  rw [← hz, a3, ← a2, hk, a1]

/-- **Deletion preserves coverage**, provided the removed entry has the longest
fingerprint among the entries covering the deleted key. (Removing a shorter one
could strand another key that was relying on it.) -/
theorem Tracks.remove {P : Params} {S : List Nat} {A : List Entry} (hT : Tracks P S A)
    {k : Nat} (hk : k ∈ S) {e : Entry} (he : e ∈ A) (hcov : e.covers P k)
    (hmax : ∀ e' ∈ A, e'.covers P k → e'.n ≤ e.n) :
    Tracks P (S.erase k) (A.erase e) := by
  obtain ⟨ps, hS, hA, hc⟩ := hT
  obtain ⟨⟨k', ek⟩, hmem, hfst⟩ := List.mem_map.mp (hS.mem_iff.mpr hk)
  simp only at hfst
  subst hfst
  by_cases hek : ek = e
  · subst hek
    refine ⟨ps.erase (k', ek), ?_, ?_, ?_⟩
    · exact (map_erase_perm Prod.fst hmem).trans (hS.erase k')
    · exact (map_erase_perm Prod.snd hmem).trans (hA.erase ek)
    · intro p hp; exact hc p (List.mem_of_mem_erase hp)
  · obtain ⟨⟨z, e2⟩, hz, hsnd⟩ := List.mem_map.mp (hA.mem_iff.mpr he)
    simp only at hsnd
    subst hsnd
    have hne : (z, e2) ≠ (k', ek) := by
      intro h
      exact hek (Prod.mk.inj h).2.symm
    have hz' : (z, e2) ∈ ps.erase (k', ek) := (List.mem_erase_of_ne hne).mpr hz
    have hekA : ek ∈ ps.map Prod.snd := List.mem_map.mpr ⟨(k', ek), hmem, rfl⟩
    refine ⟨(z, ek) :: (ps.erase (k', ek)).erase (z, e2), ?_, ?_, ?_⟩
    · have h1 := map_erase_perm Prod.fst hz'
      have h2 := map_erase_perm Prod.fst hmem
      have hzmem : z ∈ (ps.erase (k', ek)).map Prod.fst := List.mem_map.mpr ⟨(z, e2), hz', rfl⟩
      exact ((h1.cons z).trans (List.perm_cons_erase hzmem).symm).trans (h2.trans (hS.erase k'))
    · have h1 := map_erase_perm Prod.snd hz'
      have h2 := map_erase_perm Prod.snd hmem
      have h3 := h2.erase e2
      have hekmem : ek ∈ (ps.map Prod.snd).erase e2 := (List.mem_erase_of_ne hek).mpr hekA
      have h5 := (List.perm_cons_erase hekmem).symm
      rw [List.erase_comm] at h3
      exact (((h1.trans h3).cons ek).trans h5).trans (hA.erase e2)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · have hkc := hc (k', ek) hmem
        have hzc := hc (z, e2) hz
        exact covers_of_longer (hmax ek (hA.mem_iff.mp hekA) hkc) hkc hcov hzc
      · exact hc p (List.mem_of_mem_erase (List.mem_of_mem_erase hp))

theorem Tracks.remove_state {P : Params} {S : List Nat} {s : State}
    (hT : Tracks P S s.entries) {k : Nat} (hk : k ∈ S) :
    Tracks P (S.erase k) (s.remove P k).entries := by
  obtain ⟨e0, he0, hc0⟩ := hT.covered hk
  have hne : (s.entries.filter fun e => decide (e.covers P k)) ≠ [] := by
    intro h
    have : e0 ∈ s.entries.filter fun e => decide (e.covers P k) := by
      simp [List.mem_filter, he0, hc0]
    rw [h] at this
    simp at this
  obtain ⟨e, hl⟩ := longest_ne_none hne
  obtain ⟨hmem, hmax⟩ := longest_spec hl
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  unfold State.remove
  rw [hl]
  refine hT.remove hk hmem.1 hmem.2 ?_
  intro e' he' hc'
  exact hmax e' (by simp [List.mem_filter, he', hc'])

/-! ## Well-formed states -/

/-- Every entry knows at least the quotient bits and at most `f` more, and its
fields are in range. -/
def State.WF (P : Params) (s : State) : Prop :=
  ∀ e ∈ s.entries, s.q ≤ e.n ∧ e.n ≤ s.q + P.f ∧ e.v < 2 ^ e.n ∧ e.m < 2 ^ P.r

theorem State.WF.insert {P : Params} {s : State} (h : s.WF P) (k : Nat) : (s.insert P k).WF P := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨Nat.le_add_right _ _, Nat.le_refl _, Nat.mod_lt _ (Nat.two_pow_pos _),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  · exact h e he

theorem State.WF.remove {P : Params} {s : State} (h : s.WF P) (k : Nat) : (s.remove P k).WF P := by
  unfold State.remove
  split
  · exact h
  · intro e he
    exact h e (List.mem_of_mem_erase he)

theorem State.WF.expand {P : Params} {s : State} (h : s.WF P) (hc : s.canExpand = true) :
    s.expand.WF P := by
  intro e he
  have h1 := h e he
  have h2 : s.q < e.n := by
    simp only [State.canExpand, List.all_eq_true, decide_eq_true_eq] at hc
    exact hc e he
  simp only [State.expand]
  omega

/-! ## Guarantees of the abstract filter -/

/-- **No false negatives.** If a tracked key lies in the range, the query says so. -/
theorem no_false_negatives {P : Params} {S : List Nat} {A : List Entry} (hT : Tracks P S A)
    (hA : ∀ e ∈ A, e.m < 2 ^ P.r) {k lo hi : Nat} (hk : k ∈ S) (hlo : lo ≤ k) (hhi : k ≤ hi) :
    rangeWith P.r (probe P A) lo hi = true := by
  obtain ⟨e, he, hc⟩ := hT.covered hk
  exact (rangeWith_probe_iff P A hA lo hi).mpr ⟨e, he, k, hlo, hhi, hc⟩

/-- **Positives are hash collisions.** If the query answers `true`, some key `x`
of the range is indistinguishable from a stored key `k`: equal mementos, and
prefix hashes agreeing on the `n` bits the entry kept. -/
theorem positive_is_collision {P : Params} {S : List Nat} {A : List Entry} (hT : Tracks P S A)
    (hA : ∀ e ∈ A, e.m < 2 ^ P.r) {lo hi : Nat}
    (hq : rangeWith P.r (probe P A) lo hi = true) :
    ∃ e ∈ A, ∃ k ∈ S, ∃ x, lo ≤ x ∧ x ≤ hi ∧ x % 2 ^ P.r = k % 2 ^ P.r ∧
      P.h (x / 2 ^ P.r) % 2 ^ e.n = P.h (k / 2 ^ P.r) % 2 ^ e.n := by
  obtain ⟨e, he, x, hlo, hhi, hx⟩ := (rangeWith_probe_iff P A hA lo hi).mp hq
  obtain ⟨k, hk, hkc⟩ := hT.witness he
  exact ⟨e, he, k, hk, x, hlo, hhi, hx.2.trans hkc.2.symm, hx.1.trans hkc.1.symm⟩

end Memento
