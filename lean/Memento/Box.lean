import Memento.Basic

/-!
# Keepsake boxes and their slot encoding

A keepsake box holds the mementos of all entries sharing a fingerprint. This
file defines how a box is written into `W`-bit slots (`Box.encode`), how a run
of slots is read back (`parseBox`, `parseRun`), and proves that reading inverts
writing (`parseRun_encode`). It also proves the query shortcut used by the
implementation (`Box.query_eq`).

Slot layout, for memento width `r` and a non-zero fingerprint field `phi`:

* one memento:            `[phi·2^r + m]`
* two, `m0 < m1`:          `[phi·2^r + m0] [m1]`
* otherwise (`mn ≤ mx`):   `[phi·2^r + mx] [mn]` followed by a *tail*: the count
  of remaining mementos and those mementos, as `r`-bit cells packed
  contiguously into the following slots.

A slot whose value is below `2^r` has fingerprint field zero and can only be the
second slot of a box, which is what makes parsing unambiguous.
-/

namespace Memento

/-! ## Positional packing -/

/-- Little-endian value of a digit list in base `b`. -/
def pack (b : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => c + b * pack b cs

/-- The `n` low base-`b` digits of `x`. -/
def unpack (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % b :: unpack b n (x / b)

@[simp] theorem unpack_length (b n x : Nat) : (unpack b n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [unpack, ih]

theorem unpack_pack (b : Nat) (cs : List Nat) (h : ∀ c ∈ cs, c < b) :
    unpack b cs.length (pack b cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : c < b := h c List.mem_cons_self
    have hb : 0 < b := by omega
    simp only [List.length_cons, unpack, pack]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ hb,
      Nat.div_eq_of_lt hc, Nat.zero_add, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem pack_lt (b : Nat) (cs : List Nat) (h : ∀ c ∈ cs, c < b) : pack b cs < b ^ cs.length := by
  induction cs with
  | nil => simp [pack]
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have ih' := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    have h1 : b * (pack b cs + 1) ≤ b * b ^ cs.length := Nat.mul_le_mul_left b ih'
    rw [Nat.mul_add, Nat.mul_one] at h1
    simp only [pack, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (b ^ cs.length) b]
    omega

theorem pack_append (b : Nat) (xs ys : List Nat) :
    pack b (xs ++ ys) = pack b xs + b ^ xs.length * pack b ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.cons_append, pack, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm b (b ^ xs.length)]

theorem pack_unpack (b n x : Nat) (h : x < b ^ n) : pack b (unpack b n x) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst this; rfl
  | succ n ih =>
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; simp at h
      · exact hb
    have hx : x / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb]
      rwa [Nat.pow_succ] at h
    simp only [unpack, pack]
    rw [ih (x / b) hx]
    exact Nat.mod_add_div x b

theorem unpack_mod (b n x : Nat) : unpack b n (x % b ^ n) = unpack b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [unpack]
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem unpack_add (b n1 n2 x : Nat) :
    unpack b (n1 + n2) x = unpack b n1 x ++ unpack b n2 (x / b ^ n1) := by
  induction n1 generalizing x with
  | zero => simp [unpack]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [unpack, List.cons_append]
    rw [ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-! ## Tails: `r`-bit cells packed into `W`-bit slots -/

/-- Number of `W`-bit slots needed for `ncells` cells of `r` bits. -/
def tailSlots (r W ncells : Nat) : Nat := (r * ncells + W - 1) / W

/-- Write cells as a bit stream and cut it into slots. -/
def encodeTail (r W : Nat) (cells : List Nat) : List Nat :=
  unpack (2 ^ W) (tailSlots r W cells.length) (pack (2 ^ r) cells)

/-- Read slots as a bit stream and cut it into all the complete cells it holds. -/
def recell (r W : Nat) (slots : List Nat) : List Nat :=
  unpack (2 ^ r) (W * slots.length / r) (pack (2 ^ W) slots)

theorem tailSlots_spec (r W n : Nat) (hW : 0 < W) : r * n ≤ W * tailSlots r W n := by
  unfold tailSlots
  have h1 := Nat.div_add_mod (r * n + W - 1) W
  have h2 := Nat.mod_lt (r * n + W - 1) hW
  omega

/-- The cells of a tail can be read back from the slot stream, whatever follows. -/
theorem recell_encodeTail {r W : Nat} (hr : 0 < r) (hW : 0 < W) (cells more : List Nat)
    (hc : ∀ c ∈ cells, c < 2 ^ r) :
    ∃ junk, recell r W (encodeTail r W cells ++ more) = cells ++ junk := by
  have hspec := tailSlots_spec r W cells.length hW
  have hN : pack (2 ^ r) cells < (2 ^ r) ^ cells.length := pack_lt _ _ hc
  have hpow : (2 ^ r) ^ cells.length ≤ (2 ^ W) ^ tailSlots r W cells.length := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hspec
  have hpk : pack (2 ^ W) (encodeTail r W cells ++ more) =
      pack (2 ^ r) cells + (2 ^ W) ^ tailSlots r W cells.length * pack (2 ^ W) more := by
    rw [pack_append]
    unfold encodeTail
    rw [unpack_length, pack_unpack _ _ _ (Nat.lt_of_lt_of_le hN hpow)]
  have hlen : cells.length ≤ W * (encodeTail r W cells ++ more).length / r := by
    rw [Nat.le_div_iff_mul_le hr, List.length_append]
    unfold encodeTail
    rw [unpack_length, Nat.mul_add, Nat.mul_comm cells.length r]
    omega
  have hmod : pack (2 ^ W) (encodeTail r W cells ++ more) % (2 ^ r) ^ cells.length =
      pack (2 ^ r) cells := by
    rw [hpk]
    have hd : (2 ^ W) ^ tailSlots r W cells.length =
        (2 ^ r) ^ cells.length * 2 ^ (W * tailSlots r W cells.length - r * cells.length) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    rw [hd, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hN]
  refine ⟨unpack (2 ^ r) (W * (encodeTail r W cells ++ more).length / r - cells.length)
    (pack (2 ^ W) (encodeTail r W cells ++ more) / (2 ^ r) ^ cells.length), ?_⟩
  unfold recell
  have hsplit : W * (encodeTail r W cells ++ more).length / r =
      cells.length + (W * (encodeTail r W cells ++ more).length / r - cells.length) := by omega
  rw [hsplit, unpack_add, ← unpack_mod _ cells.length, hmod, unpack_pack _ _ hc]
  congr 2
  omega

/-! ## The count of a tail -/

/-- The count is written in base `B` (`= 2^r - 1` in the filter): the digit `B`
itself means "add `B` and continue", any smaller digit ends the number. -/
def encodeCount (B : Nat) (c : Nat) : List Nat :=
  if _h : c < B ∨ B = 0 then [c] else B :: encodeCount B (c - B)
termination_by c
decreasing_by omega

/-- Reads a count; returns the count, the number of digits read, and the rest. -/
def decodeCount (B : Nat) : List Nat → Nat × Nat × List Nat
  | [] => (0, 0, [])
  | d :: ds =>
    if d = B then
      ((decodeCount B ds).1 + B, (decodeCount B ds).2.1 + 1, (decodeCount B ds).2.2)
    else (d, 1, ds)

theorem decodeCount_encodeCount {B : Nat} (hB : 0 < B) (c : Nat) (rest : List Nat) :
    decodeCount B (encodeCount B c ++ rest) = (c, (encodeCount B c).length, rest) := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    rw [encodeCount]
    by_cases h : c < B ∨ B = 0
    · have hc : c ≠ B := by omega
      simp [h, decodeCount, hc]
    · have hc : B ≤ c := by omega
      simp only [h, dite_false, List.cons_append, decodeCount, ite_true, List.length_cons]
      rw [ih (c - B) (by omega)]
      simp only [Prod.mk.injEq, and_true]
      omega

theorem encodeCount_le {B : Nat} (hB : 0 < B) (c : Nat) : ∀ d ∈ encodeCount B c, d ≤ B := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    rw [encodeCount]
    by_cases h : c < B ∨ B = 0
    · simp only [h, dite_true, List.mem_singleton]
      intro d hd; omega
    · simp only [h, dite_false, List.mem_cons]
      rintro d (hd | hd)
      · omega
      · exact ih (c - B) (by omega) d hd

/-! ## Boxes -/

/-- A keepsake box, in the three shapes the encoding distinguishes. -/
inductive Box where
  /-- one memento -/
  | single (m : Nat)
  /-- two distinct mementos, `m0 < m1` -/
  | pair (m0 m1 : Nat)
  /-- maximum, minimum, and the mementos in between -/
  | multi (mx mn : Nat) (mids : List Nat)
  deriving DecidableEq, Repr

/-- The mementos of a box, in ascending order. -/
def Box.mementos : Box → List Nat
  | .single m => [m]
  | .pair m0 m1 => [m0, m1]
  | .multi mx mn mids => mn :: (mids ++ [mx])

/-- The box holding a given non-empty ascending list of mementos. -/
def Box.ofList : List Nat → Box
  | [] => .single 0
  | [m] => .single m
  | [m0, m1] => if m0 < m1 then .pair m0 m1 else .multi m1 m0 []
  | mn :: m :: m' :: tl =>
    .multi ((m' :: tl).getLast (List.cons_ne_nil _ _)) mn (m :: (m' :: tl).dropLast)

/-- Shape constraints the encoding relies on. -/
def Box.WF (r : Nat) : Box → Prop
  | .single m => m < 2 ^ r
  | .pair m0 m1 => m0 < m1 ∧ m1 < 2 ^ r
  | .multi mx mn mids => mn ≤ mx ∧ mx < 2 ^ r ∧ ∀ m ∈ mids, m < 2 ^ r

/-- Slots of a box with fingerprint field `phi`. -/
def Box.encode (r W : Nat) (phi : Nat) : Box → List Nat
  | .single m => [phi * 2 ^ r + m]
  | .pair m0 m1 => [phi * 2 ^ r + m0, m1]
  | .multi mx mn mids =>
    (phi * 2 ^ r + mx) :: mn :: encodeTail r W (encodeCount (2 ^ r - 1) mids.length ++ mids)

/-- Reads one box off the front of a run; returns its field, the box, and the
remaining slots. -/
def parseBox (r W : Nat) : List Nat → Option ((Nat × Box) × List Nat)
  | [] => none
  | [s0] => some ((s0 / 2 ^ r, .single (s0 % 2 ^ r)), [])
  | s0 :: s1 :: rest =>
    if s1 < 2 ^ r then
      if s0 % 2 ^ r < s1 then some ((s0 / 2 ^ r, .pair (s0 % 2 ^ r) s1), rest)
      else
        some ((s0 / 2 ^ r,
            .multi (s0 % 2 ^ r) s1
              ((decodeCount (2 ^ r - 1) (recell r W rest)).2.2.take
                (decodeCount (2 ^ r - 1) (recell r W rest)).1)),
          rest.drop (tailSlots r W ((decodeCount (2 ^ r - 1) (recell r W rest)).2.1 +
            (decodeCount (2 ^ r - 1) (recell r W rest)).1)))
    else some ((s0 / 2 ^ r, .single (s0 % 2 ^ r)), s1 :: rest)

/-- Reads all boxes of a run. `fuel` bounds the number of boxes. -/
def parseRun (r W : Nat) : Nat → List Nat → List (Nat × Box)
  | 0, _ => []
  | fuel + 1, slots =>
    match parseBox r W slots with
    | none => []
    | some (b, rest) => b :: parseRun r W fuel rest

theorem Box.encode_head (r W phi : Nat) (bx : Box) :
    ∃ m tl, bx.encode r W phi = (phi * 2 ^ r + m) :: tl := by
  cases bx with
  | single m => exact ⟨m, [], rfl⟩
  | pair m0 m1 => exact ⟨m0, [m1], rfl⟩
  | multi mx mn mids => exact ⟨mx, _, rfl⟩

/-- **Parsing inverts encoding** for one box, provided what follows is either
nothing or the first slot of another box (whose field is non-zero). -/
theorem parseBox_encode {r W : Nat} (hr : 0 < r) (hW : 0 < W) (phi : Nat) (bx : Box)
    (hbx : bx.WF r) (rest : List Nat) (hrest : ∀ s, rest.head? = some s → 2 ^ r ≤ s) :
    parseBox r W (bx.encode r W phi ++ rest) = some ((phi, bx), rest) := by
  cases bx with
  | single m =>
    have hm : m < 2 ^ r := hbx
    obtain ⟨hd, hmod⟩ := split_mk (R := 2 ^ r) phi m hm
    cases rest with
    | nil => simp [Box.encode, parseBox, hd, hmod]
    | cons s1 rest' =>
      have hs : ¬ s1 < 2 ^ r := Nat.not_lt.mpr (hrest s1 rfl)
      simp [Box.encode, parseBox, hd, hmod, hs]
  | pair m0 m1 =>
    obtain ⟨h01, h1⟩ := hbx
    obtain ⟨hd, hmod⟩ := split_mk (R := 2 ^ r) phi m0 (by omega)
    simp [Box.encode, parseBox, hd, hmod, h1, h01]
  | multi mx mn mids =>
    obtain ⟨hle, hmx, hmids⟩ := hbx
    obtain ⟨hd, hmod⟩ := split_mk (R := 2 ^ r) phi mx hmx
    have hmn : mn < 2 ^ r := by omega
    have h2 : 1 < 2 ^ r := Nat.one_lt_two_pow (by omega)
    have hB : 0 < 2 ^ r - 1 := by omega
    have hcells : ∀ c ∈ encodeCount (2 ^ r - 1) mids.length ++ mids, c < 2 ^ r := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · have := encodeCount_le hB mids.length c hc
        omega
      · exact hmids c hc
    obtain ⟨junk, hj⟩ := recell_encodeTail hr hW _ rest hcells
    have hnlt : ¬ mx < mn := by omega
    simp only [Box.encode, List.cons_append, parseBox, hmn, ite_true, hmod, hnlt, ite_false, hd]
    rw [hj, List.append_assoc, decodeCount_encodeCount hB]
    have htake : List.take mids.length (mids ++ junk) = mids := List.take_left' rfl
    have hdrop : List.drop
        (tailSlots r W ((encodeCount (2 ^ r - 1) mids.length).length + mids.length))
        (encodeTail r W (encodeCount (2 ^ r - 1) mids.length ++ mids) ++ rest) = rest := by
      apply List.drop_left'
      simp [encodeTail]
    simp only [htake, hdrop]

/-- **Parsing inverts encoding** for a whole run. -/
theorem parseRun_encode {r W : Nat} (hr : 0 < r) (hW : 0 < W) (boxes : List (Nat × Box))
    (hwf : ∀ b ∈ boxes, 0 < b.1 ∧ b.2.WF r) (fuel : Nat) (hfuel : boxes.length ≤ fuel) :
    parseRun r W fuel (boxes.flatMap fun b => b.2.encode r W b.1) = boxes := by
  induction boxes generalizing fuel with
  | nil => cases fuel <;> simp [parseRun, parseBox]
  | cons b bs ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hrest : ∀ s, (bs.flatMap fun b => b.2.encode r W b.1).head? = some s → 2 ^ r ≤ s := by
        intro s hs
        cases bs with
        | nil => simp at hs
        | cons b' bs' =>
          obtain ⟨m, tl, he⟩ := Box.encode_head r W b'.1 b'.2
          have hpos := (hwf b' (by simp)).1
          simp only [List.flatMap_cons, he, List.cons_append, List.head?_cons,
            Option.some.injEq] at hs
          subst hs
          have : 1 * 2 ^ r ≤ b'.1 * 2 ^ r := Nat.mul_le_mul_right _ hpos
          omega
      simp only [List.flatMap_cons, parseRun]
      rw [parseBox_encode hr hW b.1 b.2 (hwf b List.mem_cons_self).2 _ hrest]
      simp only [List.cons.injEq, true_and]
      exact ih (fun b' hb' => hwf b' (List.mem_cons_of_mem _ hb')) fuel (by simpa using hfuel)

theorem Box.encode_length_pos (r W phi : Nat) (bx : Box) : 0 < (bx.encode r W phi).length := by
  obtain ⟨m, tl, he⟩ := Box.encode_head r W phi bx
  simp [he]

/-! ## Boxes from memento lists -/

theorem Box.ofList_mementos (ms : List Nat) (h : ms ≠ []) : (Box.ofList ms).mementos = ms := by
  match ms, h with
  | [m], _ => rfl
  | [m0, m1], _ =>
    simp only [Box.ofList]
    split <;> rfl
  | mn :: m :: m' :: tl, _ =>
    simp only [Box.ofList, Box.mementos, List.cons_append, List.cons.injEq, true_and]
    exact List.dropLast_concat_getLast _

theorem Box.ofList_WF {r : Nat} (ms : List Nat) (h : ms ≠ []) (hs : ms.Pairwise (· ≤ ·))
    (hb : ∀ m ∈ ms, m < 2 ^ r) : (Box.ofList ms).WF r := by
  match ms, h with
  | [m], _ => exact hb m (by simp)
  | [m0, m1], _ =>
    have h0 := hb m0 (by simp)
    have h1 := hb m1 (by simp)
    have hle : m0 ≤ m1 := by
      have := List.rel_of_pairwise_cons hs (a' := m1) (by simp)
      exact this
    simp only [Box.ofList]
    split
    · exact ⟨by assumption, h1⟩
    · exact ⟨hle, h1, by simp⟩
  | mn :: m :: m' :: tl, _ =>
    have hlast_mem : (m' :: tl).getLast (List.cons_ne_nil _ _) ∈ mn :: m :: m' :: tl := by
      have := List.getLast_mem (List.cons_ne_nil m' tl)
      simp only [List.mem_cons] at this ⊢
      right; right; exact this
    refine ⟨?_, hb _ hlast_mem, ?_⟩
    · have hmem : (m' :: tl).getLast (List.cons_ne_nil _ _) ∈ m :: m' :: tl := by
        have := List.getLast_mem (List.cons_ne_nil m' tl)
        exact List.mem_cons_of_mem _ this
      exact List.rel_of_pairwise_cons hs hmem
    · intro x hx
      apply hb
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · have := List.dropLast_subset _ hx
        simp only [List.mem_cons] at this ⊢
        right; right; exact this

/-! ## Querying a box -/

def inRange (a b m : Nat) : Bool := decide (a ≤ m) && decide (m ≤ b)

/-- Is some memento of the box in `[a, b]`? Written the way the implementation
answers it: the minimum and maximum settle most cases, and otherwise the first
tail memento `≥ a` (found there by binary search) decides. -/
def Box.query (a b : Nat) : Box → Bool
  | .single m => inRange a b m
  | .pair m0 m1 => inRange a b m0 || inRange a b m1
  | .multi mx mn mids =>
    decide (a ≤ mx) && decide (mn ≤ b) &&
      (decide (a ≤ mn) || decide (mx ≤ b) ||
        match mids.find? fun m => decide (a ≤ m) with
        | some m => decide (m ≤ b)
        | none => false)

theorem find_le_of_sorted {p : Nat → Bool} {l : List Nat} (hs : l.Pairwise (· ≤ ·)) {x : Nat}
    (hx : x ∈ l) (hp : p x = true) : ∃ y, l.find? p = some y ∧ y ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hy : p y = true
    · refine ⟨y, by simp [List.find?, hy], ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_refl _
      · exact List.rel_of_pairwise_cons hs hx
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hp hy
        · exact hx
      obtain ⟨z, hz, hzx⟩ := ih (List.Pairwise.of_cons hs) hx'
      exact ⟨z, by simp [List.find?, hy, hz], hzx⟩

/-- **The query shortcut is exact** on boxes whose mementos are sorted. -/
theorem Box.query_eq (a b : Nat) (bx : Box) (hs : bx.mementos.Pairwise (· ≤ ·)) :
    bx.query a b = bx.mementos.any (inRange a b) := by
  cases bx with
  | single m => simp [Box.query, Box.mementos]
  | pair m0 m1 => simp [Box.query, Box.mementos]
  | multi mx mn mids =>
    simp only [Box.mementos] at hs
    have hmn : ∀ x ∈ mids ++ [mx], mn ≤ x := fun x hx => List.rel_of_pairwise_cons hs hx
    have hs' : (mids ++ [mx]).Pairwise (· ≤ ·) := List.Pairwise.of_cons hs
    rw [List.pairwise_append] at hs'
    obtain ⟨hmids, -, hmx⟩ := hs'
    have hmx' : ∀ x ∈ mids, x ≤ mx := fun x hx => hmx x hx mx (by simp)
    have hmnmx : mn ≤ mx := hmn mx (by simp)
    rw [Bool.eq_iff_iff]
    simp only [Box.query, Box.mementos, List.any_cons, List.any_append, List.any_nil,
      Bool.or_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, inRange,
      List.any_eq_true]
    constructor
    · rintro ⟨⟨h1, h2⟩, (h3 | h3) | h3⟩
      · left; exact ⟨h3, h2⟩
      · right; right; exact ⟨h1, h3⟩
      · split at h3
        · rename_i m hm
          have hmem := List.mem_of_find?_eq_some hm
          have hpm := List.find?_some hm
          right; left
          exact ⟨m, hmem, by simpa using hpm, by simpa using h3⟩
        · cases h3
    · rintro (⟨h1, h2⟩ | ⟨m, hm, h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨by omega, h2⟩, Or.inl (Or.inl h1)⟩
      · have := hmx' m hm
        have := hmn m (by simp [hm])
        refine ⟨⟨by omega, by omega⟩, Or.inr ?_⟩
        obtain ⟨y, hy, hym⟩ := find_le_of_sorted (p := fun m => decide (a ≤ m)) hmids hm (by simpa using h1)
        rw [hy]
        simp only [decide_eq_true_eq]
        omega
      · exact ⟨⟨h1, by omega⟩, Or.inl (Or.inr h2)⟩

end Memento
