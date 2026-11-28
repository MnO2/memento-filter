/-!
# Arithmetic of the prefix / memento split

A key `k` is split into a prefix `k / R` and a memento `k % R` (with `R = 2 ^ r`
in the filter). The only fact about this split the filter relies on is that it
is an order isomorphism onto pairs ordered lexicographically.
-/

namespace Memento

/-- Comparing two numbers is comparing their (quotient, remainder) pairs
lexicographically. -/
theorem le_iff_lex {R : Nat} (hR : 0 < R) (a b : Nat) :
    a ≤ b ↔ a / R < b / R ∨ (a / R = b / R ∧ a % R ≤ b % R) := by
  have ha := Nat.div_add_mod a R
  have hb := Nat.div_add_mod b R
  have ha' := Nat.mod_lt a hR
  have hb' := Nat.mod_lt b hR
  rcases Nat.lt_trichotomy (a / R) (b / R) with hlt | heq | hgt
  · have h1 : R * (a / R + 1) ≤ R * (b / R) := Nat.mul_le_mul_left R hlt
    rw [Nat.mul_add, Nat.mul_one] at h1
    constructor
    · intro _; exact Or.inl hlt
    · intro _; omega
  · rw [heq] at ha
    constructor
    · intro h; right; exact ⟨heq, by omega⟩
    · intro h; omega
  · have h1 : R * (b / R + 1) ≤ R * (a / R) := Nat.mul_le_mul_left R hgt
    rw [Nat.mul_add, Nat.mul_one] at h1
    constructor
    · intro h; omega
    · intro h; omega

/-- A (prefix, memento) pair is the split of the key it denotes. -/
theorem split_mk {R : Nat} (p m : Nat) (hm : m < R) :
    (p * R + m) / R = p ∧ (p * R + m) % R = m := by
  have hR : 0 < R := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hm, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

end Memento
