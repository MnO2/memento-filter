/-!
# Run layout of a rank-and-select quotient filter

A table has one *run* of slots per quotient (possibly empty). Runs are stored
in quotient order; each starts at its own quotient or, if that slot is taken,
right after the previous run. Two bitmaps describe the result: `occ[q]` says
whether quotient `q` has a run, `ends[i]` whether slot `i` is the last slot of
some run.

`layout` builds this representation and `Table.run` reads a run back the way
the implementation does: the run of `q` ends at the position of the
`rank occ q`-th set bit of `ends`. `layout_run` proves the two agree.

The table does not wrap around: runs pushed past the last quotient simply
continue in spare slots.
-/

namespace Memento

structure Table where
  /-- which quotients have a run -/
  occ : List Bool
  /-- which slots end a run -/
  ends : List Bool
  /-- slot contents -/
  slots : List Nat

/-- Appends the runs of quotients `q, q + 1, …` to a partially built table. -/
def layoutAux : Nat → List (List Nat) → List Bool → List Nat → List Bool × List Nat
  | _, [], ends, slots => (ends, slots)
  | q, [] :: runs, ends, slots => layoutAux (q + 1) runs ends slots
  | q, (s :: ss) :: runs, ends, slots =>
    layoutAux (q + 1) runs
      (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true]))
      (slots ++ (List.replicate (q - slots.length) 0 ++ s :: ss))

/-- The canonical table holding `runs[q]` as the run of quotient `q`. -/
def layout (runs : List (List Nat)) : Table :=
  { occ := runs.map fun run => !run.isEmpty
    ends := (layoutAux 0 runs [] []).1
    slots := (layoutAux 0 runs [] []).2 }

/-- Number of occupied quotients among `0, …, q`. -/
def rank (occ : List Bool) (q : Nat) : Nat := (occ.take (q + 1)).count true

/-- Position of the `k`-th set bit, counting from `k = 1`. -/
def select : List Bool → Nat → Nat
  | [], _ => 0
  | true :: bs, k => if k ≤ 1 then 0 else select bs (k - 1) + 1
  | false :: bs, k => select bs k + 1

/-- First slot of the `t`-th run, which belongs to quotient `q`: its own
quotient, or the slot after the previous run's end if that is later. -/
def startOf (ends : List Bool) (q t : Nat) : Nat :=
  max q (if t ≤ 1 then 0 else select ends (t - 1) + 1)

/-- The slots of the `t`-th run, which belongs to quotient `q`. -/
def runOf (ends : List Bool) (slots : List Nat) (q t : Nat) : List Nat :=
  (slots.drop (startOf ends q t)).take (select ends t + 1 - startOf ends q t)

/-- The run of an occupied quotient, located by rank and select. -/
def Table.run (T : Table) (q : Nat) : List Nat := runOf T.ends T.slots q (rank T.occ q)

theorem select_append_left (l l' : List Bool) (k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ l.count true) :
    select (l ++ l') k = select l k := by
  induction l generalizing k with
  | nil => simp at h2; omega
  | cons b bs ih =>
    cases b with
    | true =>
      simp only [List.cons_append, select]
      by_cases hk : k ≤ 1
      · simp [hk]
      · simp only [hk, ite_false]
        rw [ih (k - 1) (by omega) (by simp at h2; omega)]
    | false =>
      simp only [List.cons_append, select]
      rw [ih k h1 (by simpa using h2)]

theorem select_append_right (l l' : List Bool) (k : Nat) (h : l.count true < k) :
    select (l ++ l') k = l.length + select l' (k - l.count true) := by
  induction l generalizing k with
  | nil => simp
  | cons b bs ih =>
    cases b with
    | true =>
      simp only [List.count_cons_self] at h
      have hk : ¬ k ≤ 1 := by omega
      simp only [List.cons_append, select, hk, ite_false, List.length_cons, List.count_cons_self]
      rw [ih (k - 1) (by omega)]
      have : k - 1 - List.count true bs = k - (List.count true bs + 1) := by omega
      rw [this]
      omega
    | false =>
      have hc : List.count true (false :: bs) = List.count true bs := by simp
      rw [hc] at h
      simp only [List.cons_append, select, List.length_cons, hc]
      rw [ih k h]
      omega

theorem select_replicate_false (n : Nat) : select (List.replicate n false ++ [true]) 1 = n := by
  rw [select_append_right _ _ _ (by simp [List.count_replicate])]
  simp [select, List.count_replicate]

/-- Invariant of `layoutAux`: what was already laid out stays in place, and
every run appended can be read back by rank and select. -/
theorem layoutAux_spec (runs : List (List Nat)) :
    ∀ (q : Nat) (ends : List Bool) (slots : List Nat),
      ends.length = slots.length → (ends = [] ∨ ∃ l, ends = l ++ [true]) →
      (∃ e' s', (layoutAux q runs ends slots).1 = ends ++ e' ∧
        (layoutAux q runs ends slots).2 = slots ++ s') ∧
      ∀ j run, runs[j]? = some run → run ≠ [] →
        runOf (layoutAux q runs ends slots).1 (layoutAux q runs ends slots).2 (q + j)
          (ends.count true + (runs.take (j + 1)).countP fun run => !run.isEmpty) = run := by
  induction runs with
  | nil =>
    intro q ends slots _ _
    exact ⟨⟨[], [], by simp [layoutAux], by simp [layoutAux]⟩, by simp⟩
  | cons run rest ih =>
    intro q ends slots hlen hlast
    cases run with
    | nil =>
      obtain ⟨hpre, hruns⟩ := ih (q + 1) ends slots hlen hlast
      have hunf : layoutAux q ([] :: rest) ends slots = layoutAux (q + 1) rest ends slots := rfl
      rw [hunf]
      refine ⟨hpre, ?_⟩
      intro j run hj hne
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        exact absurd hj.symm hne
      | succ j =>
        have h := hruns j run (by simpa using hj) hne
        have hq : q + (j + 1) = q + 1 + j := by omega
        rw [hq]
        simpa using h
    | cons s ss =>
      have hlen1 : (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true])).length =
          (slots ++ (List.replicate (q - slots.length) 0 ++ s :: ss)).length := by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      have hlast1 : (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true])) = [] ∨
          ∃ l, (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true])) = l ++ [true] :=
        Or.inr ⟨ends ++ List.replicate (q - slots.length + ss.length) false, by simp⟩
      obtain ⟨⟨e', s', he, hs⟩, hruns⟩ := ih (q + 1) _ _ hlen1 hlast1
      have hunf : layoutAux q ((s :: ss) :: rest) ends slots =
          layoutAux (q + 1) rest
            (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true]))
            (slots ++ (List.replicate (q - slots.length) 0 ++ s :: ss)) := rfl
      rw [hunf]
      refine ⟨⟨_, _, by rw [he, List.append_assoc], by rw [hs, List.append_assoc]⟩, ?_⟩
      intro j run hj hne
      cases j with
      | succ j =>
        have h := hruns j run (by simpa using hj) hne
        have hq : q + (j + 1) = q + 1 + j := by omega
        rw [hq]
        have hcount : List.count true
            (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true])) =
            List.count true ends + 1 := by
          simp [List.count_append, List.count_replicate]
        rw [hcount] at h
        have hcp : List.countP (fun run => !run.isEmpty) (List.take (j + 1 + 1) ((s :: ss) :: rest)) =
            1 + List.countP (fun run => !run.isEmpty) (List.take (j + 1) rest) := by
          simp [List.take_succ_cons]
          omega
        rw [hcp, ← Nat.add_assoc]
        exact h
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        rw [he, hs]
        have hcp : List.countP (fun run => !run.isEmpty) (List.take (0 + 1) ((s :: ss) :: rest)) = 1 := by
          simp
        rw [hcp, Nat.add_zero]
        -- The new run's end bit is the (c + 1)-th set bit.
        have hcount : List.count true
            (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true])) =
            List.count true ends + 1 := by
          simp [List.count_append, List.count_replicate]
        have hsel : select
            (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true]) ++ e')
            (List.count true ends + 1) = ends.length + (q - slots.length + ss.length) := by
          rw [select_append_left _ _ _ (by omega) (by omega),
            select_append_right _ _ _ (by omega)]
          have : List.count true ends + 1 - List.count true ends = 1 := by omega
          rw [this, select_replicate_false]
        -- The run starts right after the padding.
        have hstart : startOf
            (ends ++ (List.replicate (q - slots.length + ss.length) false ++ [true]) ++ e') q
            (List.count true ends + 1) = slots.length + (q - slots.length) := by
          unfold startOf
          by_cases hc : List.count true ends = 0
          · have hends : ends = [] := by
              rcases hlast with h | ⟨l, h⟩
              · exact h
              · rw [h] at hc; simp at hc
            subst hends
            have hslots : slots = [] := List.eq_nil_of_length_eq_zero hlen.symm
            subst hslots
            simp
          · have hc1 : ¬ List.count true ends + 1 ≤ 1 := by omega
            simp only [hc1, ite_false, Nat.add_sub_cancel]
            rw [List.append_assoc, select_append_left _ _ _ (by omega) (by omega)]
            rcases hlast with h | ⟨l, h⟩
            · rw [h] at hc; simp at hc
            · subst h
              rw [select_append_right _ _ _ (by simp)]
              have h1 : List.count true (l ++ [true]) - List.count true l = 1 := by simp
              have h2 : select [true] 1 = 0 := by simp [select]
              rw [h1, h2]
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen
              rw [Nat.max_def]
              split <;> omega
        unfold runOf
        rw [hstart, hsel]
        have hdrop : List.drop (slots.length + (q - slots.length))
            (slots ++ (List.replicate (q - slots.length) 0 ++ s :: ss) ++ s') = (s :: ss) ++ s' := by
          have : slots ++ (List.replicate (q - slots.length) 0 ++ s :: ss) ++ s' =
              (slots ++ List.replicate (q - slots.length) 0) ++ ((s :: ss) ++ s') := by simp
          rw [this]
          exact List.drop_left' (by simp)
        rw [hdrop]
        apply List.take_left'
        simp only [List.length_cons]
        omega

theorem rank_map (runs : List (List Nat)) (j : Nat) :
    rank (runs.map fun run => !run.isEmpty) j =
      (runs.take (j + 1)).countP fun run => !run.isEmpty := by
  unfold rank
  rw [← List.map_take, List.count_eq_countP, List.countP_map]
  congr 1

/-- **Rank and select find the runs.** In the canonical table, the run located
for an occupied quotient is exactly the run that was laid out for it. -/
theorem layout_run (runs : List (List Nat)) (j : Nat) (run : List Nat)
    (hj : runs[j]? = some run) (hne : run ≠ []) : (layout runs).run j = run := by
  have h := (layoutAux_spec runs 0 [] [] rfl (Or.inl rfl)).2 j run hj hne
  unfold Table.run layout
  simp only [rank_map]
  simpa using h

theorem layout_occ (runs : List (List Nat)) (j : Nat) (run : List Nat)
    (hj : runs[j]? = some run) : (layout runs).occ[j]? = some (!run.isEmpty) := by
  simp [layout, hj]

end Memento
