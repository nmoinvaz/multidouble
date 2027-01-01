import ExpansionBounds.Rounding

/-!
# A loop that sums in runs

The dot products of `src/dot.rs` keep a total and a run, and add the run to the total before every step whose number
is a positive multiple of the run's length `N`, and once at the end (`runLoop`). So the total holds the runs of `N`
steps in order, the last one of 1 to `N` steps (`runLoop_last`).
-/

namespace ExpansionBounds

open Finset

section

variable {T A : Type} (N : ℕ) (fold : T → A → T) (step : ℕ → A → A) (t0 : T) (a0 : A)

/-- the total and the run after `k` steps, from `t0` and `a0`; `a0` is also each new run -/
def runLoop : ℕ → T × A
  | 0 => (t0, a0)
  | k + 1 =>
    let st := runLoop k
    let st := if k % N = 0 ∧ 0 < k then (fold st.1 st.2, a0) else st
    (st.1, step k st.2)

/-- the run of the steps `i, ..., i + l - 1` -/
def runFrom (i : ℕ) : ℕ → A
  | 0 => a0
  | l + 1 => step (i + l) (runFrom i l)

/-- the runs `v 0, ..., v (r - 1)` added to the total `t0` -/
def foldRuns (v : ℕ → A) : ℕ → T
  | 0 => t0
  | r + 1 => fold (foldRuns v r) (v r)

theorem foldRuns_congr {v w : ℕ → A} (k : ℕ) (h : ∀ i < k, v i = w i) :
    foldRuns fold t0 v k = foldRuns fold t0 w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [foldRuns, foldRuns, ih fun i hi => h i (by omega), h k (by omega)]

/-- after `Nr + j` steps, `1 ≤ j ≤ N`, the total holds `r` runs of `N` steps and the run `j` steps -/
theorem runLoop_eq (r : ℕ) : ∀ j, 1 ≤ j → j ≤ N → runLoop N fold step t0 a0 (N * r + j) =
    (foldRuns fold t0 (fun i => runFrom step a0 (N * i) N) r, runFrom step a0 (N * r) j) := by
  have h : ∀ r, runLoop N fold step t0 a0 (N * r + 1) =
      (foldRuns fold t0 (fun i => runFrom step a0 (N * i) N) r, runFrom step a0 (N * r) 1) →
      ∀ j, 1 ≤ j → j ≤ N → runLoop N fold step t0 a0 (N * r + j) =
        (foldRuns fold t0 (fun i => runFrom step a0 (N * i) N) r, runFrom step a0 (N * r) j) := by
    intro r h1 j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h1
    | succ j hj ih =>
      intro hjN
      have hne : ¬((N * r + j) % N = 0 ∧ 0 < N * r + j) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [← add_assoc, runLoop, ih (by omega)]
      simp only [hne, ite_false]
      rfl
  intro j hj1 hjN
  have hN : 1 ≤ N := by omega
  refine h r ?_ j hj1 hjN
  clear hj1 hjN j
  induction r with
  | zero => simp [runLoop, foldRuns, runFrom]
  | succ r ih =>
    have hc : (N * r + N) % N = 0 ∧ 0 < N * r + N := ⟨by simp, by omega⟩
    rw [runLoop, show N * (r + 1) = N * r + N by ring, h r ih N hN le_rfl]
    simp only [hc, and_self, ite_true]
    rfl

/-- the loop of `Nr + j` steps, `1 ≤ j ≤ N`, with its last run added: `r + 1` runs, the last of `j` steps -/
theorem runLoop_last (r j : ℕ) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    fold (runLoop N fold step t0 a0 (N * r + j)).1 (runLoop N fold step t0 a0 (N * r + j)).2 =
      foldRuns fold t0 (fun i => runFrom step a0 (N * i) (if i < r then N else j)) (r + 1) := by
  rw [runLoop_eq N fold step t0 a0 r j hj1 hjN, foldRuns, foldRuns_congr fold t0
    (v := fun i => runFrom step a0 (N * i) (if i < r then N else j)) (w := fun i => runFrom step a0 (N * i) N) r
    fun i hi => by simp [hi]]
  simp

end

/-- a sum over `Nr + j` steps by runs of `N`, the last of `j` -/
theorem sum_runs (f : ℕ → ℝ) (N r j : ℕ) : ∑ k ∈ range (N * r + j), f k =
    ∑ i ∈ range (r + 1), ∑ l ∈ range (if i < r then N else j), f (N * i + l) := by
  have h : ∀ r, ∑ k ∈ range (N * r), f k = ∑ i ∈ range r, ∑ l ∈ range N, f (N * i + l) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [show N * (r + 1) = N * r + N by ring, sum_range_add, ih, sum_range_succ]
  rw [sum_range_add, h, sum_range_succ]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
  · simp

/-- a sum over `8m` elements by lanes -/
theorem sum_lanes (f : ℕ → ℝ) (m : ℕ) : ∑ i ∈ range (8 * m), f i = ∑ j ∈ range 8, ∑ k ∈ range m, f (8 * k + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 8 * (m + 1) = 8 * m + 8 by ring, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (sum_range_succ _ _).symm

/-- a sum over a vector padded with zeros -/
theorem sum_pad (f : ℕ → ℝ) (n N : ℕ) (hN : n ≤ N) (h0 : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ range N, f i = ∑ i ∈ range n, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [sum_range_add, sum_eq_zero (s := range d) fun i _ => h0 _ (by omega), add_zero]

end ExpansionBounds
