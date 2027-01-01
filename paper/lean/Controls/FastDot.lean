import ExpansionBounds.FastDotBound
import ExpansionBounds.FastDotEval

/-!
# Controls of the bound of the fast double-double dot product

One lane of 8 products, the first near 1 and the others near `u`, zeros in the other lanes: the kernel runs
`fastDotQ` on it and finds an error above `30.89u² ∑|x_i y_i|`. So the constant `n/8 + 13 + n³2^{-71}/3`, 21 for these
64 pairs, is not a bound (`dot_21_false`), and `86u²` (`fastDot_53_short`) is less than three times the error here.
-/

namespace ExpansionBounds

open Finset

/-- the first lane of `x` -/
def ctlX : List (ℚ × ℚ) :=
  [(1125952265813667 / 2 ^ 50, 562949953408809 / 2 ^ 102), (4438349186427569 / 2 ^ 105, 0),
    (8316109720652539 / 2 ^ 106, 0), (6491827456158627 / 2 ^ 106, 0), (2184191953630007 / 2 ^ 104, 0),
    (8651574038595195 / 2 ^ 106, 0), (1639804410230043 / 2 ^ 104, 0), (750819281885369 / 2 ^ 103, 0)]

/-- the first lane of `y` -/
def ctlY : List (ℚ × ℚ) :=
  [(4503599627372049 / 2 ^ 52, 4475752647870367 / 2 ^ 105), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0)]

/-- a vector of 64 pairs with `l` in lane 0 and zeros in the others -/
def ctlLane (l : List (ℚ × ℚ)) (i : ℕ) : ℚ × ℚ := if i % 8 = 0 then l.getD (i / 8) 0 else 0

/-- the exact product of element `i` -/
def ctlP (i : ℕ) : ℚ := ((ctlLane ctlX i).1 + (ctlLane ctlX i).2) * ((ctlLane ctlY i).1 + (ctlLane ctlY i).2)

/-- the pairs are double words -/
theorem ctl_dw : ∀ i < 64, (rnQ 53 (ctlLane ctlX i).1 = (ctlLane ctlX i).1 ∧
    rnQ 53 (ctlLane ctlX i).2 = (ctlLane ctlX i).2 ∧
    rnQ 53 ((ctlLane ctlX i).1 + (ctlLane ctlX i).2) = (ctlLane ctlX i).1) ∧
    rnQ 53 (ctlLane ctlY i).1 = (ctlLane ctlY i).1 ∧ rnQ 53 (ctlLane ctlY i).2 = (ctlLane ctlY i).2 ∧
    rnQ 53 ((ctlLane ctlY i).1 + (ctlLane ctlY i).2) = (ctlLane ctlY i).1 := by
  decide +kernel

/-- the error is above `30.89u²` -/
theorem ctl_err : 3089 / 100 / 2 ^ 106 * ∑ i ∈ range 64, |ctlP i| <
    |(fastDotQ 53 64 (ctlLane ctlX) (ctlLane ctlY)).1 + (fastDotQ 53 64 (ctlLane ctlX) (ctlLane ctlY)).2 -
      ∑ i ∈ range 64, ctlP i| := by
  decide +kernel

/-- the constant `n/8 + 13 + n³2^{-71}/3` is no bound at `n = 64` -/
theorem dot_21_false : ¬ ∀ x y : ℕ → ℝ × ℝ, (∀ i < 64, DW 53 (x i)) → (∀ i < 64, DW 53 (y i)) →
    |dwVal (fastDot 53 64 x y) - ∑ i ∈ range 64, dwVal (x i) * dwVal (y i)| ≤
      (64 / 8 + 13 + 64 ^ 3 / 2 ^ 71 / 3) / 2 ^ 106 * ∑ i ∈ range 64, |dwVal (x i) * dwVal (y i)| := by
  intro h
  have hdw : ∀ z : ℚ × ℚ, rnQ 53 z.1 = z.1 → rnQ 53 z.2 = z.2 → rnQ 53 (z.1 + z.2) = z.1 → DW 53 (castP z) :=
    fun z h1 h2 h3 => ⟨(F_iff_rn 53 _).mpr h1, (F_iff_rn 53 _).mpr h2, by
      have := cast_rn 53 (z.1 + z.2)
      rw [h3, Rat.cast_add] at this
      exact this.symm⟩
  have h1 := h (fun i => castP (ctlLane ctlX i)) (fun i => castP (ctlLane ctlY i))
    (fun i hi => hdw _ (ctl_dw i hi).1.1 (ctl_dw i hi).1.2.1 (ctl_dw i hi).1.2.2)
    fun i hi => hdw _ (ctl_dw i hi).2.1 (ctl_dw i hi).2.2.1 (ctl_dw i hi).2.2.2
  rw [cast_fastDot] at h1
  have hP : ∀ i, dwVal (castP (ctlLane ctlX i)) * dwVal (castP (ctlLane ctlY i)) = (ctlP i : ℝ) := fun i => by
    simp [dwVal, castP, ctlP]
  simp only [hP] at h1
  have h2 := (Rat.cast_lt (K := ℝ)).mpr ctl_err
  push_cast at h2
  have hS : (0 : ℝ) ≤ ∑ i ∈ range 64, |(ctlP i : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have h3 : (64 / 8 + 13 + 64 ^ 3 / 2 ^ 71 / 3) / 2 ^ 106 * ∑ i ∈ range 64, |(ctlP i : ℝ)| ≤
      3089 / 100 / 2 ^ 106 * ∑ i ∈ range 64, |(ctlP i : ℝ)| := mul_le_mul_of_nonneg_right (by norm_num) hS
  exact absurd (h2.trans_le (h1.trans h3)) (lt_irrefl _)

end ExpansionBounds
