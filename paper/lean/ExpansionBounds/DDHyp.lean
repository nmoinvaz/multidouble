import ExpansionBounds.DDExp2
import ExpansionBounds.DWPlusFP

/-!
# `DD::sinh` and `DD::cosh`: the series and the branch through `e^a`

With `a = |x|` and its high part `a_h`, multidouble's double-double hyperbolic functions are

* `sinh a = ADD(a, MUL(a, w))` for `2^{-53} ≤ a_h < 3/2` and `cosh a = DWPlusFP(w, 1)` for `a_h < 1`, with
  `w = MUL(z, p_1)`, `z = MUL(a, a)` and `p_1` by Horner's rule on the double words of `1/(2j + 1)!`, `j = 1, …, 17`,
  or `1/(2j)!`, `j = 1, …, 15`; below `2^{-53}` `sinh a = a`;
* `ADD(y, ∓q)` up to `a_h = 40`, with `y ≈ e^a/2` from `DD::exp`'s steps, the last scaling by `2^{k-1}`, and
  `q ≈ 1/(4y)` by DWDivDW2; and `y` alone above.

This file has the parts that need no numbers: the truncated series of `sinh` and `cosh` from that of `e^x`
(`sinh_series`, `cosh_series`), their lower bounds `a(1 + a²/8)` and `1 + a²/2`, the error of `w` on real numbers
(`hyp_w_real`), and the errors of the second branch (`hyp_sub_real`, `hyp_add_real`). `DDHyp2.lean` puts them together.
-/

namespace ExpansionBounds

open Finset

/-- the coefficient `1/(2j + o)!` of `a^{2j+o}`: `o = 1` for `sinh` and `o = 0` for `cosh` -/
noncomputable def hypC (o j : ℕ) : ℝ := invF (2 * j + o)

theorem hypC_nonneg (o j : ℕ) : 0 ≤ hypC o j := by
  unfold hypC invF
  positivity

/-- one term more in Horner's exact sum from `1` -/
theorem hornerE_one_succ (Fe : ℕ → ℝ) (z : ℝ) (K : ℕ) :
    hornerE Fe z (K + 1) 1 = hornerE Fe z K 1 + Fe (1 + K) * z ^ K := by
  unfold hornerE
  rw [show K + 1 + 1 - 1 = K + 1 by omega, show K + 1 - 1 = K by omega, sum_range_succ]

/-- the odd terms of `e^x` up to `x^{2K+2}`, twice: `2x(1 + x² ∑_{j=1}^{K} x^{2(j-1)}/(2j + 1)!)` -/
theorem hyp_odd_sum (x : ℝ) (K : ℕ) :
    ∑ i ∈ range (2 * K + 3), x ^ i / (i.factorial : ℝ) - ∑ i ∈ range (2 * K + 3), (-x) ^ i / (i.factorial : ℝ) =
      2 * x * (1 + x ^ 2 * hornerE (hypC 1) (x ^ 2) K 1) := by
  induction K with
  | zero =>
    have h : ∀ C : ℕ → ℝ, hornerE C (x ^ 2) 0 1 = 0 := fun C => by simp [hornerE]
    rw [h]
    simp [sum_range_succ, Nat.factorial]
    ring
  | succ K ih =>
    have hs : ∀ y : ℝ, ∑ i ∈ range (2 * (K + 1) + 3), y ^ i / (i.factorial : ℝ) =
        ∑ i ∈ range (2 * K + 3), y ^ i / (i.factorial : ℝ) + y ^ (2 * K + 3) / ((2 * K + 3).factorial : ℝ) +
          y ^ (2 * K + 3 + 1) / ((2 * K + 3 + 1).factorial : ℝ) := fun y => by
      rw [show 2 * (K + 1) + 3 = 2 * K + 3 + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have h1 : (-x) ^ (2 * K + 3) = -x ^ (2 * K + 3) := Odd.neg_pow ⟨K + 1, by ring⟩ x
    have h2 : (-x) ^ (2 * K + 3 + 1) = x ^ (2 * K + 3 + 1) := Even.neg_pow ⟨K + 2, by ring⟩ x
    have hc : hypC 1 (1 + K) = 1 / ((2 * K + 3).factorial : ℝ) := by
      unfold hypC invF
      rw [show 2 * (1 + K) + 1 = 2 * K + 3 by ring]
    rw [hs x, hs (-x), h1, h2, hornerE_one_succ, hc]
    linear_combination ih

/-- the even terms of `e^x` up to `x^{2K+1}`, twice: `2(1 + x² ∑_{j=1}^{K} x^{2(j-1)}/(2j)!)` -/
theorem hyp_even_sum (x : ℝ) (K : ℕ) :
    ∑ i ∈ range (2 * K + 2), x ^ i / (i.factorial : ℝ) + ∑ i ∈ range (2 * K + 2), (-x) ^ i / (i.factorial : ℝ) =
      2 * (1 + x ^ 2 * hornerE (hypC 0) (x ^ 2) K 1) := by
  induction K with
  | zero =>
    have h : ∀ C : ℕ → ℝ, hornerE C (x ^ 2) 0 1 = 0 := fun C => by simp [hornerE]
    rw [h]
    simp [sum_range_succ, Nat.factorial]
    ring
  | succ K ih =>
    have hs : ∀ y : ℝ, ∑ i ∈ range (2 * (K + 1) + 2), y ^ i / (i.factorial : ℝ) =
        ∑ i ∈ range (2 * K + 2), y ^ i / (i.factorial : ℝ) + y ^ (2 * K + 2) / ((2 * K + 2).factorial : ℝ) +
          y ^ (2 * K + 2 + 1) / ((2 * K + 2 + 1).factorial : ℝ) := fun y => by
      rw [show 2 * (K + 1) + 2 = 2 * K + 2 + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have h1 : (-x) ^ (2 * K + 2) = x ^ (2 * K + 2) := Even.neg_pow ⟨K + 1, by ring⟩ x
    have h2 : (-x) ^ (2 * K + 2 + 1) = -x ^ (2 * K + 2 + 1) := Odd.neg_pow ⟨K + 1, by ring⟩ x
    have hc : hypC 0 (1 + K) = 1 / ((2 * K + 2).factorial : ℝ) := by
      unfold hypC invF
      rw [show 2 * (1 + K) + 0 = 2 * K + 2 by ring]
    rw [hs x, hs (-x), h1, h2, hornerE_one_succ, hc]
    linear_combination ih

/-- `sinh A` within `E^tr_{2K+2}` of `A(1 + A² P(A²))`, `P` the sum of the `K` terms after the first -/
theorem sinh_series {A : ℝ} (hA : 0 ≤ A) (K : ℕ) (hK : A < 2 * K + 4) :
    |A * (1 + A ^ 2 * hornerE (hypC 1) (A ^ 2) K 1) - Real.sinh A| ≤ eTr A (2 * K + 2) := by
  have hb : A < ((2 * K + 2 : ℕ) : ℝ) + 2 := by push_cast; linarith
  have h1 := eTr_bound A A (abs_of_nonneg hA).le (2 * K + 2) hb
  have h2 := eTr_bound (-A) A (by rw [abs_neg, abs_of_nonneg hA]) (2 * K + 2) hb
  have h3 := hyp_odd_sum A K
  rw [show 2 * K + 2 + 1 = 2 * K + 3 by ring] at h1 h2
  rw [Real.sinh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `cosh A` within `E^tr_{2K+1}` of `1 + A² P(A²)` -/
theorem cosh_series {A : ℝ} (hA : 0 ≤ A) (K : ℕ) (hK : A < 2 * K + 3) :
    |1 + A ^ 2 * hornerE (hypC 0) (A ^ 2) K 1 - Real.cosh A| ≤ eTr A (2 * K + 1) := by
  have hb : A < ((2 * K + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
  have h1 := eTr_bound A A (abs_of_nonneg hA).le (2 * K + 1) hb
  have h2 := eTr_bound (-A) A (by rw [abs_neg, abs_of_nonneg hA]) (2 * K + 1) hb
  have h3 := hyp_even_sum A K
  rw [show 2 * K + 1 + 1 = 2 * K + 2 by ring] at h1 h2
  rw [Real.cosh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `A ≤ sinh A` for `A ≥ 0`, from `e^A ≥ q = 1 + A + A²/2` and `q² - 2Aq - 1 = A⁴/4` -/
theorem le_sinh {A : ℝ} (hA : 0 ≤ A) : A ≤ Real.sinh A := by
  have hq := Real.quadratic_le_exp_of_nonneg hA
  have hE := Real.exp_pos A
  have hI : Real.exp A * Real.exp (-A) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Real.sinh_eq]
  obtain ⟨E, hEd⟩ : ∃ E, E = Real.exp A := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I, I = Real.exp (-A) := ⟨_, rfl⟩
  rw [← hEd] at hq hE hI ⊢
  rw [← hId] at hI ⊢
  -- `E(E - I - 2A) = E² - 2AE - 1 ≥ 0`
  have h1 : 0 ≤ E * (E - I - 2 * A) := by
    have e : E * (E - I - 2 * A) = (E - A) ^ 2 - A ^ 2 - 1 := by linear_combination -hI
    have h2 : 1 + A ^ 2 / 2 ≤ E - A := by linarith
    have h3 : (1 + A ^ 2 / 2) ^ 2 ≤ (E - A) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [e]
    nlinarith [sq_nonneg (A ^ 2)]
  have h4 : 0 ≤ E - I - 2 * A := nonneg_of_mul_nonneg_right h1 hE
  linarith

/-- `1 + A²/2 ≤ cosh A` for `A ≥ 0`: `cosh A = 1 + 2 sinh²(A/2)` -/
theorem le_cosh {A : ℝ} (hA : 0 ≤ A) : 1 + A ^ 2 / 2 ≤ Real.cosh A := by
  have h1 := le_sinh (by linarith : 0 ≤ A / 2)
  have h2 : (A / 2) ^ 2 ≤ Real.sinh (A / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h3 := Real.cosh_two_mul (A / 2)
  have h4 := Real.cosh_sq (A / 2)
  rw [show 2 * (A / 2) = A by ring] at h3
  rw [h3, h4]
  linarith

/-- `A(1 + A²/8) ≤ sinh A` for `A ≥ 0`: `sinh A = 2 sinh(A/2) cosh(A/2)` -/
theorem le_sinh_cube {A : ℝ} (hA : 0 ≤ A) : A * (1 + A ^ 2 / 8) ≤ Real.sinh A := by
  have h0 : 0 ≤ A / 2 := by linarith
  have h1 := le_sinh h0
  have h2 := le_cosh h0
  have h3 := Real.sinh_two_mul (A / 2)
  rw [show 2 * (A / 2) = A by ring] at h3
  rw [h3]
  have h4 := mul_le_mul h1 h2 (by positivity) (h0.trans h1)
  linarith

/-- `|Z^{n+1} - X^{n+1}| ≤ (n + 1)z̄^n|Z - X|` for `|Z|, |X| ≤ z̄` -/
theorem abs_pow_succ_sub_le {Z X zb : ℝ} (hZ : |Z| ≤ zb) (hX : |X| ≤ zb) (n : ℕ) :
    |Z ^ (n + 1) - X ^ (n + 1)| ≤ ((n : ℝ) + 1) * zb ^ n * |Z - X| := by
  have hzb : 0 ≤ zb := (abs_nonneg _).trans hZ
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Z ^ (n + 1 + 1) - X ^ (n + 1 + 1) = Z ^ (n + 1) * (Z - X) + X * (Z ^ (n + 1) - X ^ (n + 1)) := by ring
    have h1 : |Z ^ (n + 1) * (Z - X)| ≤ zb ^ (n + 1) * |Z - X| := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hZ _) (abs_nonneg _)
    have h2 : |X * (Z ^ (n + 1) - X ^ (n + 1))| ≤ zb * (((n : ℝ) + 1) * zb ^ n * |Z - X|) := by
      rw [abs_mul]
      exact mul_le_mul hX ih (abs_nonneg _) hzb
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

/-- `V' = ∑_{l<K} (l + 1)C_{l+1} z̄^l`, the slope of `Z ↦ Z P(Z)` up to `z̄` -/
noncomputable def hypD (C : ℕ → ℝ) (zb : ℝ) (K : ℕ) : ℝ := ∑ l ∈ range K, ((l : ℝ) + 1) * C (1 + l) * zb ^ l

/-- `|Z P(Z) - X P(X)| ≤ V'|Z - X|` for `|Z|, |X| ≤ z̄` and nonnegative coefficients -/
theorem hyp_slope {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {Z X zb : ℝ} (hZ : |Z| ≤ zb) (hX : |X| ≤ zb) (K : ℕ) :
    |Z * hornerE C Z K 1 - X * hornerE C X K 1| ≤ hypD C zb K * |Z - X| := by
  have hs : ∀ y : ℝ, y * hornerE C y K 1 = ∑ l ∈ range K, C (1 + l) * y ^ (l + 1) := fun y => by
    unfold hornerE
    rw [show K + 1 - 1 = K by omega, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [hs, hs, ← sum_sub_distrib]
  unfold hypD
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hC _)]
  exact (mul_le_mul_of_nonneg_left (abs_pow_succ_sub_le hZ hX l) (hC _)).trans_eq (by ring)

/-- `V' ≥ 0` -/
theorem hypD_nonneg {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {zb : ℝ} (hzb : 0 ≤ zb) (K : ℕ) : 0 ≤ hypD C zb K :=
  sum_nonneg fun l _ => mul_nonneg (mul_nonneg (by positivity) (hC _)) (pow_nonneg hzb _)

/-- Horner's exact sums at `Z` are at most those at `z̄ ≥ |Z|` -/
theorem hyp_hornerE_le {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {Z zb : ℝ} (hZ : |Z| ≤ zb) (K k : ℕ) :
    |hornerE C Z K k| ≤ hornerE C zb K k := by
  unfold hornerE
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul, abs_of_nonneg (hC _), abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hZ l) (hC _)

/-- the first coefficient is a lower bound of Horner's exact sum at a nonnegative argument -/
theorem hyp_hornerE_ge {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {Z : ℝ} (hZ : 0 ≤ Z) {K : ℕ} (hK : 1 ≤ K) :
    C 1 ≤ hornerE C Z K 1 := by
  unfold hornerE
  have h := single_le_sum (f := fun l => C (1 + l) * Z ^ l) (s := range (K + 1 - 1))
    (fun l _ => mul_nonneg (hC _) (pow_nonneg hZ l)) (mem_range.mpr (by omega : 0 < K + 1 - 1))
  simpa using h

/-- the error of `w = MUL(z, p_1)` on real numbers, with `z` within `c_P X + ζ` of `X = a²`, `p_1` within `e_1` of
`P(z)`, `|P(z)| ≤ v_1`, and `w` within `c_P|z p_1| + ω` of `z p_1` -/
theorem hyp_w_real {X Z p1 w PZ PX e1 v1 Vd cP ζ ω : ℝ} (hX : 0 ≤ X) (hcP : 0 ≤ cP) (hVd : 0 ≤ Vd)
    (hz : |Z - X| ≤ cP * X + ζ) (hp1 : |p1 - PZ| ≤ e1) (hPZ : |PZ| ≤ v1) (hV : |Z * PZ - X * PX| ≤ Vd * |Z - X|)
    (hw : |w - Z * p1| ≤ cP * |Z * p1| + ω) :
    |w - X * PX| ≤ X * ((1 + cP) * (cP * (v1 + e1) + e1) + Vd * cP) + (ζ * (cP * (v1 + e1) + e1) + ω + Vd * ζ) := by
  have hZ : |Z| ≤ X + (cP * X + ζ) := by
    have := abs_sub_abs_le_abs_sub Z X
    rw [abs_of_nonneg hX] at this
    linarith
  have hZ0 : 0 ≤ X + (cP * X + ζ) := (abs_nonneg _).trans hZ
  have hp : |p1| ≤ v1 + e1 := by
    calc |p1| = |PZ + (p1 - PZ)| := by ring_nf
      _ ≤ |PZ| + |p1 - PZ| := abs_add_le _ _
      _ ≤ v1 + e1 := add_le_add hPZ hp1
  have h1 : |Z * p1| ≤ (X + (cP * X + ζ)) * (v1 + e1) := by
    rw [abs_mul]
    exact mul_le_mul hZ hp (abs_nonneg _) hZ0
  have h2 : |Z * (p1 - PZ)| ≤ (X + (cP * X + ζ)) * e1 := by
    rw [abs_mul]
    exact mul_le_mul hZ hp1 (abs_nonneg _) hZ0
  have h3 : cP * |Z * p1| ≤ cP * ((X + (cP * X + ζ)) * (v1 + e1)) := mul_le_mul_of_nonneg_left h1 hcP
  have h4 : Vd * |Z - X| ≤ Vd * (cP * X + ζ) := mul_le_mul_of_nonneg_left hz hVd
  calc |w - X * PX| = |(w - Z * p1) + Z * (p1 - PZ) + (Z * PZ - X * PX)| := by ring_nf
    _ ≤ |w - Z * p1| + |Z * (p1 - PZ)| + |Z * PZ - X * PX| := abs_add_three _ _ _
    _ ≤ (cP * ((X + (cP * X + ζ)) * (v1 + e1)) + ω) + (X + (cP * X + ζ)) * e1 + Vd * (cP * X + ζ) := by linarith
    _ = _ := by ring

/-- a bound linear in `X` that holds at both ends of `[0, T]` holds between -/
theorem linear_between {X T a b c d : ℝ} (hX : 0 ≤ X) (hXT : X ≤ T) (h0 : b ≤ d) (hT : a * T + b ≤ c * T + d) :
    a * X + b ≤ c * X + d := by
  rcases le_or_gt a c with h | h
  · have := mul_le_mul_of_nonneg_right h hX
    linarith
  · have := mul_le_mul_of_nonneg_left hXT (by linarith : 0 ≤ a - c)
    linarith

/-- `1/(4y)` from `2y = E(1 + α)`, `E I = 1`: with `|2y - E| ≤ εE` and `ε ≤ 1/2000`, `1/(4y)` is within `1.001εI/2` of
`I/2` and at most `1.001I/2` -/
theorem hyp_recip {y E I ε : ℝ} (hE : 0 < E) (hEI : E * I = 1) (hε : ε ≤ 1 / 2000) (hy : |2 * y - E| ≤ ε * E) :
    0 < y ∧ |1 / (4 * y) - I / 2| ≤ 1001 / 1000 * ε * (I / 2) ∧ 1 / (4 * y) ≤ 1001 / 1000 * (I / 2) := by
  have hI : 0 < I := by
    by_contra h
    nlinarith
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have hε0 : 0 ≤ ε := by
    by_contra h
    have := abs_nonneg (2 * y - E)
    nlinarith
  have hy1 : 1999 / 2000 * E ≤ 2 * y := by nlinarith
  have hy0 : 0 < y := by nlinarith
  -- `(1/(4y)) (2y) = 1/2` and `I E = 1`
  obtain ⟨q, hq⟩ : ∃ q, q = 1 / (4 * y) := ⟨_, rfl⟩
  have hqy : q * (2 * y) = 1 / 2 := by rw [hq]; field_simp; norm_num
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqle : q ≤ 1001 / 1000 * (I / 2) := by
    have h3 : q * (1999 / 2000 * E) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hy1 hq0.le).trans_eq hqy
    have h4 : q * (1999 / 2000 * E) * I ≤ 1 / 2 * I := mul_le_mul_of_nonneg_right h3 hI.le
    have h5 : q * (1999 / 2000 * E) * I = 1999 / 2000 * q := by linear_combination 1999 / 2000 * q * hEI
    rw [h5] at h4
    linarith
  rw [← hq]
  refine ⟨hy0, ?_, hqle⟩
  have e : q - I / 2 = -(q * (2 * y - E)) * I := by linear_combination I * hqy - q * hEI
  rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos hq0, abs_of_pos hI]
  have h6 : q * |2 * y - E| ≤ 1001 / 1000 * (I / 2) * (ε * E) := mul_le_mul hqle hy (abs_nonneg _) (by positivity)
  calc q * |2 * y - E| * I ≤ 1001 / 1000 * (I / 2) * (ε * E) * I := mul_le_mul_of_nonneg_right h6 hI.le
    _ = 1001 / 1000 * ε * (I / 2) := by linear_combination 1001 / 1000 * (I / 2) * ε * hEI

/-- the constants of the branch through `e^a`, in units of `U = u²`: the error `ε` of `2y`, the quotient's `e_D` and
slack `η`, and the last sum's `e_A` -/
structure HypConst (U ε eD η eA : ℝ) : Prop where
  U_pos : 0 < U
  U_le : U ≤ 1 / 2 ^ 105
  ε_nonneg : 0 ≤ ε
  ε_le : ε ≤ 54651 / 10000 * U
  eD_nonneg : 0 ≤ eD
  eD_le : eD ≤ 150001 / 10000 * U
  η_nonneg : 0 ≤ η
  η_le : η ≤ 1 / 100000 * U
  eA_nonneg : 0 ≤ eA
  eA_le : eA ≤ 30001 / 10000 * U

/-- `sinh` from `y ≈ e^a/2` and `q ≈ 1/(4y)`: `s = ADD(y, -q)` is within `9.83u² sinh a` for `e^{2a} ≥ 20.08` -/
theorem hyp_sub_real {U ε eD η eA E I y q s : ℝ} (h : HypConst U ε eD η eA) (hE1 : 1 ≤ E) (hEI : E * I = 1)
    (hE : 502 / 25 ≤ E ^ 2) (hy : |2 * y - E| ≤ ε * E) (hq : |q - 1 / (4 * y)| ≤ eD * (1 / (4 * y)) + η)
    (hs : |s - (y - q)| ≤ eA * |y - q|) :
    |s - (E - I) / 2| ≤ 983 / 100 * U * ((E - I) / 2) := by
  obtain ⟨hU, hU1, hε0, hε, hD0, hD, hη0, hη, hA0, hA⟩ := h
  have hU2 : U ≤ 1 / 100000000 := hU1.trans (by norm_num)
  have hE0 : 0 < E := by linarith
  have hI : 0 < I := by
    by_contra h
    nlinarith
  obtain ⟨-, r1, r2⟩ := hyp_recip hE0 hEI (by linarith) hy
  obtain ⟨X, hX⟩ : ∃ X, X = E ^ 2 := ⟨_, rfl⟩
  rw [← hX] at hE
  have hEX : E = X * I := by rw [hX]; linear_combination -E * hEI
  -- `Δ`, the error of `y - q`, as a multiple of `I/2`
  have hηE : η ≤ η * E := le_mul_of_one_le_right hη0 hE1
  have hd : |(y - q) - (E - I) / 2| ≤ (ε * X + 1001 / 1000 * ε + 1001 / 1000 * eD + 2 * η * X) * (I / 2) := by
    have h1 : |(2 * y - E) / 2| ≤ ε * E / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h2 : eD * (1 / (4 * y)) ≤ eD * (1001 / 1000 * (I / 2)) := mul_le_mul_of_nonneg_left r2 hD0
    calc |(y - q) - (E - I) / 2| = |(2 * y - E) / 2 - (q - 1 / (4 * y)) - (1 / (4 * y) - I / 2)| := by ring_nf
      _ ≤ |(2 * y - E) / 2| + |q - 1 / (4 * y)| + |1 / (4 * y) - I / 2| :=
          (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ ε * E / 2 + (eD * (1001 / 1000 * (I / 2)) + η * E) + 1001 / 1000 * ε * (I / 2) := by linarith
      _ = _ := by rw [hEX]; ring
  obtain ⟨D, hDd⟩ : ∃ D, D = ε * X + 1001 / 1000 * ε + 1001 / 1000 * eD + 2 * η * X := ⟨_, rfl⟩
  rw [← hDd] at hd
  have hS : (E - I) / 2 = (X - 1) * (I / 2) := by rw [hEX]; ring
  have hS0 : 0 ≤ (X - 1) * (I / 2) := mul_nonneg (by linarith) (by linarith)
  rw [hS] at hd ⊢
  have hX0 : 0 ≤ X := by linarith
  have hyq : |y - q| ≤ (X - 1) * (I / 2) + D * (I / 2) := by
    have := abs_sub_abs_le_abs_sub (y - q) ((X - 1) * (I / 2))
    rw [abs_of_nonneg hS0] at this
    linarith
  have htot : |s - (X - 1) * (I / 2)| ≤ (D + eA * (X - 1 + D)) * (I / 2) := by
    calc |s - (X - 1) * (I / 2)| = |(s - (y - q)) + ((y - q) - (X - 1) * (I / 2))| := by ring_nf
      _ ≤ |s - (y - q)| + |(y - q) - (X - 1) * (I / 2)| := abs_add_le _ _
      _ ≤ eA * ((X - 1) * (I / 2) + D * (I / 2)) + D * (I / 2) :=
          add_le_add (hs.trans (mul_le_mul_of_nonneg_left hyq hA0)) hd
      _ = _ := by ring
  refine htot.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  -- `D + e_A(X - 1 + D) ≤ 9.83 U (X - 1)`
  have d1 : ε * X ≤ 54651 / 10000 * U * X := mul_le_mul_of_nonneg_right hε hX0
  have d2 : η * X ≤ 1 / 100000 * U * X := mul_le_mul_of_nonneg_right hη hX0
  have hUX : 0 ≤ U * (X - 502 / 25) := mul_nonneg hU.le (by linarith)
  have hDb : D ≤ U * (54652 / 10000 * X + 205 / 10) := by rw [hDd]; linarith
  have d3 : eA * (X - 1 + D) ≤ 30001 / 10000 * U * (X - 1 + D) :=
    mul_le_mul_of_nonneg_right hA (by rw [hDd]; linarith [mul_nonneg hε0 hX0, mul_nonneg hη0 hX0])
  have d4 : U * D ≤ 1 / 100000000 * (U * (54652 / 10000 * X + 205 / 10)) :=
    mul_le_mul hU2 hDb (by rw [hDd]; linarith [mul_nonneg hε0 hX0, mul_nonneg hη0 hX0]) (by norm_num)
  linarith

/-- `cosh` from `y ≈ e^a/2` and `q ≈ 1/(4y)`: `s = ADD(y, q)` is within `8.96u² cosh a` for `e^{2a} ≥ 7.389` -/
theorem hyp_add_real {U ε eD η eA E I y q s : ℝ} (h : HypConst U ε eD η eA) (hE1 : 1 ≤ E) (hEI : E * I = 1)
    (hE : 7389 / 1000 ≤ E ^ 2) (hy : |2 * y - E| ≤ ε * E) (hq : |q - 1 / (4 * y)| ≤ eD * (1 / (4 * y)) + η)
    (hs : |s - (y + q)| ≤ eA * |y + q|) :
    |s - (E + I) / 2| ≤ 896 / 100 * U * ((E + I) / 2) := by
  obtain ⟨hU, hU1, hε0, hε, hD0, hD, hη0, hη, hA0, hA⟩ := h
  have hU2 : U ≤ 1 / 100000000 := hU1.trans (by norm_num)
  have hε1 : ε ≤ 1 / 2000 := by linarith
  have hE0 : 0 < E := by linarith
  have hI : 0 < I := by
    by_contra h
    nlinarith
  obtain ⟨hy0, r1, r2⟩ := hyp_recip hE0 hEI hε1 hy
  obtain ⟨X, hX⟩ : ∃ X, X = E ^ 2 := ⟨_, rfl⟩
  rw [← hX] at hE
  have hEX : E = X * I := by rw [hX]; linear_combination -E * hEI
  have hX0 : 0 ≤ X := by linarith
  -- the errors of `y` and of `1/(4y)` from `y` have opposite signs
  have hopp : |(y - E / 2) + (1 / (4 * y) - I / 2)| ≤ ε * (E - 999 / 1000 * I) / 2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = 2 * y - E := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 / (4 * y) := ⟨_, rfl⟩
    have hQy : Q * (2 * y) = 1 / 2 := by rw [hQ]; field_simp; norm_num
    have hQ0 : 0 < Q := by rw [hQ]; positivity
    rw [← hQ] at r1 r2 ⊢
    rw [← ht] at hy
    -- `Q - I/2 = -t Q I`, so the sum is `t(1/2 - Q I)`
    have e : (y - E / 2) + (Q - I / 2) = t * (1 / 2 - Q * I) := by
      rw [ht]
      linear_combination I * hQy - Q * hEI
    have hQlo : 999 / 1000 * (I / 2) ≤ Q := by
      have h1 := (abs_le.mp r1).1
      have h2 : 1001 / 1000 * ε * (I / 2) ≤ 1 / 1000 * (I / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have hII : I * I ≤ 1 / 7 := by
      have h3 : X * (I * I) = 1 := by rw [hX]; linear_combination (E * I + 1) * hEI
      have h4 : 0 ≤ I * I := by positivity
      nlinarith
    have hQI : Q * I ≤ 1 / 2 := by
      have h5 : Q * I ≤ 1001 / 1000 * (I / 2) * I := mul_le_mul_of_nonneg_right r2 hI.le
      nlinarith
    have hQI2 : 999 / 1000 * (I / 2) * I ≤ Q * I := mul_le_mul_of_nonneg_right hQlo hI.le
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 / 2 - Q * I)]
    have h6 : 1 / 2 - Q * I ≤ 1 / 2 - 999 / 1000 * (I / 2) * I := by linarith
    calc |t| * (1 / 2 - Q * I) ≤ ε * E * (1 / 2 - 999 / 1000 * (I / 2) * I) :=
          mul_le_mul hy h6 (by linarith) (by positivity)
      _ = ε * (E - 999 / 1000 * I) / 2 := by linear_combination -(999 / 2000 * ε * I) * hEI
  have hηE : η ≤ η * E := le_mul_of_one_le_right hη0 hE1
  have hd : |(y + q) - (E + I) / 2| ≤ (ε * X - 999 / 1000 * ε + 1001 / 1000 * eD + 2 * η * X) * (I / 2) := by
    have h2 : eD * (1 / (4 * y)) ≤ eD * (1001 / 1000 * (I / 2)) := mul_le_mul_of_nonneg_left r2 hD0
    calc |(y + q) - (E + I) / 2| = |((y - E / 2) + (1 / (4 * y) - I / 2)) + (q - 1 / (4 * y))| := by ring_nf
      _ ≤ |(y - E / 2) + (1 / (4 * y) - I / 2)| + |q - 1 / (4 * y)| := abs_add_le _ _
      _ ≤ ε * (E - 999 / 1000 * I) / 2 + (eD * (1001 / 1000 * (I / 2)) + η * E) := by linarith
      _ = _ := by rw [hEX]; ring
  obtain ⟨D, hDd⟩ : ∃ D, D = ε * X - 999 / 1000 * ε + 1001 / 1000 * eD + 2 * η * X := ⟨_, rfl⟩
  rw [← hDd] at hd
  have hεX : ε ≤ ε * X := le_mul_of_one_le_right hε0 (by linarith)
  have hDn : 0 ≤ D := by rw [hDd]; linarith [mul_nonneg hη0 hX0]
  have hS : (E + I) / 2 = (X + 1) * (I / 2) := by rw [hEX]; ring
  have hS0 : 0 ≤ (X + 1) * (I / 2) := mul_nonneg (by linarith) (by linarith)
  rw [hS] at hd ⊢
  have hyq : |y + q| ≤ (X + 1) * (I / 2) + D * (I / 2) := by
    have := abs_sub_abs_le_abs_sub (y + q) ((X + 1) * (I / 2))
    rw [abs_of_nonneg hS0] at this
    linarith
  have htot : |s - (X + 1) * (I / 2)| ≤ (D + eA * (X + 1 + D)) * (I / 2) := by
    calc |s - (X + 1) * (I / 2)| = |(s - (y + q)) + ((y + q) - (X + 1) * (I / 2))| := by ring_nf
      _ ≤ |s - (y + q)| + |(y + q) - (X + 1) * (I / 2)| := abs_add_le _ _
      _ ≤ eA * ((X + 1) * (I / 2) + D * (I / 2)) + D * (I / 2) :=
          add_le_add (hs.trans (mul_le_mul_of_nonneg_left hyq hA0)) hd
      _ = _ := by ring
  refine htot.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  -- `D + e_A(X + 1 + D) ≤ 8.96 U (X + 1)`
  have d1 : ε * (X - 999 / 1000) ≤ 54651 / 10000 * U * (X - 999 / 1000) :=
    mul_le_mul_of_nonneg_right hε (by linarith)
  have d2 : η * X ≤ 1 / 100000 * U * X := mul_le_mul_of_nonneg_right hη hX0
  have hUX : 0 ≤ U * (X - 7389 / 1000) := mul_nonneg hU.le (by linarith)
  have hDb : D ≤ U * (54652 / 10000 * X + 9556 / 1000) := by rw [hDd]; linarith
  have d3 : eA * (X + 1 + D) ≤ 30001 / 10000 * U * (X + 1 + D) := mul_le_mul_of_nonneg_right hA (by linarith)
  have d4 : U * D ≤ 1 / 100000000 * (U * (54652 / 10000 * X + 9556 / 1000)) := mul_le_mul hU2 hDb hDn (by norm_num)
  linarith

/-- `y` alone, above `a_h = 40`: `y ≈ e^a/2` is within `κu²` of `sinh a` and of `cosh a` for `κ ≥ 8.96`, as `e^{-a}/2`
is below `2^{-108}` of it -/
theorem hyp_far_real {U ε eD η eA E I y κ : ℝ} (h : HypConst U ε eD η eA) (hE1 : 1 ≤ E) (hEI : E * I = 1)
    (hU : 1 ≤ U * 2 ^ 106) (hE : 2 ^ 108 ≤ E ^ 2) (hy : |2 * y - E| ≤ ε * E) (hκ : 896 / 100 ≤ κ) (hκ' : κ ≤ 10) :
    |y - (E - I) / 2| ≤ κ * U * ((E - I) / 2) ∧ |y - (E + I) / 2| ≤ κ * U * ((E + I) / 2) := by
  have hI : 0 < I := by
    by_contra h
    nlinarith
  have hU0 := h.U_pos
  have hU1 : U ≤ 1 / 100000000 := h.U_le.trans (by norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = E ^ 2 := ⟨_, rfl⟩
  rw [← hX] at hE
  have hEX : E = X * I := by rw [hX]; linear_combination -E * hEI
  have h1 : |y - E / 2| ≤ 54651 / 10000 * U * X * (I / 2) := by
    have h2 : ε * E ≤ 54651 / 10000 * U * E := mul_le_mul_of_nonneg_right h.ε_le (by linarith)
    have h3 : |y - E / 2| = |2 * y - E| / 2 := by
      rw [show y - E / 2 = (2 * y - E) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h3]
    calc |2 * y - E| / 2 ≤ 54651 / 10000 * U * E / 2 := by linarith
      _ = 54651 / 10000 * U * X * (I / 2) := by rw [hEX]; ring
  have hUX : 4 ≤ U * X := by
    calc (4 : ℝ) ≤ U * 2 ^ 106 * 4 := by linarith
      _ = U * 2 ^ 108 := by ring
      _ ≤ U * X := mul_le_mul_of_nonneg_left hE hU0.le
  have hκX : 896 / 100 * (U * X) ≤ κ * (U * X) := mul_le_mul_of_nonneg_right hκ (by linarith)
  have hκU : κ * U ≤ 1 := by nlinarith
  have hκU0 : 0 ≤ κ * U := mul_nonneg (by linarith) hU0.le
  have hbr1 : 54651 / 10000 * U * X + 1 ≤ κ * U * (X - 1) := by
    have e : κ * U * (X - 1) = κ * (U * X) - κ * U := by ring
    rw [e]
    linarith
  have hbr2 : 54651 / 10000 * U * X + 1 ≤ κ * U * (X + 1) := by
    have e : κ * U * (X + 1) = κ * (U * X) + κ * U := by ring
    rw [e]
    linarith
  have hI2 : 0 ≤ I / 2 := by linarith
  constructor
  · calc |y - (E - I) / 2| = |(y - E / 2) + I / 2| := by ring_nf
      _ ≤ |y - E / 2| + |I / 2| := abs_add_le _ _
      _ ≤ (54651 / 10000 * U * X + 1) * (I / 2) := by rw [abs_of_nonneg hI2]; linarith
      _ ≤ κ * U * (X - 1) * (I / 2) := mul_le_mul_of_nonneg_right hbr1 hI2
      _ = _ := by rw [hEX]; ring
  · calc |y - (E + I) / 2| = |(y - E / 2) - I / 2| := by ring_nf
      _ ≤ |y - E / 2| + |I / 2| := abs_sub _ _
      _ ≤ (54651 / 10000 * U * X + 1) * (I / 2) := by rw [abs_of_nonneg hI2]; linarith
      _ ≤ κ * U * (X + 1) * (I / 2) := mul_le_mul_of_nonneg_right hbr2 hI2
      _ = _ := by rw [hEX]; ring

end ExpansionBounds
