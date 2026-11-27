import ExpansionBounds.Facts
import FloatSpec.src.Prop.Relative

/-!
# Binary64 with gradual underflow

Assumption (A2u) replaces (A2) for binary64: the format keeps its subnormals and no result overflows. `RNb E` rounds
to nearest, ties to even, in `FLT` of precision `p` and least exponent `E`; binary64 has `p = 53` and `E = -1074`.

* A sum of two multiples of `2^E` rounds as under (A2) (`RNb_add`), so every sum the algorithms form on binary64
  numbers is that of the model.
* Any other rounding is `z(1 + ε) + η` with `|ε| ≤ ū`, `|η| ≤ 2^{E-1}` and `εη = 0` (`RNb_model`). It is the model's
  where `|z| ≥ 2^{E+p-1}` (`RNb_eq_RN`), and within `2^{E-1}` of `z` below (`RNb_err_small`).
* TwoProd by one fused multiply-add returns `(q, e)` with `|q + e - ab| ≤ 2^{E-1}`, `|q| ≤ (1 + u)|ab| + 2^{E-1}` and
  `|e| ≤ ū|ab| + 2^E` (`twoProdB_spec`); `q + e = ab` where `|ab - q| ≥ 2^{E+p-1}`.
-/

namespace ExpansionBounds

open FloatSpec.Core.Generic_fmt (roundR)

variable (p : ℤ) [Prec_gt_0 p] (E : ℤ)

/-- rounding to nearest, ties to even, with subnormals below `2^{E+p-1}` and no overflow -/
noncomputable def RNb (z : ℝ) : ℝ :=
  roundR 2 (FloatSpec.Core.FLT.FLT_exp p E) (FloatSpec.Core.Generic_fmt.Znearest tieEven) z

/-- above the subnormals, the rounding of the model -/
theorem RNb_eq_RN {z : ℝ} (hz : (2 : ℝ) ^ (E + p - 1) ≤ |z|) : RNb p E z = RN p z :=
  FloatSpec.Core.FLT.round_FLT_FLX (prec := p) (emin := E) 2 _ z (by exact_mod_cast hz)

/-- a sum of two multiples of `2^E` rounds as in the model -/
theorem RNb_add {a b : ℝ} (ha : Mult E a) (hb : Mult E b) : RNb p E (a + b) = RN p (a + b) :=
  roundR_FLT_eq_FLX p _ (ha.add hb)

/-- a difference of two multiples of `2^E` rounds as in the model -/
theorem RNb_sub {a b : ℝ} (ha : Mult E a) (hb : Mult E b) : RNb p E (a - b) = RN p (a - b) :=
  roundR_FLT_eq_FLX p _ (ha.sub hb)

/-- the standard model with an absolute term: `RNb(z) = z(1 + ε) + η`, `|ε| ≤ ū`, `|η| ≤ 2^{E-1}`, `εη = 0` -/
theorem RNb_model (z : ℝ) : ∃ ε η : ℝ, |ε| ≤ us p ∧ |η| ≤ (2 : ℝ) ^ (E - 1) ∧ ε * η = 0 ∧
    RNb p E z = z * (1 + ε) + η := by
  obtain ⟨ε, η, hε, hη, h0, h⟩ :=
    relative_error_N_FLT'_ex (beta := 2) (choice := tieEven) (prec := p) (emin := E) z (by norm_num)
  refine ⟨ε, η, ?_, ?_, h0, ?_⟩
  · simpa [us, u_ro_eq] using hε
  · rw [zpow_sub₀ two_ne_zero, zpow_one]
    push_cast at hη
    linarith
  · simpa [RNb, FloatSpec.Calc.Round.round] using h

/-- `|RNb(z) - z| ≤ max(ū|z|, 2^{E-1})` -/
theorem RNb_err_max (z : ℝ) : |RNb p E z - z| ≤ max (us p * |z|) ((2 : ℝ) ^ (E - 1)) := by
  obtain ⟨ε, η, hε, hη, h0, h⟩ := RNb_model p E z
  rw [h]
  rcases mul_eq_zero.mp h0 with hε0 | hη0
  · subst hε0
    simp only [add_zero, mul_one, add_sub_cancel_left]
    exact le_max_of_le_right hη
  · subst hη0
    have : z * (1 + ε) + 0 - z = z * ε := by ring
    rw [this, abs_mul, mul_comm]
    exact le_max_of_le_left (mul_le_mul_of_nonneg_right hε (abs_nonneg z))

omit [Prec_gt_0 p] in
theorem us_nonneg : 0 ≤ us p := le_of_lt (div_pos (u_pos p) (by linarith [u_pos p]))

/-- `|RNb(z) - z| ≤ ū|z| + 2^{E-1}` -/
theorem RNb_err (z : ℝ) : |RNb p E z - z| ≤ us p * |z| + (2 : ℝ) ^ (E - 1) :=
  (RNb_err_max p E z).trans (max_le (by linarith [zpow_pos (two_pos : (0 : ℝ) < 2) (E - 1)])
    (by linarith [mul_nonneg (us_nonneg p) (abs_nonneg z)]))

/-- below `2^{E+p-1}` the rounding moves `z` by at most `2^{E-1}` -/
theorem RNb_err_small {z : ℝ} (hz : |z| < (2 : ℝ) ^ (E + p - 1)) : |RNb p E z - z| ≤ (2 : ℝ) ^ (E - 1) := by
  refine (RNb_err_max p E z).trans (max_le ?_ le_rfl)
  have hus : us p * (2 : ℝ) ^ (E + p - 1) ≤ (2 : ℝ) ^ (E - 1) := by
    have hu : u p * (2 : ℝ) ^ (E + p - 1) = (2 : ℝ) ^ (E - 1) := by
      unfold u
      rw [← zpow_add₀ two_ne_zero]
      ring_nf
    have : us p ≤ u p := us_le_u p
    nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) (E + p - 1)]
  calc us p * |z| ≤ us p * (2 : ℝ) ^ (E + p - 1) := mul_le_mul_of_nonneg_left hz.le (us_nonneg p)
    _ ≤ _ := hus

/-- `|RNb(z)| ≤ (1 + u)|z| + 2^{E-1}` -/
theorem abs_RNb_le (z : ℝ) : |RNb p E z| ≤ (1 + u p) * |z| + (2 : ℝ) ^ (E - 1) := by
  have h1 := RNb_err p E z
  have h2 := us_le_u p
  have h3 : |RNb p E z| ≤ |RNb p E z - z| + |z| := by
    calc |RNb p E z| = |(RNb p E z - z) + z| := by ring_nf
      _ ≤ |RNb p E z - z| + |z| := abs_add_le _ _
  nlinarith [abs_nonneg z]

omit [Prec_gt_0 p] in
/-- the result is a multiple of `2^E` -/
theorem RNb_mult (z : ℝ) : Mult E (RNb p E z) := by
  refine Mult.mono ⟨FloatSpec.Core.Generic_fmt.Znearest tieEven
    (FloatSpec.Core.Generic_fmt.scaled_mantissa 2 (FloatSpec.Core.FLT.FLT_exp p E) z), ?_⟩
    (show E ≤ FloatSpec.Core.Generic_fmt.cexp 2 (FloatSpec.Core.FLT.FLT_exp p E) z from
      by unfold FloatSpec.Core.Generic_fmt.cexp FloatSpec.Core.FLT.FLT_exp; exact le_max_right _ _)
  simp only [RNb, roundR]
  push_cast
  rfl

/-- the result is in `F p` -/
theorem F_RNb (z : ℝ) : F p (RNb p E z) := by
  have h := FloatSpec.Core.Generic_fmt.generic_format_round 2 (FloatSpec.Core.FLT.FLT_exp p E)
    (FloatSpec.Core.Generic_fmt.Znearest tieEven) z
  rw [FloatSpec.Core.Generic_fmt.round_to_generic_int_eq_roundR] at h
  have h' := FloatSpec.Core.FLT.generic_format_FLX_FLT (prec := p) (emin := E) 2 (RNb p E z) ⟨by norm_num, h⟩
  simpa [F, Std.Do.wp, Std.Do.PostCond.noThrow, pure] using h'

/-- TwoProd by one fused multiply-add in binary64: `q = RNb(ab)` and `e = RNb(ab - q)` -/
noncomputable def twoProdB (a b : ℝ) : ℝ × ℝ :=
  let q := RNb p E (a * b)
  (q, RNb p E (a * b - q))

/-- TwoProd with subnormals: `q + e` within `2^{E-1}` of `ab`, exactly `ab` where `|ab - q| ≥ 2^{E+p-1}`;
`|q| ≤ (1 + u)|ab| + 2^{E-1}` and `|e| ≤ ū|ab| + 2^E` -/
theorem twoProdB_spec {a b : ℝ} (ha : F p a) (hb : F p b) :
    |(twoProdB p E a b).1 + (twoProdB p E a b).2 - a * b| ≤ (2 : ℝ) ^ (E - 1) ∧
      |(twoProdB p E a b).1| ≤ (1 + u p) * |a * b| + (2 : ℝ) ^ (E - 1) ∧
      |(twoProdB p E a b).2| ≤ us p * |a * b| + (2 : ℝ) ^ E := by
  set q := RNb p E (a * b) with hq
  set z := a * b - q with hz
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (E - 1) := zpow_pos two_pos _
  have hE : (2 : ℝ) ^ E = 2 * (2 : ℝ) ^ (E - 1) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one]; ring
  -- `|z| ≤ max(ū|ab|, 2^{E-1})`
  have hzq : |z| ≤ max (us p * |a * b|) ((2 : ℝ) ^ (E - 1)) := by
    rw [hz, abs_sub_comm]; exact RNb_err_max p E _
  have hsum : |(twoProdB p E a b).1 + (twoProdB p E a b).2 - a * b| ≤ (2 : ℝ) ^ (E - 1) := by
    show |q + RNb p E z - a * b| ≤ _
    have he : q + RNb p E z - a * b = RNb p E z - z := by rw [hz]; ring
    rw [he]
    by_cases hbig : (2 : ℝ) ^ (E + p - 1) ≤ |z|
    · -- `z` is above the subnormals, so `ab` is too, `q` is the model's and `z` is in `F p`
      have hus := us_le_u p
      have hup : u p ≤ 1 := by
        unfold u; exact zpow_le_one_of_nonpos₀ (by norm_num) (by linarith [(Prec_gt_0.pos : 0 < p)])
      have hab : (2 : ℝ) ^ (E + p - 1) ≤ |a * b| := by
        have hlt : (2 : ℝ) ^ (E - 1) < (2 : ℝ) ^ (E + p - 1) :=
          zpow_lt_zpow_right₀ (by norm_num) (by linarith [(Prec_gt_0.pos : 0 < p)])
        rcases le_max_iff.mp (hbig.trans hzq) with h | h
        · nlinarith [abs_nonneg (a * b), us_nonneg p]
        · linarith
      have hqRN : q = RN p (a * b) := RNb_eq_RN p E hab
      obtain ⟨hc1, -, -⟩ := facts_c p ha hb
      have hzF : RN p z = z := by
        have : (twoProd p a b).2 = a * b - (twoProd p a b).1 := by linarith
        simpa [twoProd, hz, hqRN] using this
      rw [RNb_eq_RN p E hbig, hzF, sub_self, abs_zero]
      exact hpow.le
    · exact RNb_err_small p E (not_le.mp hbig)
  refine ⟨hsum, abs_RNb_le p E _, ?_⟩
  show |RNb p E z| ≤ _
  have h1 : |RNb p E z| ≤ |RNb p E z - z| + |z| := by
    calc |RNb p E z| = |(RNb p E z - z) + z| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h2 : |RNb p E z - z| ≤ (2 : ℝ) ^ (E - 1) := by
    have : RNb p E z - z = q + RNb p E z - a * b := by rw [hz]; ring
    rw [this]; exact hsum
  have h3 : |z| ≤ us p * |a * b| + (2 : ℝ) ^ (E - 1) :=
    hzq.trans (max_le (by linarith) (by nlinarith [us_nonneg p, abs_nonneg (a * b)]))
  rw [hE]
  linarith

end ExpansionBounds
