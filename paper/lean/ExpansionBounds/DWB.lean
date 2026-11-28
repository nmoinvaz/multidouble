import ExpansionBounds.DWTimesDW2
import ExpansionBounds.DWTimesFP3
import ExpansionBounds.Underflow
import ExpansionBounds.DWDiv

/-!
# The double-word products with subnormals

`DD::exp` and `DD::ln` in binary64 round their products and fused multiply-adds with subnormals (`RNb`); their sums
of binary64 numbers round as in the model (`RNb_add`), so the algorithms below keep the model's `RN` on sums.

* DWTimesFP3 by an integer, on multiples of `2^E`, is the model's (`dwTimesFP3B_int`): every value it rounds is a
  multiple of `2^E`. This is the reduction's `c_ℓ k`.
* TwoProd is the model's where `|ab| ≥ 2^{E+2p}` (`twoProdB_big`): `ab - RN(ab)` is then a multiple of `2^E`.
-/

namespace ExpansionBounds

variable (p : ℤ) [Prec_gt_0 p] (E : ℤ)

/-- on a multiple of `2^E`, the rounding with subnormals is the model's -/
theorem RNb_of_mult {z : ℝ} (hz : Mult E z) : RNb p E z = RN p z := roundR_FLT_eq_FLX p _ hz

omit [Prec_gt_0 p] in
/-- a multiple of `2^E` times an integer is one -/
theorem Mult.mul_int {z : ℝ} (hz : Mult E z) (k : ℤ) : Mult E (z * k) := by
  obtain ⟨m, rfl⟩ := hz
  exact ⟨m * k, by push_cast; ring⟩

/-- DWTimesFP3 with its product and fused multiply-adds rounded with subnormals -/
noncomputable def dwTimesFP3B (x : ℝ × ℝ) (y : ℝ) : ℝ × ℝ :=
  fastTwoSum p (twoProdB p E x.1 y).1 (RNb p E ((twoProdB p E x.1 y).2 + x.2 * y))

/-- DWTimesFP3 by an integer, on multiples of `2^E`, is the model's: every value it rounds is a multiple of `2^E` -/
theorem dwTimesFP3B_int {x : ℝ × ℝ} (h1 : Mult E x.1) (h2 : Mult E x.2) (k : ℤ) :
    dwTimesFP3B p E x k = dwTimesFP3 p x k := by
  have m1 : Mult E (x.1 * k) := h1.mul_int E k
  have mq : Mult E (RN p (x.1 * k)) := RN_mult p m1
  have m2 : Mult E (x.1 * k - RN p (x.1 * k)) := m1.sub mq
  have me : Mult E (RN p (x.1 * k - RN p (x.1 * k))) := RN_mult p m2
  have m3 : Mult E (RN p (x.1 * k - RN p (x.1 * k)) + x.2 * k) := me.add (h2.mul_int E k)
  simp only [dwTimesFP3B, dwTimesFP3, twoProdB, twoProd, RNb_of_mult p E m1, RNb_of_mult p E m2,
    RNb_of_mult p E m3]

omit [Prec_gt_0 p] in
/-- a nonzero float is a multiple of `2^e` with `2^{e+p-1} ≤ |a| < 2^{e+p}` -/
theorem F_exp {a : ℝ} (ha : F p a) (h0 : a ≠ 0) :
    ∃ e : ℤ, Mult e a ∧ (2 : ℝ) ^ (e + p - 1) ≤ |a| ∧ |a| < (2 : ℝ) ^ (e + p) := by
  have hlo : (2 : ℝ) ^ (FloatSpec.Core.Raux.mag 2 a - p + p - 1) ≤ |a| := by
    have := FloatSpec.Core.Raux.bpow_mag_le 2 a (by norm_num) h0
    convert this using 2
    ring
  refine ⟨FloatSpec.Core.Raux.mag 2 a - p, mult_of_F p ha hlo, hlo, ?_⟩
  have := FloatSpec.Core.Raux.bpow_mag_gt 2 a (by norm_num)
  convert this using 2
  ring

/-- TwoProd is the model's where `|ab| ≥ 2^{E+2p}`: `RN(ab)` is a multiple of `2^E`, and so is `ab - RN(ab)` -/
theorem twoProdB_big (hp : 1 < p) {a b : ℝ} (ha : F p a) (hb : F p b)
    (hab : (2 : ℝ) ^ (E + 2 * p) ≤ |a * b|) : twoProdB p E a b = twoProd p a b := by
  have hT : (2 : ℝ) ^ (E + p - 1) ≤ |a * b| :=
    le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hab
    exact absurd hab (not_le.mpr (zpow_pos two_pos _))
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hab
    exact absurd hab (not_le.mpr (zpow_pos two_pos _))
  obtain ⟨ea, hma, -, hal⟩ := F_exp p ha ha0
  obtain ⟨eb, hmb, -, hbl⟩ := F_exp p hb hb0
  -- `ea + eb ≥ E`: `2^{E+2p} ≤ |ab| < 2^{ea+eb+2p}`
  have hE : E ≤ ea + eb := by
    have h1 : |a * b| < (2 : ℝ) ^ (ea + eb + 2 * p) := by
      rw [abs_mul, show ea + eb + 2 * p = (ea + p) + (eb + p) by ring, zpow_add₀ two_ne_zero]
      exact mul_lt_mul'' hal hbl (abs_nonneg _) (abs_nonneg _)
    have h2 := hab.trans_lt h1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
    omega
  have hm : Mult (ea + eb) (a * b) := hma.mul hmb
  have hq : Mult (ea + eb) (RN p (a * b)) := RN_mult p hm
  have hz : Mult E (a * b - RN p (a * b)) := (hm.sub hq).mono hE
  have hq' : RNb p E (a * b) = RN p (a * b) := RNb_eq_RN p E hT
  simp only [twoProdB, twoProd, hq', RNb_of_mult p E hz]

/-- DWTimesDW2 with its products and fused multiply-adds rounded with subnormals:
`(c_h, c_ℓ1) = TwoProd(x_h, y_h)`, `t_ℓ = RNb(x_h y_ℓ)`, `c_ℓ2 = RNb(t_ℓ + x_ℓ y_h)`, `c_ℓ3 = RN(c_ℓ1 + c_ℓ2)` and
`(z_h, z_ℓ) = FastTwoSum(c_h, c_ℓ3)` -/
noncomputable def dwTimesDW2B (x y : ℝ × ℝ) : ℝ × ℝ :=
  fastTwoSum p (twoProdB p E x.1 y.1).1
    (RN p ((twoProdB p E x.1 y.1).2 + RNb p E (RNb p E (x.1 * y.2) + x.2 * y.1)))

/-- where `|x_h y_h| ≥ 2^{E+2p}` and the roundings of `x_h y_ℓ` and of `t_ℓ + x_ℓ y_h` are the model's, the run is
the model's -/
theorem dwTimesDW2B_eq (hp : 1 < p) {x y : ℝ × ℝ} (hxh : F p x.1) (hyh : F p y.1)
    (hab : (2 : ℝ) ^ (E + 2 * p) ≤ |x.1 * y.1|) (ht : RNb p E (x.1 * y.2) = RN p (x.1 * y.2))
    (hc : RNb p E (RN p (x.1 * y.2) + x.2 * y.1) = RN p (RN p (x.1 * y.2) + x.2 * y.1)) :
    dwTimesDW2B p E x y = dwTimesDW2 p x y := by
  simp only [dwTimesDW2B, dwTimesDW2, twoProdB_big p E hp hxh hyh hab, ht, hc]

omit [Prec_gt_0 p] in
/-- the error of the run on real numbers: with `c_h + c_ℓ1` within `η` of `x_h y_h`, `t_ℓ` within `E_2` of `x_h y_ℓ`,
`c_ℓ2` within `E_3` of `t_ℓ + x_ℓ y_h`, `|c_ℓ2| ≤ C_2`, and `c_ℓ3` within `ū` of `c_ℓ1 + c_ℓ2`, relatively, the sum
`c_h + c_ℓ3` is within `η + E_2 + E_3 + ū(ū|x_h y_h| + 2η + C_2) + |x_ℓ y_ℓ|` of `xy` -/
theorem dwB_diff {a b c d q e1 t c2 c3 E2 E3 C2 us η : ℝ} (hus : 0 ≤ us) (h1 : |q + e1 - a * c| ≤ η)
    (h2 : |e1| ≤ us * |a * c| + 2 * η) (h3 : |t - a * d| ≤ E2) (h4 : |c2 - (t + b * c)| ≤ E3) (hc2 : |c2| ≤ C2)
    (h5 : |c3 - (e1 + c2)| ≤ us * |e1 + c2|) :
    |q + c3 - (a + b) * (c + d)| ≤ η + E2 + E3 + us * (us * |a * c| + 2 * η + C2) + |b * d| := by
  have hs : |e1 + c2| ≤ us * |a * c| + 2 * η + C2 := (abs_add_le _ _).trans (add_le_add h2 hc2)
  have h5' := h5.trans (mul_le_mul_of_nonneg_left hs hus)
  have e : q + c3 - (a + b) * (c + d) =
      (q + e1 - a * c) + (t - a * d) + (c2 - (t + b * c)) + (c3 - (e1 + c2)) - b * d := by ring
  rw [e]
  calc _ ≤ |q + e1 - a * c| + |t - a * d| + |c2 - (t + b * c)| + |c3 - (e1 + c2)| + |b * d| := by
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

set_option maxHeartbeats 2000000 in
/-- DWTimesDW2 with subnormals, for `p ≥ 5` and double words `x` and `y`: a double word within
`e_P|xy| + 2^{E+4}` of `xy`, `e_P = 5u²/(1 + u)²`. Where `|x_h y_h| ≥ 2^{E+2p}` and the roundings of `x_h y_ℓ` and
`t_ℓ + x_ℓ y_h` are the model's, the run is the model's and Theorem 2.7 applies; where one of the two is not, its
argument lies below `2^{E+p-1}` and the error is at most `(3 + u)u²|x_h y_h| + 7η_0`; and where
`|x_h y_h| < 2^{E+2p}`, `u²|x_h y_h| < 2^E` and the error is at most `18η_0`, `η_0 = 2^{E-1}`. Where
`|xy| ≥ 2^{E+2p+1}` and `p ≥ 10`, `7η_0 ≤ (7/4)u²|xy|` and the error is within `e_P|xy|`, as in the model -/
theorem dwTimesDW2B_good (hp : 5 ≤ p) {x y : ℝ × ℝ} (hx : DW p x) (hy : DW p y) :
    DW p (dwTimesDW2B p E x y) ∧
      |dwVal (dwTimesDW2B p E x y) - dwVal x * dwVal y| ≤
        5 * u p ^ 2 / (1 + u p) ^ 2 * |dwVal x * dwVal y| + (2 : ℝ) ^ (E + 4) ∧
      (10 ≤ p → (2 : ℝ) ^ (E + 2 * p + 1) ≤ |dwVal x * dwVal y| →
        |dwVal (dwTimesDW2B p E x y) - dwVal x * dwVal y| ≤ 5 * u p ^ 2 / (1 + u p) ^ 2 * |dwVal x * dwVal y|) := by
  have hp1 : 1 < p := by omega
  obtain ⟨hxh, hxl, hxd⟩ := hx
  obtain ⟨hyh, hyl, hyd⟩ := hy
  have hu0 := u_pos p
  have hu32 : u p ≤ 1 / 32 := by
    unfold u
    calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-5 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 32 := by norm_num
  have hus := us_le_u p
  have hus0 := us_nonneg p
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only at hxh hxl hxd hyh hyl hyd ⊢
  have hb : |b| ≤ u p * |a| := dw_lo_le_u p hxd
  have hd : |d| ≤ u p * |c| := dw_lo_le_u p hyd
  -- `η_0 = 2^{E-1}`, `u 2^{E+p-1} = η_0`, `u² 2^{E+2p} = 2η_0`
  set η := (2 : ℝ) ^ (E - 1) with hηd
  have hη0 : 0 < η := zpow_pos two_pos _
  have h2E : (2 : ℝ) ^ E = 2 * η := by rw [hηd, zpow_sub₀ two_ne_zero, zpow_one]; ring
  have hT : u p * (2 : ℝ) ^ (E + p - 1) = η := by
    unfold u; rw [← zpow_add₀ two_ne_zero, hηd]; ring_nf
  have hT2 : u p ^ 2 * (2 : ℝ) ^ (E + 2 * p) = 2 * η := by
    unfold u; rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ two_ne_zero, ← h2E]; ring_nf
  have hTp : u p * (2 : ℝ) ^ (E + p) = 2 * η := by
    unfold u; rw [← zpow_add₀ two_ne_zero, ← h2E]; ring_nf
  have h2 : (2 : ℝ) ^ (E + 4) = 32 * η := by
    rw [hηd, show E + 4 = (E - 1) + 5 by ring, zpow_add₀ two_ne_zero]; norm_num; ring
  -- the products' magnitudes
  set A := |a * c| with hAd
  have hA0 : 0 ≤ A := abs_nonneg _
  have had : |a * d| ≤ u p * A := by
    rw [abs_mul, hAd, abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg c, abs_nonneg d]
  have hbc : |b * c| ≤ u p * A := by
    rw [abs_mul, hAd, abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg c, abs_nonneg b]
  have hxy : (1 - u p) ^ 2 * A ≤ |(a + b) * (c + d)| := by
    have ha' : (1 - u p) * |a| ≤ |a + b| := by
      have := abs_sub_abs_le_abs_sub a (-b)
      rw [sub_neg_eq_add, abs_neg] at this
      nlinarith
    have hc' : (1 - u p) * |c| ≤ |c + d| := by
      have := abs_sub_abs_le_abs_sub c (-d)
      rw [sub_neg_eq_add, abs_neg] at this
      nlinarith
    rw [abs_mul, hAd, abs_mul]
    have h1u : 0 ≤ 1 - u p := by linarith
    calc (1 - u p) ^ 2 * (|a| * |c|) = ((1 - u p) * |a|) * ((1 - u p) * |c|) := by ring
      _ ≤ |a + b| * |c + d| := mul_le_mul ha' hc' (by positivity) (abs_nonneg _)
  -- `(3 + u)u²|x_h y_h| ≤ e_P|xy|`
  have heP : (3 + u p) * u p ^ 2 * A ≤ 5 * u p ^ 2 / (1 + u p) ^ 2 * |(a + b) * (c + d)| := by
    have h1 : (0 : ℝ) < (1 + u p) ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    have h3 : (3 + u p) * (1 + u p) ^ 2 ≤ 5 * (1 - u p) ^ 2 := by nlinarith
    calc (3 + u p) * u p ^ 2 * A * (1 + u p) ^ 2 = u p ^ 2 * A * ((3 + u p) * (1 + u p) ^ 2) := by ring
      _ ≤ u p ^ 2 * A * (5 * (1 - u p) ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 5 * u p ^ 2 * ((1 - u p) ^ 2 * A) := by ring
      _ ≤ 5 * u p ^ 2 * |(a + b) * (c + d)| := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hePn : 0 ≤ 5 * u p ^ 2 / (1 + u p) ^ 2 * |(a + b) * (c + d)| := by positivity
  -- above `2^{E+2p+1}` and for `p ≥ 10`, `(3 + u)u²|x_h y_h| + 7η_0 ≤ e_P|xy|`
  have hrelK : 10 ≤ p → (2 : ℝ) ^ (E + 2 * p + 1) ≤ |(a + b) * (c + d)| →
      (3 + u p) * u p ^ 2 * A + 7 * η ≤ 5 * u p ^ 2 / (1 + u p) ^ 2 * |(a + b) * (c + d)| := fun h10 hxy' => by
    have hu10 : u p ≤ 1 / 1024 := by
      unfold u
      calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-10 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 1024 := by norm_num
    have h4η : 4 * η ≤ u p ^ 2 * |(a + b) * (c + d)| := by
      have h := mul_le_mul_of_nonneg_left hxy' (by positivity : (0 : ℝ) ≤ u p ^ 2)
      rw [show E + 2 * p + 1 = (E + 2 * p) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one, ← mul_assoc, hT2] at h
      linarith
    set X := |(a + b) * (c + d)| with hXd
    have hX0 : 0 ≤ X := abs_nonneg _
    have h1 : (0 : ℝ) < (1 + u p) ^ 2 := by positivity
    have h1u : (0 : ℝ) < (1 - u p) ^ 2 := by nlinarith
    have hA' : A ≤ X / (1 - u p) ^ 2 := by rw [le_div_iff₀ h1u]; linarith
    have hk : (3 + u p) / (1 - u p) ^ 2 + 7 / 4 ≤ 5 / (1 + u p) ^ 2 := by
      rw [div_add' _ _ _ h1u.ne', div_le_div_iff₀ h1u h1]
      have e1 : 1 - 2 * u p ≤ (1 - u p) ^ 2 := by nlinarith
      have e2 : (1 + u p) ^ 2 ≤ 1 + 3 * u p := by nlinarith
      have e3 : (1 - u p) ^ 2 ≤ 1 := by nlinarith
      calc (3 + u p + 7 / 4 * (1 - u p) ^ 2) * (1 + u p) ^ 2 ≤ (3 + u p + 7 / 4) * (1 + 3 * u p) :=
            mul_le_mul (by linarith) e2 (by positivity) (by linarith)
        _ ≤ 5 * (1 - 2 * u p) := by nlinarith
        _ ≤ 5 * (1 - u p) ^ 2 := by linarith
    calc (3 + u p) * u p ^ 2 * A + 7 * η ≤ (3 + u p) * u p ^ 2 * (X / (1 - u p) ^ 2) + 7 / 4 * (u p ^ 2 * X) :=
          add_le_add (mul_le_mul_of_nonneg_left hA' (by positivity)) (by linarith)
      _ = u p ^ 2 * X * ((3 + u p) / (1 - u p) ^ 2 + 7 / 4) := by ring
      _ ≤ u p ^ 2 * X * (5 / (1 + u p) ^ 2) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 5 * u p ^ 2 / (1 + u p) ^ 2 * X := by ring
  -- the run's values, the exact last FastTwoSum and the error of `c_h + c_ℓ3`
  set q := (twoProdB p E a c).1 with hqd
  set e1 := (twoProdB p E a c).2 with he1d
  set t := RNb p E (a * d) with htd
  set c2 := RNb p E (t + b * c) with hc2d
  set c3 := RN p (e1 + c2) with hc3d
  obtain ⟨h1, -, h2e⟩ := twoProdB_spec p E hxh hyh
  simp only [← hqd, ← he1d, h2E, ← hηd, ← hAd] at h1 h2e
  have h5 : |c3 - (e1 + c2)| ≤ us p * |e1 + c2| := abs_RN_sub_le_us p _
  -- the monomials of the bounds below
  have hUA3 : 0 ≤ u p ^ 3 * A := by positivity
  have huη : u p * η ≤ η / 32 := by nlinarith only [hu32, hη0]
  have hu2η : u p ^ 2 * η ≤ η / 1024 := by nlinarith only [hu32, hη0, hu0, huη]
  have hq0 : |q - a * c| ≤ us p * A + η := RNb_err p E _
  have hqlo : (1 - u p) * A - η ≤ |q| := by
    have := abs_sub_abs_le_abs_sub (a * c) q
    rw [abs_sub_comm] at hq0
    nlinarith
  have ht0 : |t| ≤ (1 + u p) * (u p * A) + η :=
    (abs_RNb_le p E _).trans (by nlinarith [abs_nonneg (a * d)])
  have hW : |t + b * c| ≤ (2 + u p) * u p * A + η := (abs_add_le _ _).trans (by nlinarith)
  have hc20 : |c2| ≤ (1 + u p) * ((2 + u p) * u p * A + η) + η :=
    (abs_RNb_le p E _).trans (by nlinarith [abs_nonneg (t + b * c)])
  have hc30 : |c3| ≤ 4 * u p * A + 5 * η := by
    have hR : |c3| ≤ (1 + u p) * |e1 + c2| := by
      have := abs_RN_sub_le_us p (e1 + c2)
      have := abs_sub_abs_le_abs_sub c3 (e1 + c2)
      nlinarith [abs_nonneg (e1 + c2)]
    have hs : |e1 + c2| ≤ us p * A + 2 * η + ((1 + u p) * ((2 + u p) * u p * A + η) + η) :=
      (abs_add_le _ _).trans (add_le_add h2e hc20)
    have k1 : (1 + u p) * (u p + (1 + u p) * ((2 + u p) * u p)) ≤ 4 * u p := by nlinarith
    have k2 : (1 + u p) * (4 + u p) ≤ 5 := by nlinarith
    calc |c3| ≤ (1 + u p) * (u p * A + 2 * η + ((1 + u p) * ((2 + u p) * u p * A + η) + η)) :=
          hR.trans (mul_le_mul_of_nonneg_left (hs.trans (by
            have := mul_le_mul_of_nonneg_right hus hA0; linarith only [this])) (by linarith))
      _ = (1 + u p) * (u p + (1 + u p) * ((2 + u p) * u p)) * A + (1 + u p) * (4 + u p) * η := by ring
      _ ≤ 4 * u p * A + 5 * η := add_le_add (mul_le_mul_of_nonneg_right k1 hA0)
          (mul_le_mul_of_nonneg_right k2 hη0.le)
  have hex : (fastTwoSum p q c3).1 + (fastTwoSum p q c3).2 = q + c3 := by
    by_cases hs : |c3| < (2 : ℝ) ^ (E + p)
    · exact fastTwoSum_add_grid p hp1 (F_RNb p E _) (F_RN p _) (RNb_mult p E _) hs
    · refine fastTwoSum_add p hp1 (F_RNb p E _) (F_RN p _) ?_
      have h6 : (2 - 5 * u p) * η ≤ 4 * u p ^ 2 * A := by
        have := mul_le_mul_of_nonneg_left (le_trans (not_lt.mp hs) hc30) hu0.le
        rw [hTp] at this
        nlinarith
      have h7 : 6 * η ≤ (1 - 5 * u p) * A := by
        have h8 : 0 ≤ (2 - 15 * u p + u p ^ 2) * A := mul_nonneg (by nlinarith) hA0
        have h9 : (2 - 5 * u p) * (6 * η - (1 - 5 * u p) * A) ≤ 0 := by nlinarith
        have h10 : 0 < 2 - 5 * u p := by linarith
        by_contra hc
        have : 0 < 6 * η - (1 - 5 * u p) * A := by linarith
        nlinarith
      linarith
  have hdw : DW p (fastTwoSum p q c3) := fastTwoSum_dw p hex
  have hval : dwVal (fastTwoSum p q c3) = q + c3 := hex
  have hrun : dwTimesDW2B p E (a, b) (c, d) = fastTwoSum p q c3 := rfl
  have hbd : |b * d| ≤ u p * |a * d| := by
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg d]
  -- where the run is the model's
  by_cases hbig : (2 : ℝ) ^ (E + 2 * p) ≤ A
  · by_cases heq : RNb p E (a * d) = RN p (a * d) ∧
        RNb p E (RN p (a * d) + b * c) = RN p (RN p (a * d) + b * c)
    · have hr := dwTimesDW2B_eq p E hp1 (x := (a, b)) (y := (c, d)) hxh hyh hbig heq.1 heq.2
      rw [hr]
      obtain ⟨g1, g2⟩ := dwTimesDW2_good p hp (x := (a, b)) (y := (c, d)) ⟨hxh, hxl, hxd⟩ ⟨hyh, hyl, hyd⟩
      exact ⟨g1, g2.trans (le_add_of_nonneg_right (by positivity)), fun _ _ => g2⟩
    · -- one of the two roundings is below the normal range
      rw [hrun, hval, h2]
      simp only [dwVal]
      refine ⟨hdw, ?_⟩
      have hTn : ∀ z : ℝ, RNb p E z ≠ RN p z → |z| < (2 : ℝ) ^ (E + p - 1) := fun z hz => by
        by_contra hc
        exact hz (RNb_eq_RN p E (not_lt.mp hc))
      by_cases hP : RNb p E (a * d) = RN p (a * d)
      · -- `|t_ℓ + x_ℓ y_h| < 2^{E+p-1}`, with `t_ℓ` the model's
        have hsm : |t + b * c| < (2 : ℝ) ^ (E + p - 1) := by
          have h := hTn (RN p (a * d) + b * c) (fun h => heq ⟨hP, h⟩)
          rwa [← hP] at h
        have h3 : |t - a * d| ≤ us p * |a * d| + η := RNb_err p E _
        have h4 : |c2 - (t + b * c)| ≤ η := RNb_err_small p E hsm
        have hc2' : |c2| ≤ (1 + u p) * |t + b * c| + η := abs_RNb_le p E _
        have hd' := dwB_diff hus0 h1 h2e h3 h4 hc2' h5
        rw [← hAd] at hd'
        have e1' : us p * |a * d| ≤ u p ^ 2 * A := by
          have := mul_le_mul hus had (abs_nonneg _) hu0.le
          linarith only [this]
        have e2' : us p * (us p * A + 2 * η + ((1 + u p) * |t + b * c| + η)) ≤
            u p * (u p * A + 2 * η + ((1 + u p) * (2 : ℝ) ^ (E + p - 1) + η)) := by
          refine mul_le_mul hus ?_ (by positivity) hu0.le
          have := mul_le_mul_of_nonneg_left hsm.le (by linarith : (0 : ℝ) ≤ 1 + u p)
          have h6 := mul_le_mul_of_nonneg_right hus hA0
          linarith only [this, h6]
        have e3' : u p * (u p * A + 2 * η + ((1 + u p) * (2 : ℝ) ^ (E + p - 1) + η)) =
            u p ^ 2 * A + 3 * u p * η + (1 + u p) * η := by
          linear_combination (1 + u p) * hT
        have hbd' : |b * d| ≤ u p ^ 2 * A := hbd.trans (by
          have := mul_le_mul_of_nonneg_left had hu0.le; linarith only [this])
        have hpart : |q + c3 - (a + b) * (c + d)| ≤ (3 + u p) * u p ^ 2 * A + 7 * η := by
          linarith only [hd', e1', e2', e3', hbd', hUA3, huη, hη0.le]
        exact ⟨by linarith only [hpart, heP, hη0.le], fun h10 hxy' => hpart.trans (hrelK h10 hxy')⟩
      · -- `|x_h y_ℓ| < 2^{E+p-1}`
        have hsm := hTn _ hP
        have h3 : |t - a * d| ≤ η := RNb_err_small p E hsm
        have h4 : |c2 - (t + b * c)| ≤ us p * |t + b * c| + η := RNb_err p E _
        have hc2' : |c2| ≤ (1 + u p) * |t + b * c| + η := abs_RNb_le p E _
        have hd' := dwB_diff hus0 h1 h2e h3 h4 hc2' h5
        rw [← hAd] at hd'
        have hW' : |t + b * c| ≤ (2 : ℝ) ^ (E + p - 1) + η + u p * A := by
          have : |t| ≤ |a * d| + η := by
            have := abs_sub_abs_le_abs_sub t (a * d); linarith
          exact (abs_add_le _ _).trans (by linarith)
        have hbd' : |b * d| ≤ η := hbd.trans (by rw [← hT]; exact mul_le_mul_of_nonneg_left hsm.le hu0.le)
        have hW2 : u p * |t + b * c| ≤ η + u p * η + u p ^ 2 * A := by
          have := mul_le_mul_of_nonneg_left hW' hu0.le
          rw [mul_add, mul_add, hT] at this
          linarith only [this]
        have e1' : us p * |t + b * c| ≤ u p * |t + b * c| := mul_le_mul_of_nonneg_right hus (abs_nonneg _)
        have e2' : us p * (us p * A + 2 * η + ((1 + u p) * |t + b * c| + η)) ≤
            u p * (u p * A + 2 * η + ((1 + u p) * |t + b * c| + η)) :=
          mul_le_mul hus (by have := mul_le_mul_of_nonneg_right hus hA0; linarith only [this]) (by positivity)
            hu0.le
        have hW3 : u p * (u p * |t + b * c|) ≤ u p * (η + u p * η + u p ^ 2 * A) :=
          mul_le_mul_of_nonneg_left hW2 hu0.le
        have hpart : |q + c3 - (a + b) * (c + d)| ≤ (3 + u p) * u p ^ 2 * A + 7 * η := by
          linarith only [hd', e1', e2', hW2, hW3, hbd', hUA3, huη, hu2η, hη0.le]
        exact ⟨by linarith only [hpart, heP, hη0.le], fun h10 hxy' => hpart.trans (hrelK h10 hxy')⟩
  · -- `|x_h y_h| < 2^{E+2p}`: every term is a few `2^E`
    rw [hrun, hval, h2]
    simp only [dwVal]
    refine ⟨hdw, ?_⟩
    have hsmall : u p ^ 2 * A ≤ 2 * η := by
      rw [← hT2]; exact mul_le_mul_of_nonneg_left (not_le.mp hbig).le (by positivity)
    have h3 : |t - a * d| ≤ us p * |a * d| + η := RNb_err p E _
    have h4 : |c2 - (t + b * c)| ≤ us p * |t + b * c| + η := RNb_err p E _
    have hc2' : |c2| ≤ (1 + u p) * |t + b * c| + η := abs_RNb_le p E _
    have hd' := dwB_diff hus0 h1 h2e h3 h4 hc2' h5
    rw [← hAd] at hd'
    have e1' : us p * |a * d| ≤ u p ^ 2 * A := by
      have := mul_le_mul hus had (abs_nonneg _) hu0.le
      linarith only [this]
    have hW2 : u p * |t + b * c| ≤ (2 + u p) * u p ^ 2 * A + u p * η := by
      have := mul_le_mul_of_nonneg_left hW hu0.le
      linarith only [this]
    have e2' : us p * |t + b * c| ≤ u p * |t + b * c| := mul_le_mul_of_nonneg_right hus (abs_nonneg _)
    have e3' : us p * (us p * A + 2 * η + ((1 + u p) * |t + b * c| + η)) ≤
        u p * (u p * A + 2 * η + ((1 + u p) * |t + b * c| + η)) :=
      mul_le_mul hus (by have := mul_le_mul_of_nonneg_right hus hA0; linarith only [this]) (by positivity) hu0.le
    have hbd' : |b * d| ≤ u p ^ 2 * A := hbd.trans (by
      have := mul_le_mul_of_nonneg_left had hu0.le; linarith only [this])
    have hW3 : u p * (u p * |t + b * c|) ≤ u p * ((2 + u p) * u p ^ 2 * A + u p * η) :=
      mul_le_mul_of_nonneg_left hW2 hu0.le
    have hA3 : u p ^ 3 * A ≤ η / 16 := by nlinarith only [hsmall, hu32, hu0, hA0, hη0]
    have hA4 : u p ^ 4 * A ≤ η / 512 := by nlinarith only [hA3, hu32, hu0, hA0, hη0]
    refine ⟨by linarith only [hd', e1', e2', e3', hW2, hW3, hbd', hsmall, hA3, hA4, huη, hu2η, hePn, hη0.le],
      fun _ hxy' => absurd hxy' (not_le.mpr ?_)⟩
    -- `|xy| ≤ (1 + u)²|x_h y_h| < 2^{E+2p+1}`
    have ha' : |a + b| ≤ (1 + u p) * |a| := (abs_add_le _ _).trans (by linarith)
    have hc' : |c + d| ≤ (1 + u p) * |c| := (abs_add_le _ _).trans (by linarith)
    have hXA : |(a + b) * (c + d)| ≤ (1 + u p) ^ 2 * A := by
      rw [abs_mul, hAd, abs_mul]
      calc |a + b| * |c + d| ≤ ((1 + u p) * |a|) * ((1 + u p) * |c|) :=
            mul_le_mul ha' hc' (abs_nonneg _) (by positivity)
        _ = (1 + u p) ^ 2 * (|a| * |c|) := by ring
    rw [show E + 2 * p + 1 = (E + 2 * p) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]
    have h12 : (1 + u p) ^ 2 < 2 := by nlinarith only [hu32, hu0]
    have := not_le.mp hbig
    calc |(a + b) * (c + d)| ≤ (1 + u p) ^ 2 * A := hXA
      _ ≤ 2 * A := by nlinarith only [h12, hA0]
      _ < (2 : ℝ) ^ (E + 2 * p) * 2 := by linarith only [this]

end ExpansionBounds
