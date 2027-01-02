import ExpansionBounds.DWB

/-!
# The quotient `1/(4y)` of `DD::sinh` and `DD::cosh` with subnormals

`DD::sinh` and `DD::cosh` form `e^{-a}/2` as `q = 1/(4y)` from `y ≈ e^a/2` by DWDivDW2, Algorithm 17 of Joldes, Muller
and Popescu. In binary64 its products, fused multiply-add and quotients round with subnormals (`RNb`), its sums as in
the model. For a double word `y` with `1 ≤ y_h ≤ 2^60` only two of them can leave the normal range:

* `c = RNb(y_ℓ t_h)`, for a small `y_ℓ`. The run is then the model's on the divisor `(y_h, ℓ)`, `ℓ = c/t_h`, which is
  within `2^{-1000}` of `y_ℓ` and still has `y_h = RN(y_h + ℓ)`.
* the last quotient, which moves by at most `2^{-1074}`.

So Theorem 7.1 (`dwDivDW2_err`) gives the relative error `15u² + 56u³` up to `2^{-900}` (`dwQuarterB_good`).
-/

namespace ExpansionBounds

variable (p : ℤ) [Prec_gt_0 p] (E : ℤ)

/-- DWTimesFP1 with its products and fused multiply-add rounded with subnormals -/
noncomputable def dwTimesFP1B (xh xl y : ℝ) : ℝ × ℝ :=
  let c := twoProdB p E xh y
  let cl2 := RNb p E (xl * y)
  let t := fastTwoSum p c.1 cl2
  let tl2 := RN p (t.2 + c.2)
  fastTwoSum p t.1 tl2

/-- DWDivDW2 with its products, fused multiply-add and quotients rounded with subnormals -/
noncomputable def dwDivDW2B (xh xl yh yl : ℝ) : ℝ × ℝ :=
  let th := RNb p E (xh / yh)
  let r := dwTimesFP1B p E yh yl th
  let πh := RN p (xh - r.1)
  let δl := RN p (xl - r.2)
  let δ := RN p (πh + δl)
  let tl := RNb p E (δ / yh)
  fastTwoSum p th tl

/-- a float `y ≥ 1` is the rounded sum of itself and any `ℓ` with `|ℓ| ≤ u/4` -/
theorem RN_add_tiny {y l : ℝ} (hy : F p y) (h1 : 1 ≤ y) (hu : u p ≤ 1 / 4) (hl : |l| ≤ u p / 4) :
    RN p (y + l) = y := by
  have hup := u_pos p
  obtain ⟨g, hg⟩ : ∃ g, g = RN p (y + l) := ⟨_, rfl⟩
  rw [← hg]
  have hgF : F p g := hg ▸ F_RN p _
  have hn := (RN_nearest p (y + l)).2 y hy
  rw [← hg, show y - (y + l) = -l by ring, abs_neg] at hn
  have hgy : |g - y| ≤ u p / 2 := by
    calc |g - y| = |(g - (y + l)) + l| := by ring_nf
      _ ≤ |g - (y + l)| + |l| := abs_add_le _ _
      _ ≤ u p / 2 := by linarith
  have hhalf : (2 : ℝ) ^ (-p + p - 1) = 1 / 2 := by
    rw [show -p + p - 1 = (-1 : ℤ) by ring]
    norm_num
  have hg2 : 1 / 2 ≤ g := by linarith [(abs_le.mp hgy).1]
  obtain ⟨ky, hky⟩ : Mult (-p) y := mult_of_F p hy (by rw [hhalf, abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨kg, hkg⟩ : Mult (-p) g := mult_of_F p hgF (by rw [hhalf, abs_of_nonneg (by linarith)]; exact hg2)
  have hk : |((kg - ky : ℤ) : ℝ)| ≤ 1 / 2 := by
    have h2 : g - y = ((kg - ky : ℤ) : ℝ) * u p := by
      rw [hkg, hky]
      unfold u
      push_cast
      ring
    rw [h2, abs_mul, abs_of_pos hup] at hgy
    exact le_of_mul_le_mul_right (by linarith) hup
  have hk0 : kg - ky = 0 := by
    rw [← Int.cast_abs] at hk
    have h3 : ((|kg - ky| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast at hk ⊢; linarith
    have h4 : |kg - ky| < 1 := by exact_mod_cast h3
    have h0 := abs_nonneg (kg - ky)
    exact abs_eq_zero.mp (by omega)
  rw [hkg, hky, show kg = ky by omega]

/-- binary64's rounding with subnormals is within `2^{-1074}` of the model's -/
theorem RNb_sub_RN (z : ℝ) : |RNb p (-1074) z - RN p z| ≤ (2 : ℝ) ^ (-1074 : ℤ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
  by_cases hz : (2 : ℝ) ^ ((-1074 : ℤ) + p - 1) ≤ |z|
  · rw [RNb_eq_RN p _ hz, sub_self, abs_zero]
    exact hpos.le
  · have hz' := not_le.mp hz
    have h1 := RNb_err_small p (-1074) hz'
    have h2 := (abs_RN_sub_le_us p z).trans (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg z))
    have h3 : u p * |z| ≤ u p * (2 : ℝ) ^ ((-1074 : ℤ) + p - 1) := mul_le_mul_of_nonneg_left hz'.le (u_pos p).le
    have h4 : u p * (2 : ℝ) ^ ((-1074 : ℤ) + p - 1) = (2 : ℝ) ^ ((-1074 : ℤ) - 1) := by
      unfold u
      rw [← zpow_add₀ two_ne_zero]
      congr 1
      ring
    have h5 : (2 : ℝ) ^ (-1074 : ℤ) = 2 * (2 : ℝ) ^ ((-1074 : ℤ) - 1) := by
      rw [show (-1074 : ℤ) = 1 + (-1074 - 1) by norm_num, zpow_add₀ two_ne_zero, zpow_one]
      norm_num
    calc |RNb p (-1074) z - RN p z| = |(RNb p (-1074) z - z) - (RN p z - z)| := by ring_nf
      _ ≤ |RNb p (-1074) z - z| + |RN p z - z| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ (-1074 : ℤ) := by rw [h5]; linarith

/-- the divisor on which the model's DWTimesFP1 gives binary64's: `ℓ` with `RN(ℓ t) = RNb(y_ℓ t)`, `y_h = RN(y_h + ℓ)`
and `|ℓ - y_ℓ| ≤ 2^{-1000}`, for `2^{-63} ≤ t` -/
theorem exists_low (hp : p = 53) {yh yl t : ℝ} (hyF : F p yh) (h1 : 1 ≤ yh) (hyd : RN p (yh + yl) = yh)
    (ht : (2 : ℝ) ^ (-63 : ℤ) ≤ t) :
    ∃ l, RN p (l * t) = RNb p (-1074) (yl * t) ∧ RN p (yh + l) = yh ∧ |l - yl| ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
  have hu : u p = 1 / 9007199254740992 := by unfold u; rw [hp]; norm_num
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  by_cases hz : (2 : ℝ) ^ ((-1074 : ℤ) + p - 1) ≤ |yl * t|
  · exact ⟨yl, (RNb_eq_RN p _ hz).symm, hyd, by rw [sub_self, abs_zero]; positivity⟩
  have hz' := not_le.mp hz
  obtain ⟨c, hc⟩ : ∃ c, c = RNb p (-1074) (yl * t) := ⟨_, rfl⟩
  have hcF : F p c := hc ▸ F_RNb p _ _
  have hce : |c - yl * t| ≤ (2 : ℝ) ^ ((-1074 : ℤ) - 1) := hc ▸ RNb_err_small p (-1074) hz'
  have hlt : c / t * t = c := by field_simp
  -- a division by `t` costs a factor of at most `2^{63}`
  have hdiv : ∀ {x : ℝ} {k : ℤ}, |x * t| ≤ (2 : ℝ) ^ (k - 63) → |x| ≤ (2 : ℝ) ^ k := fun {x k} hx => by
    rw [abs_mul, abs_of_pos ht0, sub_eq_add_neg, zpow_add₀ two_ne_zero] at hx
    have h2 : |x| * (2 : ℝ) ^ (-63 : ℤ) ≤ |x| * t := mul_le_mul_of_nonneg_left ht (abs_nonneg x)
    exact le_of_mul_le_mul_right (h2.trans hx) (by positivity)
  have hd : |c / t - yl| ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
    refine hdiv ?_
    rw [sub_mul, hlt]
    exact hce.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hyl : |yl| ≤ (2 : ℝ) ^ (-900 : ℤ) := by
    refine hdiv (hz'.le.trans (zpow_le_zpow_right₀ (by norm_num) ?_))
    rw [hp]
    norm_num
  refine ⟨c / t, by rw [hlt, RN_of_F p hcF, hc], RN_add_tiny p hyF h1 (by rw [hu]; norm_num) ?_, hd⟩
  have h3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h4 : (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h5 : (2 : ℝ) ^ (-100 : ℤ) + (2 : ℝ) ^ (-100 : ℤ) ≤ u p / 4 := by rw [hu]; norm_num
  calc |c / t| = |(c / t - yl) + yl| := by ring_nf
    _ ≤ |c / t - yl| + |yl| := abs_add_le _ _
    _ ≤ u p / 4 := (add_le_add (hd.trans h3) (hyl.trans h4)).trans h5

set_option maxHeartbeats 2000000 in
/-- DWDivDW2 in binary64 on `1/4` and a double word `y` with `1 ≤ y_h ≤ 2^60`: a double word within
`(15u² + 56u³)/(4y) + 2^{-900}` of `1/(4y)` -/
theorem dwQuarterB_good (hp : p = 53) {y : ℝ × ℝ} (hy : DW p y) (h1 : 1 ≤ y.1) (h2 : y.1 ≤ 2 ^ 60) :
    DW p (dwDivDW2B p (-1074) (1 / 4) 0 y.1 y.2) ∧
      |dwVal (dwDivDW2B p (-1074) (1 / 4) 0 y.1 y.2) - 1 / (4 * dwVal y)| ≤
        (15 * u p ^ 2 + 56 * u p ^ 3) * (1 / (4 * dwVal y)) + (2 : ℝ) ^ (-900 : ℤ) := by
  have hu : u p = 1 / 9007199254740992 := by unfold u; rw [hp]; norm_num
  have hp1 : 1 < p := by omega
  have hup := u_pos p
  obtain ⟨yh, yl⟩ := y
  obtain ⟨hyF, -, hyd⟩ := hy
  simp only at hyF hyd h1 h2 ⊢
  have hyl := dw_lo_le_u p hyd
  have hyh0 : 0 < yh := by linarith
  rw [abs_of_pos hyh0] at hyl
  -- `t_h = RN(1/(4y_h))`, above `2^{-63}`
  have hq0 : 0 < 1 / 4 / yh := by positivity
  have hq1 : (2 : ℝ) ^ (-62 : ℤ) ≤ 1 / 4 / yh := by
    rw [le_div_iff₀ hyh0]
    calc (2 : ℝ) ^ (-62 : ℤ) * yh ≤ (2 : ℝ) ^ (-62 : ℤ) * 2 ^ 60 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 4 := by norm_num
  have hq2 : 1 / 4 / yh * yh = 1 / 4 := by field_simp
  obtain ⟨th, hth⟩ : ∃ th, th = RN p (1 / 4 / yh) := ⟨_, rfl⟩
  have hthB : RNb p (-1074) (1 / 4 / yh) = th := by
    rw [hth]
    refine RNb_eq_RN p _ ?_
    rw [abs_of_pos hq0]
    exact (zpow_le_zpow_right₀ (by norm_num) (by rw [hp]; norm_num)).trans hq1
  have hthF : F p th := hth ▸ F_RN p _
  have hthe : |th - 1 / 4 / yh| ≤ u p * (1 / 4 / yh) := by
    have h := (abs_RN_sub_le_us p (1 / 4 / yh)).trans (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _))
    rwa [abs_of_pos hq0, ← hth] at h
  obtain ⟨t1, t2⟩ := abs_le.mp hthe
  have hthlo : 1 / 5 / yh ≤ th := by
    have e : 1 / 5 / yh = 4 / 5 * (1 / 4 / yh) := by ring
    rw [e]
    rw [hu] at t1
    linarith
  have hth0 : 0 < th := lt_of_lt_of_le (by positivity) hthlo
  have hth63 : (2 : ℝ) ^ (-63 : ℤ) ≤ th := by
    have e : (2 : ℝ) ^ (-63 : ℤ) = 1 / 2 * (2 : ℝ) ^ (-62 : ℤ) := by norm_num
    rw [e]
    rw [hu] at t1
    linarith
  have hyt : |yh * th - 1 / 4| ≤ u p / 4 := by
    have e : yh * th - 1 / 4 = yh * (th - 1 / 4 / yh) := by rw [mul_sub, mul_comm yh (1 / 4 / yh), hq2]
    rw [e, abs_mul, abs_of_pos hyh0]
    calc yh * |th - 1 / 4 / yh| ≤ yh * (u p * (1 / 4 / yh)) := mul_le_mul_of_nonneg_left hthe hyh0.le
      _ = u p * (1 / 4 / yh * yh) := by ring
      _ = u p / 4 := by rw [hq2]; ring
  obtain ⟨y1, y2⟩ := abs_le.mp hyt
  -- the run of DWTimesFP1 is the model's on the divisor `(y_h, ℓ)`
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_low p hp hyF h1 hyd hth63
  have hTP : twoProdB p (-1074) yh th = twoProd p yh th := by
    refine twoProdB_big p _ hp1 hyF hthF ?_
    rw [abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ ((-1074 : ℤ) + 2 * p) ≤ (2 : ℝ) ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ yh * th := by rw [hu] at y1; norm_num; linarith
  have hrun : dwTimesFP1B p (-1074) yh yl th = dwTimesFP1 p yh l th := by
    simp only [dwTimesFP1B, dwTimesFP1, hTP, ← hl1]
  obtain ⟨r, hr⟩ : ∃ r, r = dwTimesFP1 p yh l th := ⟨_, rfl⟩
  have hre := dwTimesFP1_err p (by omega) hyF hthF hl2
  have hrd := dwTimesFP1_dw p (by omega) hyF hthF hl2
  rw [← hr] at hre hrd
  have hr2 := dw_lo_le_u p hrd
  have hl3' : |l - yl| ≤ u p := by
    refine hl3.trans ?_
    unfold u
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hl4 : |l| ≤ 2 * u p * yh := by
    calc |l| = |(l - yl) + yl| := by ring_nf
      _ ≤ |l - yl| + |yl| := abs_add_le _ _
      _ ≤ 2 * u p * yh := by nlinarith
  -- `r_h` is within `4u` of `1/4`, and `|r_ℓ| ≤ u`
  have hlt : |l * th| ≤ u p := by
    rw [abs_mul, abs_of_pos hth0]
    calc |l| * th ≤ 2 * u p * yh * th := mul_le_mul_of_nonneg_right hl4 hth0.le
      _ = 2 * u p * (yh * th) := by ring
      _ ≤ 2 * u p * (1 / 2) := mul_le_mul_of_nonneg_left (by rw [hu] at y2; linarith) (by positivity)
      _ = u p := by ring
  have hY1 : |(yh + l) * th - 1 / 4| ≤ 5 / 4 * u p := by
    rw [show (yh + l) * th - 1 / 4 = (yh * th - 1 / 4) + l * th by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hYt : |(yh + l) * th| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub ((yh + l) * th) (1 / 4)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
    rw [hu] at hY1
    linarith
  have hc1 : (0 : ℝ) ≤ 3 / 2 * u p ^ 2 + 4 * u p ^ 3 := by positivity
  have hc2 : 3 / 2 * u p ^ 2 + 4 * u p ^ 3 ≤ u p / 4 := by rw [hu]; norm_num
  have hrs : |r.1 + r.2 - 1 / 4| ≤ 3 / 2 * u p := by
    have h3 : |r.1 + r.2 - (yh + l) * th| ≤ u p / 4 :=
      hre.trans ((mul_le_mul hc2 hYt (abs_nonneg _) (by positivity)).trans (by linarith))
    calc |r.1 + r.2 - 1 / 4| = |(r.1 + r.2 - (yh + l) * th) + ((yh + l) * th - 1 / 4)| := by ring_nf
      _ ≤ |r.1 + r.2 - (yh + l) * th| + |(yh + l) * th - 1 / 4| := abs_add_le _ _
      _ ≤ 3 / 2 * u p := by linarith
  have hr1 : |r.1 - 1 / 4| ≤ 3 / 2 * u p + |r.2| := by
    calc |r.1 - 1 / 4| = |(r.1 + r.2 - 1 / 4) - r.2| := by ring_nf
      _ ≤ |r.1 + r.2 - 1 / 4| + |r.2| := abs_sub _ _
      _ ≤ _ := by linarith
  have hr1b : |r.1| ≤ 1 / 2 := by
    have := abs_sub_abs_le_abs_sub r.1 (1 / 4)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
    have h4 : |r.2| ≤ 1 / 9007199254740992 * |r.1| := by rwa [hu] at hr2
    have h5 := abs_nonneg r.1
    rw [hu] at hr1
    linarith
  have hr2b : |r.2| ≤ u p / 2 := hr2.trans (by nlinarith)
  have hRb : ∀ z : ℝ, |RN p z| ≤ 2 * |z| := fun z =>
    (abs_RN_le p z).trans (mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) (abs_nonneg z))
  -- the remainder and the last quotient, in the model (`tl`) and in binary64 (`tb`)
  obtain ⟨πh, hπ⟩ : ∃ πh, πh = RN p (1 / 4 - r.1) := ⟨_, rfl⟩
  obtain ⟨δl, hδl⟩ : ∃ δl, δl = RN p (0 - r.2) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = RN p (πh + δl) := ⟨_, rfl⟩
  obtain ⟨tl, htl⟩ : ∃ tl, tl = RN p (δ / yh) := ⟨_, rfl⟩
  obtain ⟨tb, htb⟩ : ∃ tb, tb = RNb p (-1074) (δ / yh) := ⟨_, rfl⟩
  have hπb : |πh| ≤ 4 * u p := by
    rw [hπ]
    refine (hRb _).trans ?_
    rw [abs_sub_comm]
    linarith
  have hδlb : |δl| ≤ u p := by
    rw [hδl]
    refine (hRb _).trans ?_
    rw [zero_sub, abs_neg]
    linarith
  have hδb : |δ| ≤ 10 * u p := by
    rw [hδ]
    exact (hRb _).trans (by linarith [abs_add_le πh δl])
  have hδy : |δ / yh| ≤ 10 * u p * (1 / yh) := by
    rw [abs_div, abs_of_pos hyh0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hδb (by positivity)
  have hy60 : (1 : ℝ) / 2 ^ 60 ≤ 1 / yh := one_div_le_one_div_of_le hyh0 h2
  have h1074 : (2 : ℝ) ^ (-1074 : ℤ) ≤ u p * (1 / yh) := by
    calc (2 : ℝ) ^ (-1074 : ℤ) ≤ (2 : ℝ) ^ (-113 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = u p * (1 / 2 ^ 60) := by rw [hu]; norm_num
      _ ≤ u p * (1 / yh) := mul_le_mul_of_nonneg_left hy60 hup.le
  have hth5 : 1 / 5 * (1 / yh) ≤ |th| := by
    rw [abs_of_pos hth0]
    exact (le_of_eq (by ring)).trans hthlo
  have hiy : 0 < 1 / yh := by positivity
  have hsm : 21 * u p * (1 / yh) ≤ 1 / 5 * (1 / yh) :=
    mul_le_mul_of_nonneg_right (by rw [hu]; norm_num) hiy.le
  have htl1 : |tl| ≤ 20 * u p * (1 / yh) := by
    rw [htl]
    exact (hRb _).trans (by linarith)
  have hdt : |tb - tl| ≤ (2 : ℝ) ^ (-1074 : ℤ) := by rw [htb, htl]; exact RNb_sub_RN p _
  have hdt' := hdt.trans h1074
  have htb1 : |tb| ≤ 21 * u p * (1 / yh) := by
    calc |tb| = |(tb - tl) + tl| := by ring_nf
      _ ≤ |tb - tl| + |tl| := abs_add_le _ _
      _ ≤ 21 * u p * (1 / yh) := by linarith
  have hsum := fastTwoSum_add p hp1 hthF (htl ▸ F_RN p _) (by linarith : |tl| ≤ |th|)
  have hsumB := fastTwoSum_add p hp1 hthF (htb ▸ F_RNb p _ _) (by linarith : |tb| ≤ |th|)
  have hM : dwDivDW2 p (1 / 4) 0 yh l = fastTwoSum p th tl := by
    simp only [dwDivDW2]
    rw [← hth, ← hr, ← hπ, ← hδl, ← hδ, ← htl]
  have hB : dwDivDW2B p (-1074) (1 / 4) 0 yh yl = fastTwoSum p th tb := by
    simp only [dwDivDW2B]
    rw [hthB, hrun, ← hr, ← hπ, ← hδl, ← hδ, ← htb]
  have h14 : RN p (1 / 4 + 0) = 1 / 4 := by
    rw [add_zero]
    refine RN_of_F p (F_of_mult_le p (E := -2) ⟨1, by norm_num⟩ ?_)
    rw [abs_of_pos (by norm_num)]
    calc (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (0 : ℤ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-2 + p) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hmod := (dwDivDW2_err p (by omega) h14 hl2 hyh0.ne').1
  rw [hM, hsum, add_zero] at hmod
  -- from `1/(4(y_h + ℓ))` to `1/(4y)`
  have hlu : |l| ≤ 1 / 2 * yh := hl4.trans (by rw [hu]; nlinarith)
  have hylu : |yl| ≤ 1 / 2 * yh := hyl.trans (by rw [hu]; nlinarith)
  have hY0 : 1 / 2 ≤ yh + yl := by linarith [(abs_le.mp hylu).1]
  have hY'0 : 1 / 2 ≤ yh + l := by linarith [(abs_le.mp hlu).1]
  have hYp : 0 < yh + yl := by linarith
  have hY'p : 0 < yh + l := by linarith
  obtain ⟨W, hW⟩ : ∃ W, W = 1 / (4 * (yh + yl)) := ⟨_, rfl⟩
  have hW' : |1 / 4 / (yh + l) - W| ≤ (2 : ℝ) ^ (-1000 : ℤ) := by
    have e : 1 / 4 / (yh + l) - W = (yl - l) / (4 * (yh + l) * (yh + yl)) := by
      rw [hW]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 4 * (yh + l) * (yh + yl)), div_le_iff₀ (by positivity),
      abs_sub_comm]
    have h6 : 1 ≤ 4 * (yh + l) * (yh + yl) := by nlinarith
    calc |l - yl| ≤ (2 : ℝ) ^ (-1000 : ℤ) := hl3
      _ ≤ (2 : ℝ) ^ (-1000 : ℤ) * (4 * (yh + l) * (yh + yl)) := le_mul_of_one_le_right (by positivity) h6
  have hc0 : 0 ≤ 15 * u p ^ 2 + 56 * u p ^ 3 := by positivity
  have hc3 : 15 * u p ^ 2 + 56 * u p ^ 3 ≤ 1 := by rw [hu]; norm_num
  have hW0 : 0 < W := by rw [hW]; positivity
  have hW1 : |1 / 4 / (yh + l)| ≤ W + (2 : ℝ) ^ (-1000 : ℤ) := by
    calc |1 / 4 / (yh + l)| = |W + (1 / 4 / (yh + l) - W)| := by ring_nf
      _ ≤ |W| + |1 / 4 / (yh + l) - W| := abs_add_le _ _
      _ ≤ W + (2 : ℝ) ^ (-1000 : ℤ) := add_le_add (abs_of_pos hW0).le hW'
  have h900 : 3 * (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (-900 : ℤ) := by
    calc 3 * (2 : ℝ) ^ (-1000 : ℤ) ≤ (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-1000 : ℤ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (-998 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; norm_num
      _ ≤ (2 : ℝ) ^ (-900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hdτ : |tb - tl| ≤ (2 : ℝ) ^ (-1000 : ℤ) :=
    hdt.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [hB]
  refine ⟨fastTwoSum_dw p hsumB, ?_⟩
  have hv : dwVal (fastTwoSum p th tb) = th + tb := hsumB
  have hv' : dwVal (yh, yl) = yh + yl := rfl
  rw [hv, hv', ← hW]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (2 : ℝ) ^ (-1000 : ℤ) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (2 : ℝ) ^ (-900 : ℤ) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  rw [← hτ] at hW' hW1 h900 hdτ
  rw [← hσ] at h900 ⊢
  obtain ⟨c, hcd⟩ : ∃ c, c = 15 * u p ^ 2 + 56 * u p ^ 3 := ⟨_, rfl⟩
  rw [← hcd] at hmod hc0 hc3 ⊢
  have h7 : c * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hc3 hτ0
  calc |th + tb - W| = |(th + tl - 1 / 4 / (yh + l)) + (tb - tl) + (1 / 4 / (yh + l) - W)| := by ring_nf
    _ ≤ |th + tl - 1 / 4 / (yh + l)| + |tb - tl| + |1 / 4 / (yh + l) - W| := abs_add_three _ _ _
    _ ≤ c * (W + τ) + τ + τ :=
        add_le_add (add_le_add (hmod.trans (mul_le_mul_of_nonneg_left hW1 hc0)) hdτ) hW'
    _ ≤ c * W + σ := by linarith

end ExpansionBounds
