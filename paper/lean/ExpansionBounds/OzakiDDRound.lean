import ExpansionBounds.ExactDotBound
import ExpansionBounds.OzakiDD

/-!
# `ozaki` at double-double: the rounding and the bound of an entry

`renorm5` takes the five pairs of `ozPairs_dd` to four floats within `2^{-212}|x| + 2^{a-196}` of their sum `x`
(`ozRound_dd`), and `nearest_dd` rounds those (`ozRoundDD`). Scaled back, an entry that the guard keeps is within
`2^{-106}|∑ l_h u_h| + (9/8)(1 + 2^{-10}) 2^{-175} ∑|l_h u_h|` of `∑ l_h u_h`, for an inner dimension up to `2^{16}`
(`ozakiR_dd`, and `ozaki_dd` from the residues).
-/

namespace ExpansionBounds

open Finset

set_option exponentiation.threshold 1000

variable (p : ℤ) [Prec_gt_0 p]

/-- the format's rounding of the five pairs `c`, largest first: `renorm5`, then `nearest_dd` -/
noncomputable def ozRoundDD (even : ℝ → Prop) (c : ℕ → ℝ) : ℝ × ℝ :=
  let q := qdRenorm5 p c
  nearestDD p even (q.getD 0 0, q.getD 1 0, q.getD 2 0, q.getD 3 0)

/-- `renorm5` returns four floats -/
theorem qdRenorm5_four (c : ℕ → ℝ) : ∃ q0 q1 q2 q3 : ℝ, qdRenorm5 p c = [q0, q1, q2, q3] ∧
    F p q0 ∧ F p q1 ∧ F p q2 ∧ F p q3 := by
  have h0 := F_zero p
  have h1 := F_RN p
  unfold qdRenorm5 qd5Pass
  split_ifs <;> refine ⟨_, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> first | exact h0 | exact h1 _

/-- double-double's `renorm5` of five parts `c_m = k_m 2^{a - 46m}`, `|k_m| ≤ 2^{45} + 2^{22}`: within
`2^{-212}|x| + 2^{a - 196}` of `x = ∑ c_m` -/
theorem ozRound_dd (hp : p = 53) {c : ℕ → ℝ} {k : ℕ → ℤ} {a : ℤ}
    (hc : ∀ m : ℕ, m ≤ 4 → c m = (k m : ℝ) * 2 ^ (a - 46 * (m : ℤ)) ∧ |k m| ≤ 2 ^ 45 + 2 ^ 22) :
    |∑ m ∈ range 5, c m - (qdRenorm5 p c).sum| ≤ 1 / 2 ^ 212 * |∑ m ∈ range 5, c m| + 2 ^ a / 2 ^ 196 := by
  have hp1 : 1 < p := by rw [hp]; norm_num
  have hF : ∀ m ≤ 4, F p (c m) := fun m hm => by
    obtain ⟨h1, h2⟩ := hc m hm
    rw [h1, mul_comm]
    refine F_zpow_mul p _ (F_int_le p ?_)
    have h3 : |((k m : ℤ) : ℝ)| ≤ 2 ^ 45 + 2 ^ 22 := by exact_mod_cast h2
    rw [hp]
    exact h3.trans (by norm_num)
  have hM : ∀ m : ℕ, m ≤ 4 → Mult (a - 46 * (m : ℤ)) (c m) := fun m hm => ⟨k m, (hc m hm).1⟩
  have hB : ∀ m : ℕ, m ≤ 4 → |c m| ≤ (2 ^ 45 + 2 ^ 22) * 2 ^ (a - 46 * (m : ℤ)) := fun m hm => by
    obtain ⟨h1, h2⟩ := hc m hm
    have h3 : |((k m : ℤ) : ℝ)| ≤ 2 ^ 45 + 2 ^ 22 := by exact_mod_cast h2
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (a - 46 * (m : ℤ)))]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsum := qdRenorm5_ren p hp (g := 46) (a := a) (A := 2 ^ 45 + 2 ^ 22) (by norm_num) (by norm_num) hF hM hB
  have hErr : ∑ m ∈ range 5, c m - (qdRenorm5 p c).sum = renErr p 4 c := by rw [hsum]; rfl
  rw [hErr]
  -- Theorem 9 (b) with `k = 0`, and (d)
  have hE := renErr_le p hp1 4 (by norm_num) c hF 0 (by norm_num)
  have hIoc : ∑ j ∈ Ioc 0 4, us p ^ (4 + 1 - j) * |vecSum p 4 c j| = us p ^ 4 * |vecSum p 4 c 1| +
      us p ^ 3 * |vecSum p 4 c 2| + us p ^ 2 * |vecSum p 4 c 3| + us p * |vecSum p 4 c 4| := by
    rw [show Finset.Ioc 0 4 = {1, 2, 3, 4} by decide]
    simp [Finset.sum_insert]
    ring
  rw [hIoc, Nat.sub_zero] at hE
  obtain ⟨-, hvj⟩ := vecSum_bounds p hp1 4 c hF
  have hS := vecSum_sum p hp1 4 c hF
  set T : ℝ := 2 ^ a with hT
  have hT0 : 0 < T := by positivity
  have hz : ∀ m : ℕ, (2 : ℝ) ^ (a - 46 * (m : ℤ)) = T / 2 ^ (46 * m) := fun m => by
    rw [zpow_sub₀ (by norm_num), ← zpow_natCast]
    push_cast
    rfl
  -- `σ_j ≤ 2^{46 - 46 j} T`
  have hσ : ∀ j ≤ 3, sigma 4 c j ≤ 2 ^ 46 * (T / 2 ^ (46 * j)) := by
    intro j hj
    have h0 := (hB 0 (by norm_num)).trans_eq (by rw [hz])
    have h1 := (hB 1 (by norm_num)).trans_eq (by rw [hz])
    have h2 := (hB 2 (by norm_num)).trans_eq (by rw [hz])
    have h3 := (hB 3 (by norm_num)).trans_eq (by rw [hz])
    have h4 := (hB 4 (by norm_num)).trans_eq (by rw [hz])
    norm_num at h0 h1 h2 h3 h4
    interval_cases j <;>
      (simp only [sigma, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
       norm_num
       linarith)
  have hu : u p = 1 / 2 ^ 53 := by rw [hp, u_at_53]
  have hU0 := us_nonneg p
  have hUu : us p ≤ 1 / 2 ^ 53 := (us_le_u p).trans_eq hu
  have hV : ∀ j, 1 ≤ j → j ≤ 4 → |vecSum p 4 c j| ≤ 1 / 2 ^ 52 * (2 ^ 46 * (T / 2 ^ (46 * (j - 1)))) := by
    intro j h1 h4
    refine ((hvj j h1 h4).2).trans ?_
    have h5 : us p * (1 + u p) ^ (4 - j) ≤ 1 / 2 ^ 52 := by
      have : (1 + u p) ^ (4 - j) ≤ (1 + u p) ^ 3 := pow_le_pow_right₀ (by rw [hu]; norm_num) (by omega)
      calc us p * (1 + u p) ^ (4 - j) ≤ 1 / 2 ^ 53 * (1 + u p) ^ 3 := by gcongr
        _ ≤ 1 / 2 ^ 52 := by rw [hu]; norm_num
    have h6 : 0 ≤ sigma 4 c (j - 1) := sum_nonneg fun _ _ => abs_nonneg _
    exact mul_le_mul h5 (hσ (j - 1) (by omega)) h6 (by norm_num)
  have v1 := hV 1 (by norm_num) (by norm_num)
  have v2 := hV 2 (by norm_num) (by norm_num)
  have v3 := hV 3 (by norm_num) (by norm_num)
  have v4 := hV 4 (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hS
  have hx : ∑ m ∈ range 5, c m = vecSum p 4 c 0 + vecSum p 4 c 1 + vecSum p 4 c 2 + vecSum p 4 c 3 + vecSum p 4 c 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith
  rw [hx]
  have hU4 : us p ^ 4 ≤ (1 / 2 ^ 53) ^ 4 := pow_le_pow_left₀ hU0 hUu 4
  have hU3 : us p ^ 3 ≤ (1 / 2 ^ 53) ^ 3 := pow_le_pow_left₀ hU0 hUu 3
  have hU2 : us p ^ 2 ≤ (1 / 2 ^ 53) ^ 2 := pow_le_pow_left₀ hU0 hUu 2
  generalize vecSum p 4 c 0 = x0 at *
  generalize vecSum p 4 c 1 = x1 at *
  generalize vecSum p 4 c 2 = x2 at *
  generalize vecSum p 4 c 3 = x3 at *
  generalize vecSum p 4 c 4 = x4 at *
  have hv0 : |x0| ≤ |x0 + x1 + x2 + x3 + x4| + (|x1| + |x2| + |x3| + |x4|) := by
    calc |x0| = |(x0 + x1 + x2 + x3 + x4) - (x1 + x2 + x3 + x4)| := by ring_nf
      _ ≤ |x0 + x1 + x2 + x3 + x4| + |x1 + x2 + x3 + x4| := abs_sub _ _
      _ ≤ _ := by
          have h1 := abs_add_le (x1 + x2 + x3) x4
          have h2 := abs_add_three x1 x2 x3
          linarith
  have t0 := mul_le_mul hU4 hv0 (abs_nonneg _) (by positivity)
  have t1 := mul_le_mul hU4 v1 (abs_nonneg _) (by positivity)
  have t2 := mul_le_mul hU3 v2 (abs_nonneg _) (by positivity)
  have t3 := mul_le_mul hU2 v3 (abs_nonneg _) (by positivity)
  have t4 := mul_le_mul hUu v4 (abs_nonneg _) (by positivity)
  norm_num at t0 t1 t2 t3 t4 v1 v2 v3 v4 ⊢
  linarith

/-- the format's rounding against the sum `x` of the pairs: two nearest floats, within `2^{-106}|x|` and a little
more -/
theorem ozRoundDD_err (hp : p = 53) (even : ℝ → Prop) {c : ℕ → ℝ} {k : ℕ → ℤ} {a : ℤ}
    (hc : ∀ m : ℕ, m ≤ 4 → c m = (k m : ℝ) * 2 ^ (a - 46 * (m : ℤ)) ∧ |k m| ≤ 2 ^ 45 + 2 ^ 22) :
    FPair p (ozRoundDD p even c) ∧ ∃ R : ℝ, |dwVal (ozRoundDD p even c) - R| ≤ 1 / 2 ^ 106 * |R| ∧
      |∑ m ∈ range 5, c m - R| ≤ 1 / 2 ^ 212 * |∑ m ∈ range 5, c m| + 2 ^ a / 2 ^ 196 := by
  obtain ⟨q0, q1, q2, q3, hq, f0, f1, f2, f3⟩ := qdRenorm5_four p c
  have h1 := ozRound_dd p hp hc
  rw [hq] at h1
  have h2 : ozRoundDD p even c = nearestDD p even (q0, q1, q2, q3) := by simp [ozRoundDD, hq]
  obtain ⟨n1, n2⟩ := nearestDD_err p (by rw [hp]) even (q0, q1, q2, q3) ⟨f0, f1, f2, f3⟩
  rw [h2]
  refine ⟨n1, q0 + q1 + q2 + q3, n2.trans (le_of_eq ?_), ?_⟩
  · rw [hp, u_at_53]
    norm_num
  · simpa [add_assoc] using h1

/-- double-double's entry after the rounding: under the guard, the pairs `c_m` of `Xt 2^{-370}` rounded by `renorm5`
and `nearest_dd` and scaled back are within `2^{-106}|P| + (9/8)(1 + 2^{-10}) 2^{-175} S` of the entry `P = ∑ l_h u_h`, with
`S = ∑ |l_h u_h|`, for `K ≤ 2^{16}` and a row and a column that are not zero -/
theorem ozakiR_dd (hp : p = 53) (even : ℝ → Prop) {K : ℕ} (hK : K ≤ 2 ^ 16) {l u L U : ℕ → ℝ} {s s' Lm Um Xt : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hL : ∀ h < K, |s * l h - L h| ≤ 1) (hU : ∀ h < K, |s' * u h - U h| ≤ 1)
    (hLm : 2 ^ 185 * (1 - 1 / 2 ^ 51) ≤ s * Lm) (hUm : 2 ^ 185 * (1 - 1 / 2 ^ 51) ≤ s' * Um)
    (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    (hX : |Xt - ∑ h ∈ range K, L h * U h| ≤ ozDDD) {l0 u0 : ℕ → ℝ} {rmax cmax : ℝ}
    (hl : ∀ h < K, |l h| ≤ (1 + 1 / 2 ^ 51) * |l0 h| ∧ (1 - 1 / 2 ^ 51) * |l0 h| ≤ |l h|)
    (hu : ∀ h < K, |u h| ≤ (1 + 1 / 2 ^ 51) * |u0 h| ∧ (1 - 1 / 2 ^ 51) * |u0 h| ≤ |u h|)
    (hLm' : Lm ≤ (1 + 1 / 2 ^ 51) * rmax) (hUm' : Um ≤ (1 + 1 / 2 ^ 51) * cmax) (hr : 0 ≤ rmax) (hcm : 0 ≤ cmax)
    (hg : RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
      2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K)
    {c : ℕ → ℝ} {k : ℕ → ℤ}
    (hc : ∀ m : ℕ, m ≤ 4 → c m = (k m : ℝ) * 2 ^ ((-2 : ℤ) - 46 * (m : ℤ)) ∧ |k m| ≤ 2 ^ 45 + 2 ^ 22)
    (hcs : ∑ m ∈ range 5, c m = Xt / 2 ^ 370) :
    |dwVal (ozRoundDD p even c) * 2 ^ 370 / (s * s') - ∑ h ∈ range K, l h * u h| ≤
      1 / 2 ^ 106 * |∑ h ∈ range K, l h * u h| + 9 / 8 * (1 + 1 / 2 ^ 10) / 2 ^ 175 * ∑ h ∈ range K, |l h * u h| := by
  have hu53 : ExpansionBounds.u p = 1 / 2 ^ 53 := by rw [hp, u_at_53]
  have hKr : (K : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hK
  have hD0 : (0 : ℝ) ≤ ozDDD := by norm_num [ozDDD]
  have hc0 : (0 : ℝ) < 2 ^ 185 * (1 - 1 / 2 ^ 51) := by norm_num
  have hT := ozT_bound hs hs' hc0 zero_le_one hD0 hL hU hLm hUm hLs hUs hX
  have hgd := ozGuard p (by rw [hu53]; norm_num) (η := 1 / 2 ^ 51) (by positivity) (by norm_num) hl hu hLm' hUm' hr hcm hg
  obtain ⟨-, R, hR1, hR2⟩ := ozRoundDD_err p hp even hc
  rw [hu53] at hgd
  have hD : 0 < s * s' := mul_pos hs hs'
  have hLm0 : 0 ≤ Lm := (mul_nonneg_iff_of_pos_left hs).1 (hc0.le.trans hLm)
  have hUm0 : 0 ≤ Um := (mul_nonneg_iff_of_pos_left hs').1 (hc0.le.trans hUm)
  have a1 := hUm.trans (mul_le_mul_of_nonneg_left hUs hs'.le)
  have a2 := hLm.trans (mul_le_mul_of_nonneg_left hLs hs.le)
  have b1 := mul_le_mul hLm a1 hc0.le (hc0.le.trans hLm)
  have b2 := mul_le_mul hUm a2 hc0.le (hc0.le.trans hUm)
  have hPS : |∑ h ∈ range K, l h * u h| ≤ ∑ h ∈ range K, |l h * u h| := abs_sum_le_sum_abs _ _
  have hS0 : 0 ≤ ∑ h ∈ range K, |l h * u h| := sum_nonneg fun h _ => abs_nonneg _
  have hSu : 0 ≤ ∑ h ∈ range K, |u h| := sum_nonneg fun h _ => abs_nonneg _
  have hSl : 0 ≤ ∑ h ∈ range K, |l h| := sum_nonneg fun h _ => abs_nonneg _
  -- the powers of `1 ∓ u` in the guard, for `K ≤ 2^{16}`
  have hz : 1 - 1 / 2 ^ 36 ≤ (1 - 1 / 2 ^ 53 : ℝ) ^ (K + 2) := by
    have h1 := one_add_mul_le_pow (a := (-(1 / 2 ^ 53) : ℝ)) (by norm_num) (K + 2)
    rw [← sub_eq_add_neg 1 (1 / 2 ^ 53 : ℝ)] at h1
    have h2 : ((K : ℝ) + 2) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 36 := by
      calc ((K : ℝ) + 2) * (1 / 2 ^ 53) ≤ (2 ^ 16 + 2) * (1 / 2 ^ 53) := by gcongr
        _ ≤ _ := by norm_num
    refine le_trans ?_ h1
    push_cast
    linarith
  have hy : (1 + 1 / 2 ^ 53 : ℝ) ^ (K + 1) ≤ 1 + 1 / 2 ^ 35 := by
    have h1 : (1 + 1 / 2 ^ 53 : ℝ) ^ (K + 1) ≤ (1 + ExpansionBounds.u 53) ^ (2 ^ 17) := by
      rw [u_at_53]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine h1.trans ((one_add_u_pow_le 53 _ ?_ ?_).trans ?_) <;> rw [u_at_53] <;> norm_num
  generalize (1 - 1 / 2 ^ 53 : ℝ) ^ (K + 2) = Zk at *
  generalize (1 + 1 / 2 ^ 53 : ℝ) ^ (K + 1) = Yk at *
  generalize ∑ h ∈ range K, |l h * u h| = S at *
  generalize ∑ h ∈ range K, l h * u h = P at *
  generalize ∑ h ∈ range K, |u h| = Su at *
  generalize ∑ h ∈ range K, |l h| = Sl at *
  generalize dwVal (ozRoundDD p even c) = z at *
  rw [hcs] at hR2
  have hT0 : 0 ≤ Lm * Su + Um * Sl := by positivity
  have hDT : 2 * (2 ^ 185 * (1 - 1 / 2 ^ 51)) ^ 2 ≤ s * s' * (Lm * Su + Um * Sl) := by
    have e2 : s * s' * (Lm * Su + Um * Sl) = s * Lm * (s' * Su) + s' * Um * (s * Sl) := by ring
    rw [e2, sq]
    linarith [b1, b2]
  generalize Lm * Su + Um * Sl = T at *
  generalize s * s' = D at *
  -- the guard: `T ≤ 2^{10}(1 + 2^{-30}) S`
  have hTS : T ≤ 2 ^ 10 * (1 + 1 / 2 ^ 30) * S := by
    have h1 : (1 - 1 / 2 ^ 36) * (1 - 1 / 2 ^ 51) ^ 2 * T ≤ 2 ^ 10 * (1 + 1 / 2 ^ 51) ^ 2 * (1 + 1 / 2 ^ 35) * S :=
      calc (1 - 1 / 2 ^ 36) * (1 - 1 / 2 ^ 51) ^ 2 * T ≤ Zk * (1 - 1 / 2 ^ 51) ^ 2 * T := by gcongr
        _ ≤ 2 ^ 10 * (1 + 1 / 2 ^ 51) ^ 2 * Yk * S := hgd
        _ ≤ _ := by gcongr
    norm_num at h1 ⊢
    linarith
  -- before the rounding
  have hF : (1 : ℝ) / (2 ^ 185 * (1 - 1 / 2 ^ 51)) +
      ((ozDDD : ℝ) + K * 1 ^ 2) / (2 * (2 ^ 185 * (1 - 1 / 2 ^ 51)) ^ 2) ≤ (1 + 1 / 8 + 1 / 2 ^ 12) / 2 ^ 185 := by
    have h1 : ((ozDDD : ℝ) + K * 1 ^ 2) / (2 * (2 ^ 185 * (1 - 1 / 2 ^ 51)) ^ 2) ≤
        (2 ^ 183 * (1 + 2 ^ (-16 : ℤ)) + 2 ^ 16) / (2 * (2 ^ 185 * (1 - 1 / 2 ^ 51)) ^ 2) := by
      have := ozDDD_le
      rw [one_pow, mul_one]
      gcongr
    refine (add_le_add le_rfl h1).trans ?_
    norm_num
  have hpre : |Xt / D - P| ≤ (1 + 1 / 8 + 1 / 2 ^ 11) / 2 ^ 175 * S := by
    refine (hT.trans (mul_le_mul_of_nonneg_right hF hT0)).trans ?_
    calc (1 + 1 / 8 + 1 / 2 ^ 12) / 2 ^ 185 * T ≤
          (1 + 1 / 8 + 1 / 2 ^ 12) / 2 ^ 185 * (2 ^ 10 * (1 + 1 / 2 ^ 30) * S) := by gcongr
      _ = (1 + 1 / 8 + 1 / 2 ^ 12) / 2 ^ 185 * (2 ^ 10 * (1 + 1 / 2 ^ 30)) * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hS0
  -- the two roundings, scaled back
  have hE : (0 : ℝ) < 2 ^ 370 / D := by positivity
  have hlow : (1 : ℝ) / 2 ^ 198 * (2 ^ 370 / D) ≤ 1 / 2 ^ 187 * S := by
    have h1 : 2 * (2 ^ 185 * (1 - 1 / 2 ^ 51)) ^ 2 ≤ 2 ^ 10 * (1 + 1 / 2 ^ 30) * (S * D) :=
      hDT.trans ((mul_le_mul_of_nonneg_left hTS hD.le).trans (le_of_eq (by ring)))
    rw [mul_div_assoc', div_le_iff₀ hD, mul_assoc]
    generalize S * D = w at *
    norm_num at h1 ⊢
    linarith
  have r2 : |Xt / D - R * (2 ^ 370 / D)| ≤ 1 / 2 ^ 212 * |Xt / D| + 1 / 2 ^ 187 * S := by
    have e1 : Xt / D - R * (2 ^ 370 / D) = (Xt / 2 ^ 370 - R) * (2 ^ 370 / D) := by field_simp
    have e2 : |Xt / D| = |Xt / 2 ^ 370| * (2 ^ 370 / D) := by
      rw [show Xt / D = Xt / 2 ^ 370 * (2 ^ 370 / D) by field_simp, abs_mul, abs_of_pos hE]
    rw [e1, abs_mul, abs_of_pos hE, e2]
    calc _ ≤ (1 / 2 ^ 212 * |Xt / 2 ^ 370| + 2 ^ (-2 : ℤ) / 2 ^ 196) * (2 ^ 370 / D) :=
          mul_le_mul_of_nonneg_right hR2 hE.le
      _ = 1 / 2 ^ 212 * (|Xt / 2 ^ 370| * (2 ^ 370 / D)) + 1 / 2 ^ 198 * (2 ^ 370 / D) := by
          rw [show (2 : ℝ) ^ (-2 : ℤ) / 2 ^ 196 = 1 / 2 ^ 198 by norm_num]
          ring
      _ ≤ _ := by linarith
  have r1 : |z * (2 ^ 370 / D) - R * (2 ^ 370 / D)| ≤ 1 / 2 ^ 106 * |R * (2 ^ 370 / D)| := by
    rw [← sub_mul, abs_mul, abs_mul, abs_of_pos hE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR1 hE.le
  rw [mul_div_assoc]
  generalize z * (2 ^ 370 / D) = z' at *
  generalize R * (2 ^ 370 / D) = R' at *
  generalize Xt / D = Y at *
  have c1 : |Y| ≤ |P| + |Y - P| := by
    calc |Y| = |P + (Y - P)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have c2 : |R'| ≤ |P| + |Y - P| + |Y - R'| := by
    calc |R'| = |P + (Y - P) - (Y - R')| := by ring_nf
      _ ≤ |P + (Y - P)| + |Y - R'| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le P (Y - P)]
  have c3 : |z' - P| ≤ |z' - R'| + |Y - R'| + |Y - P| := by
    calc |z' - P| = |(z' - R') - (Y - R') + (Y - P)| := by ring_nf
      _ ≤ |(z' - R') - (Y - R')| + |Y - P| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_sub (z' - R') (Y - R')]
  norm_num at hpre r1 r2 c1 c2 c3 ⊢
  linarith

/-- the code's join (`join`) of an entry's 18 residues `y_k`, before the scale-back: the quotient, the slots from `s_0`
up, their digits, the five pairs and the rounding -/
noncomputable def ozJoinDD (even : ℝ → Prop) (fused : Bool) (y : ℕ → ℤ) : ℝ × ℝ :=
  let q := RN p (RN p (ozQuot p y ozMod 18 + magicM) - magicM)
  let dig := ozDigitC p 23 (ozSlotC p fused 18 23 6 y) (ozQpC p 18 23 6 q)
  ozRoundDD p even fun m => ozPairC p 23 6 2 186 dig (4 - m)

/-- an entry of `dd_matmul` by Ozaki scheme II that the guard keeps, from its residues: integers `L_h`, `U_h` within 1 of
the scaled entries, and residues `y_k ≡ c_k ∑ L_h U_h` with `2|y_k| ≤ m_k + 3`, which `ozRes_operand_dd`, `ozRes_long`
and `ozRes_chain` give -/
theorem ozaki_dd (hp : p = 53) (even : ℝ → Prop) (fused : Bool) {K : ℕ} (hK : K ≤ 2 ^ 16) {l u : ℕ → ℝ}
    {L U : ℕ → ℤ} {s s' Lm Um : ℝ} (hs : 0 < s) (hs' : 0 < s') (hL : ∀ h < K, |s * l h - L h| ≤ 1)
    (hU : ∀ h < K, |s' * u h - U h| ≤ 1) (hLB : ∀ h < K, |L h| ≤ 2 ^ 186 + 2 ^ 136)
    (hUB : ∀ h < K, |U h| ≤ 2 ^ 186 + 2 ^ 136) (hLm : 2 ^ 185 * (1 - 1 / 2 ^ 51) ≤ s * Lm)
    (hUm : 2 ^ 185 * (1 - 1 / 2 ^ 51) ≤ s' * Um) (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    {c y : ℕ → ℤ} (hc : ∀ k < 18, c k * (ozMk 18 k : ℤ) ≡ 1 [ZMOD ozMod k])
    (hy : ∀ k < 18, 2 * |y k| ≤ ozMod k + 3)
    (hcong : ∀ k < 18, y k ≡ c k * ∑ h ∈ range K, L h * U h [ZMOD ozMod k]) {l0 u0 : ℕ → ℝ} {rmax cmax : ℝ}
    (hl : ∀ h < K, |l h| ≤ (1 + 1 / 2 ^ 51) * |l0 h| ∧ (1 - 1 / 2 ^ 51) * |l0 h| ≤ |l h|)
    (hu : ∀ h < K, |u h| ≤ (1 + 1 / 2 ^ 51) * |u0 h| ∧ (1 - 1 / 2 ^ 51) * |u0 h| ≤ |u h|)
    (hLm' : Lm ≤ (1 + 1 / 2 ^ 51) * rmax) (hUm' : Um ≤ (1 + 1 / 2 ^ 51) * cmax) (hr : 0 ≤ rmax) (hcm : 0 ≤ cmax)
    (hg : RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
      2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K) :
    FPair p (ozJoinDD p even fused y) ∧
      |dwVal (ozJoinDD p even fused y) * 2 ^ 370 / (s * s') - ∑ h ∈ range K, l h * u h| ≤
        1 / 2 ^ 106 * |∑ h ∈ range K, l h * u h| + 9 / 8 * (1 + 1 / 2 ^ 10) / 2 ^ 175 * ∑ h ∈ range K, |l h * u h| := by
  obtain ⟨q, hq, -, hdig, -, lost, hlost, hsum⟩ := ozJoin_dd p hp fused hc hy hcong (ozX_dd hK hLB hUB)
  have hrnd := rndC_err p hp
  have hpairs := ozPairs_dd p hp hdig fun n => ozDigit_le hrnd 23 _ n
  simp only [ozJoinDD, hq]
  refine ⟨(ozRoundDD_err p hp even fun m hm => hpairs m hm).1, ?_⟩
  refine ozakiR_dd p hp even hK (L := fun h => L h) (U := fun h => U h)
    (Xt := ((∑ h ∈ range K, L h * U h - lost : ℤ) : ℝ)) hs hs' hL hU hLm hUm hLs hUs ?_ hl hu hLm' hUm' hr hcm hg
    (fun m hm => hpairs m hm) ?_
  · have h1 : ((|lost| : ℤ) : ℝ) ≤ (ozDDD : ℝ) := by exact_mod_cast hlost
    push_cast at h1 ⊢
    rwa [sub_sub_cancel_left, abs_neg]
  · rw [ozPairs_rev, hsum]
    norm_num [zpow_neg, div_eq_mul_inv]

end ExpansionBounds
