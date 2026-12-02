import ExpansionBounds.OzakiRes
import ExpansionBounds.Renorm
import ExpansionBounds.AccDWPlusDW
import ExpansionBounds.AccThm

/-!
# `ozaki`: the rounding of quad-double's pairs to the format

`renorm5` (`qd::renorm5`, which `qdRenorm5` models branch for branch) takes five parts to four with `FastTwoSum` in both
passes. For parts `c_m = k_m 2^{a-48m}` with `|k_m| ≤ 2^{47} + 2^{23}`, each `FastTwoSum` returns what `TwoSum` does:
the first pass's partial sums stay within `2^{a-48m+48}`, and in the second pass the accumulator is zero or a multiple
of a power of two above the next term (`ozLevel`, `qdRenorm5_sum`). So `renorm5` sums as `Ren_4`, and Theorem 9 (b)
and (d) bound its error by `u^4 |x| + 2^{a-202}` (`ozRound_qd`). The code's pairs have that form with `a = -26`
(`ozPairs_qd`), and with Proposition 52 and the guard an entry is within
`(6785/2048)(1 + 2^{-20}) 2^{-208} S ≤ 2^{-206.25} S` after the rounding (`ozakiR_qd`, `ozR_qd_74`). Octo-double's
rounding, ten parts to eight, is not covered.
-/

namespace ExpansionBounds

open Finset

set_option exponentiation.threshold 1000

variable (p : ℤ)

/-- the second pass of `Ren_n` with `FastTwoSum` in place of `TwoSum`, as `renPass` -/
noncomputable def renPassF : ℕ → ℝ → List ℝ → List ℝ
  | _, acc, [] => [acc]
  | b, acc, v :: vs =>
    if b ≠ 0 ∧ (fastTwoSum p acc v).2 ≠ 0 then
      (fastTwoSum p acc v).1 :: renPassF (b - 1) (fastTwoSum p acc v).2 vs
    else renPassF b (fastTwoSum p acc v).1 vs

/-- the second pass of quad-double's `renorm5` (`qd::renorm5`) from the first pass's `a_0, …, a_4`: an error is
kept as the next part when it is nonzero, and `a_4` is added plainly once four parts are set -/
noncomputable def qd5Pass (a0 a1 a2 a3 a4 : ℝ) : List ℝ :=
  if a1 ≠ 0 then
    if (fastTwoSum p a1 a2).2 ≠ 0 then
      if (fastTwoSum p (fastTwoSum p a1 a2).2 a3).2 ≠ 0 then
        [a0, (fastTwoSum p a1 a2).1, (fastTwoSum p (fastTwoSum p a1 a2).2 a3).1,
          RN p ((fastTwoSum p (fastTwoSum p a1 a2).2 a3).2 + a4)]
      else
        [a0, (fastTwoSum p a1 a2).1, (fastTwoSum p (fastTwoSum p (fastTwoSum p a1 a2).2 a3).1 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a1 a2).2 a3).1 a4).2]
    else
      if (fastTwoSum p (fastTwoSum p a1 a2).1 a3).2 ≠ 0 then
        [a0, (fastTwoSum p (fastTwoSum p a1 a2).1 a3).1, (fastTwoSum p (fastTwoSum p (fastTwoSum p a1 a2).1 a3).2 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a1 a2).1 a3).2 a4).2]
      else
        [a0, (fastTwoSum p (fastTwoSum p (fastTwoSum p a1 a2).1 a3).1 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a1 a2).1 a3).1 a4).2, 0]
  else
    if (fastTwoSum p a0 a2).2 ≠ 0 then
      if (fastTwoSum p (fastTwoSum p a0 a2).2 a3).2 ≠ 0 then
        [(fastTwoSum p a0 a2).1, (fastTwoSum p (fastTwoSum p a0 a2).2 a3).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).2 a3).2 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).2 a3).2 a4).2]
      else
        [(fastTwoSum p a0 a2).1, (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).2 a3).1 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).2 a3).1 a4).2, 0]
    else
      if (fastTwoSum p (fastTwoSum p a0 a2).1 a3).2 ≠ 0 then
        [(fastTwoSum p (fastTwoSum p a0 a2).1 a3).1, (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).1 a3).2 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).1 a3).2 a4).2, 0]
      else
        [(fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).1 a3).1 a4).1,
          (fastTwoSum p (fastTwoSum p (fastTwoSum p a0 a2).1 a3).1 a4).2, 0, 0]

/-- quad-double's `renorm5` (`qd::renorm5`) of finite `c_0, …, c_4`: a first pass of `FastTwoSum`s from the bottom,
then `qd5Pass` -/
noncomputable def qdRenorm5 (c : ℕ → ℝ) : List ℝ :=
  qd5Pass p (fastTwoSum p (c 0) (fastTwoSum p (c 1) (fastTwoSum p (c 2) (fastTwoSum p (c 3) (c 4)).1).1).1).1
    (fastTwoSum p (c 0) (fastTwoSum p (c 1) (fastTwoSum p (c 2) (fastTwoSum p (c 3) (c 4)).1).1).1).2
    (fastTwoSum p (c 1) (fastTwoSum p (c 2) (fastTwoSum p (c 3) (c 4)).1).1).2
    (fastTwoSum p (c 2) (fastTwoSum p (c 3) (c 4)).1).2 (fastTwoSum p (c 3) (c 4)).2

/-- `qd5Pass` is the second pass of `Ren_4` with `FastTwoSum`, where its first step keeps `(a_0, a_1)` -/
theorem qd5Pass_sum {a0 a1 a2 a3 a4 : ℝ} (h : fastTwoSum p a0 a1 = (a0, a1)) :
    (qd5Pass p a0 a1 a2 a3 a4).sum = (renPassF p 3 a0 [a1, a2, a3, a4]).sum := by
  simp only [renPassF, h]
  unfold qd5Pass
  split_ifs <;> simp_all [fastTwoSum]

/-- VecSum of `c_0, …, c_4` written out, from the partial sums `s_4 = c_4`, `s_i = RN(c_i + s_{i+1})` -/
theorem vecSum_four (c : ℕ → ℝ) :
    vecSum p 4 c 0 = (twoSum p (c 0) (twoSum p (c 1) (twoSum p (c 2) (twoSum p (c 3) (c 4)).1).1).1).1 ∧
      vecSum p 4 c 1 = (twoSum p (c 0) (twoSum p (c 1) (twoSum p (c 2) (twoSum p (c 3) (c 4)).1).1).1).2 ∧
      vecSum p 4 c 2 = (twoSum p (c 1) (twoSum p (c 2) (twoSum p (c 3) (c 4)).1).1).2 ∧
      vecSum p 4 c 3 = (twoSum p (c 2) (twoSum p (c 3) (c 4)).1).2 ∧ vecSum p 4 c 4 = (twoSum p (c 3) (c 4)).2 := by
  simp [vecSum]

/-- `TwoSum` of multiples of `2^E` gives multiples of `2^E` -/
theorem twoSum_mult {E : ℤ} {a b : ℝ} (ha : Mult E a) (hb : Mult E b) :
    Mult E (twoSum p a b).1 ∧ Mult E (twoSum p a b).2 := by
  have hs := RN_mult p (ha.add hb)
  have hb' := RN_mult p (hs.sub ha)
  exact ⟨hs, RN_mult p ((RN_mult p (ha.sub (RN_mult p (hs.sub hb')))).add (RN_mult p (hb.sub hb')))⟩

/-- a nonzero multiple of `2^E` is at least `2^E` -/
theorem mult_abs_ge {E : ℤ} {x : ℝ} (hx : Mult E x) (h0 : x ≠ 0) : (2 : ℝ) ^ E ≤ |x| := by
  obtain ⟨k, rfl⟩ := hx
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h0
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have h2 : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) E
  rw [abs_mul, abs_of_pos h2]
  nlinarith

variable [Prec_gt_0 p]

/-- `FastTwoSum` of a `TwoSum`'s result returns it -/
theorem fastTwoSum_twoSum (hp : 1 < p) {a b : ℝ} (ha : F p a) (hb : F p b) :
    fastTwoSum p (twoSum p a b).1 (twoSum p a b).2 = twoSum p a b := by
  have hadd := twoSum_add p hp ha hb
  have h1 : RN p ((twoSum p a b).1 + (twoSum p a b).2) = (twoSum p a b).1 := by rw [hadd]; rfl
  have h0 : RN p 0 = 0 := RN_of_F p (F_zero p)
  refine Prod.ext h1 ?_
  show RN p ((twoSum p a b).2 - RN p (RN p ((twoSum p a b).1 + (twoSum p a b).2) - (twoSum p a b).1)) = _
  rw [h1, sub_self, h0, sub_zero, RN_of_F p (F_twoSum_snd p a b)]

/-- the second pass with `FastTwoSum` is `Ren_n`'s where each step's accumulator, zero or a multiple of `2^{G_j}`,
is at least the next term: `w_0, …, w_j` are multiples of `2^{G_j}` and `|w_{j+1}| < 2^{G_j}` -/
theorem renPassF_eq (hp : 1 < p) {G : ℕ → ℤ} {w : ℕ → ℝ} (hw : ∀ j, F p (w j)) :
    ∀ (m i b : ℕ) (acc : ℝ), F p acc →
      (∀ j, i ≤ j → j < i + m → (∀ k, k ≤ j → Mult (G j) (w k)) ∧ |w (j + 1)| < 2 ^ G j) →
      (∀ j, i ≤ j → j < i + m → Mult (G j) acc) →
      renPassF p b acc ((List.range m).map fun k => w (i + 1 + k)) =
        renPass p b acc ((List.range m).map fun k => w (i + 1 + k)) := by
  intro m
  induction m with
  | zero => intro i b acc _ _ _; simp [renPassF, renPass]
  | succ m ih =>
    intro i b acc hacc hG hA
    have hi := hG i le_rfl (by omega)
    have hv := hw (i + 1)
    have hft : fastTwoSum p acc (w (i + 1)) = twoSum p acc (w (i + 1)) := by
      by_cases h0 : acc = 0
      · subst h0
        rw [fastTwoSum_zero_left p hv, twoSum_zero_left p hp hv]
      · exact facts_b p hp hacc hv (hi.2.le.trans (mult_abs_ge (hA i le_rfl (by omega)) h0))
    have hlist : (List.range (m + 1)).map (fun k => w (i + 1 + k)) =
        w (i + 1) :: (List.range m).map (fun k => w (i + 1 + 1 + k)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun k _ => ?_)
      simp only [Function.comp_apply]
      congr 1
      omega
    have hG' : ∀ j, i + 1 ≤ j → j < i + 1 + m → (∀ k, k ≤ j → Mult (G j) (w k)) ∧ |w (j + 1)| < 2 ^ G j :=
      fun j h1 h2 => hG j (by omega) (by omega)
    have hA' : ∀ j, i + 1 ≤ j → j < i + 1 + m →
        Mult (G j) (twoSum p acc (w (i + 1))).1 ∧ Mult (G j) (twoSum p acc (w (i + 1))).2 :=
      fun j h1 h2 => twoSum_mult p (hA j (by omega) (by omega)) ((hG j (by omega) (by omega)).1 (i + 1) h1)
    rw [hlist]
    simp only [renPassF, renPass, hft]
    split_ifs
    · rw [ih (i + 1) (b - 1) _ (F_twoSum_snd p _ _) hG' (fun j h1 h2 => (hA' j h1 h2).2)]
    · rw [ih (i + 1) b _ (F_twoSum_fst p _ _) hG' (fun j h1 h2 => (hA' j h1 h2).1)]

/-- `FastTwoSum` is `TwoSum` where the first operand is zero or at least the second -/
theorem fastTwoSum_eq (hp : 1 < p) {a b : ℝ} (ha : F p a) (hb : F p b) (h : a = 0 ∨ |b| ≤ |a|) :
    fastTwoSum p a b = twoSum p a b := by
  rcases h with rfl | h
  · rw [fastTwoSum_zero_left p hb, twoSum_zero_left p hp hb]
  · exact facts_b p hp ha hb h

/-- `renorm5` is `Ren_4` where each `FastTwoSum` of the first pass has its first operand zero or at least the
partial sum, and each step `j` of the second pass has `v_0, …, v_j` multiples of `2^{G_j}` and `|v_{j+1}| < 2^{G_j}` -/
theorem qdRenorm5_sum (hp : 1 < p) {c : ℕ → ℝ} (hc : ∀ i ≤ 4, F p (c i))
    (h3 : c 3 = 0 ∨ |c 4| ≤ |c 3|) (h2 : c 2 = 0 ∨ |(twoSum p (c 3) (c 4)).1| ≤ |c 2|)
    (h1 : c 1 = 0 ∨ |(twoSum p (c 2) (twoSum p (c 3) (c 4)).1).1| ≤ |c 1|)
    (h0 : c 0 = 0 ∨ |(twoSum p (c 1) (twoSum p (c 2) (twoSum p (c 3) (c 4)).1).1).1| ≤ |c 0|)
    {G : ℕ → ℤ} (hG : ∀ j < 4, (∀ k ≤ j, Mult (G j) (vecSum p 4 c k)) ∧ |vecSum p 4 c (j + 1)| < 2 ^ G j) :
    (qdRenorm5 p c).sum = (ren p 4 4 c).sum := by
  have hF4 := hc 4 (by norm_num)
  have hF3 := F_twoSum_fst p (c 3) (c 4)
  have hF2 := F_twoSum_fst p (c 2) (twoSum p (c 3) (c 4)).1
  have hF1 := F_twoSum_fst p (c 1) (twoSum p (c 2) (twoSum p (c 3) (c 4)).1).1
  have hv := vecSum_F p 4 c hc
  obtain ⟨e0, e1, e2, e3, e4⟩ := vecSum_four p c
  unfold qdRenorm5
  rw [fastTwoSum_eq p hp (hc 3 (by norm_num)) hF4 h3, fastTwoSum_eq p hp (hc 2 (by norm_num)) hF3 h2,
    fastTwoSum_eq p hp (hc 1 (by norm_num)) hF2 h1, fastTwoSum_eq p hp (hc 0 (by norm_num)) hF1 h0,
    qd5Pass_sum p (fastTwoSum_twoSum p hp (hc 0 (by norm_num)) hF1), ← e0, ← e1, ← e2, ← e3, ← e4]
  have hlist : [vecSum p 4 c 1, vecSum p 4 c 2, vecSum p 4 c 3, vecSum p 4 c 4] =
      (List.range 4).map (fun k => vecSum p 4 c (0 + 1 + k)) := by
    simp [List.range_succ]
  have hren : ren p 4 4 c = renPass p 3 (vecSum p 4 c 0) ((List.range 4).map fun k => vecSum p 4 c (0 + 1 + k)) := by
    simp only [zero_add, add_comm 1]
    rfl
  rw [hlist, hren, renPassF_eq p hp hv 4 0 3 _ (hv 0) (fun j _ hj => hG j (by omega))
    (fun j _ hj => (hG j (by omega)).1 0 (Nat.zero_le _))]

/-- a level of VecSum: `s = RN(a + b)` with `|s| ≤ 2^{E + p - 1}` is a multiple of some `2^G`, `G ≤ E`, that exceeds the
error `v` -/
theorem ozLevel (hp : 1 < p) {a b : ℝ} (ha : F p a) (hb : F p b) {E : ℤ}
    (hs : |(twoSum p a b).1| ≤ 2 ^ (E + p - 1)) :
    ∃ G ≤ E, Mult G (twoSum p a b).1 ∧ |(twoSum p a b).2| < 2 ^ G := by
  obtain ⟨hadd, hle, -⟩ := facts_a p hp ha hb
  have hu := u_pos p
  by_cases h0 : (twoSum p a b).1 = 0
  · have hab : a + b = 0 := RN_eq_zero p h0
    refine ⟨E, le_rfl, ⟨0, by rw [h0]; simp⟩, ?_⟩
    have : (twoSum p a b).2 = 0 := by linarith
    rw [this, abs_zero]
    exact zpow_pos (by norm_num) E
  · obtain ⟨G, hM, hlo, hhi⟩ := exists_exp p (F_twoSum_fst p a b) h0
    refine ⟨G, ?_, hM, ?_⟩
    · have h := hlo.trans hs
      have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
      linarith
    · -- `|v| ≤ ū|s + v|`, so `|v| ≤ u|s| < u 2^{G+p} = 2^G`
      have h1 : |(twoSum p a b).2| ≤ us p * (|(twoSum p a b).1| + |(twoSum p a b).2|) := by
        refine (hle.trans (min_le_right _ _)).trans ?_
        rw [← hadd]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (us_nonneg p)
      have h2 : |(twoSum p a b).2| ≤ u p * |(twoSum p a b).1| := by
        unfold us at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h1
        nlinarith [abs_nonneg (twoSum p a b).2]
      have h3 : u p * (2 : ℝ) ^ (G + p) = 2 ^ G := by
        rw [u, ← zpow_add₀ (by norm_num)]
        ring_nf
      have h4 := mul_lt_mul_of_pos_left hhi hu
      linarith

/-- quad-double's rounding error past `u^4 |x|`, in units of `2^a`, from parts `|c_m| ≤ K 2^{a - 48 m}`: Theorem 9
(b) with `k = 0`, `ū^{5-j} |v_j|`, and the `u^4 |v_0|` above `u^4 |x|`, with `|v_j|` by (d) -/
noncomputable def ozRqd (w K : ℝ) : ℝ :=
  let V4 := w * (K * (2 ^ 144)⁻¹ + K * (2 ^ 192)⁻¹)
  let V3 := w * (1 + w) * (K * (2 ^ 96)⁻¹ + K * (2 ^ 144)⁻¹ + K * (2 ^ 192)⁻¹)
  let V2 := w * (1 + w) ^ 2 * (K * (2 ^ 48)⁻¹ + K * (2 ^ 96)⁻¹ + K * (2 ^ 144)⁻¹ + K * (2 ^ 192)⁻¹)
  let V1 := w * (1 + w) ^ 3 * (K + K * (2 ^ 48)⁻¹ + K * (2 ^ 96)⁻¹ + K * (2 ^ 144)⁻¹ + K * (2 ^ 192)⁻¹)
  w ^ 4 * (V1 + V2 + V3 + V4) + w ^ 4 * V1 + w ^ 3 * V2 + w ^ 2 * V3 + w * V4

/-- `ū |v_4| ≈ 2^{-203}` dominates: the sum stays under `2^{-202}` -/
theorem ozRqd_le : ozRqd (2 ^ (-53 : ℤ)) (2 ^ 47 + 2 ^ 23) ≤ (2 ^ 202)⁻¹ := by norm_num [ozRqd]

/-- VecSum's partial sum one level up: `|c| ≤ K 2^E`, `K + 1 ≤ 2^{48}`, and `|s| ≤ 2^E` give `|RN(c + s)| ≤ 2^{E+48}` -/
theorem ozPartial {c s K : ℝ} {E : ℤ} (hK : K + 1 ≤ 2 ^ 48) (hc : |c| ≤ K * 2 ^ E) (hs : |s| ≤ 2 ^ E) :
    |(twoSum p c s).1| ≤ 2 ^ (E + 48) := by
  show |RN p (c + s)| ≤ _
  refine abs_RN_le_of_F p (F_two_zpow p _) ?_
  have hE : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) E
  rw [zpow_add₀ (by norm_num), show (2 : ℝ) ^ (48 : ℤ) = 2 ^ 48 by norm_num]
  calc |c + s| ≤ |c| + |s| := abs_add_le _ _
    _ ≤ K * 2 ^ E + 2 ^ E := by linarith
    _ ≤ 2 ^ E * 2 ^ 48 := by nlinarith

/-- quad-double's rounding of five parts `c_m = k_m 2^{a - 48m}`, `|k_m| ≤ 2^{47} + 2^{23}`, to four: `renorm5`
is `Ren_4` (each `FastTwoSum` has its first operand zero or at least the second), and it errs by at most
`u^4 |x| + 2^{a - 202}` for `x = ∑ c_m` -/
theorem ozRound_qd (hp : p = 53) {c : ℕ → ℝ} {k : ℕ → ℤ} {a : ℤ}
    (hc : ∀ m ≤ 4, c m = (k m : ℝ) * 2 ^ (a - 48 * (m : ℤ)) ∧ |k m| ≤ 2 ^ 47 + 2 ^ 23) :
    |∑ m ∈ range 5, c m - (qdRenorm5 p c).sum| ≤ 2 ^ (-212 : ℤ) * |∑ m ∈ range 5, c m| + 2 ^ (a - 202) := by
  have hp1 : 1 < p := by rw [hp]; norm_num
  set K : ℝ := 2 ^ 47 + 2 ^ 23 with hK
  have hA : (0 : ℝ) < 2 ^ a := zpow_pos (by norm_num) a
  -- each part: a float, a multiple of `2^{a-48m}`, zero or at least that, and at most `K 2^{a-48m}`
  have hpart : ∀ m ≤ 4, F p (c m) ∧ Mult (a - 48 * (m : ℤ)) (c m) ∧
      (c m = 0 ∨ 2 ^ (a - 48 * (m : ℤ)) ≤ |c m|) ∧ |c m| ≤ K * 2 ^ (a - 48 * (m : ℤ)) := by
    intro m hm
    obtain ⟨hcm, hk⟩ := hc m hm
    have hE : (0 : ℝ) < 2 ^ (a - 48 * (m : ℤ)) := zpow_pos (by norm_num) _
    have hkR : |(k m : ℝ)| ≤ K := by rw [hK]; exact_mod_cast hk
    refine ⟨?_, ⟨k m, hcm⟩, ?_, ?_⟩
    · rw [hcm, mul_comm]
      refine F_zpow_mul p _ (F_int_le p ?_)
      rw [hp]
      have : K ≤ (2 : ℝ) ^ (53 : ℤ) := by rw [hK]; norm_num
      linarith
    · by_cases h0 : k m = 0
      · left
        rw [hcm, h0]
        simp
      · right
        rw [hcm, abs_mul, abs_of_pos hE]
        have : (1 : ℝ) ≤ |(k m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        nlinarith
    · rw [hcm, abs_mul, abs_of_pos hE]
      exact mul_le_mul_of_nonneg_right hkR hE.le
  have hcF : ∀ i ≤ 4, F p (c i) := fun i hi => (hpart i hi).1
  have hK48 : K + 1 ≤ 2 ^ 48 := by rw [hK]; norm_num
  clear_value K
  obtain ⟨F0, M0, Z0, B0⟩ := hpart 0 (by norm_num)
  obtain ⟨F1, M1, Z1, B1⟩ := hpart 1 (by norm_num)
  obtain ⟨F2, M2, Z2, B2⟩ := hpart 2 (by norm_num)
  obtain ⟨F3, M3, Z3, B3⟩ := hpart 3 (by norm_num)
  obtain ⟨F4, M4, Z4, B4⟩ := hpart 4 (by norm_num)
  norm_num at M0 Z0 B0 M1 Z1 B1 M2 Z2 B2 M3 Z3 B3 M4 Z4 B4
  -- the partial sums `s_3, …, s_0` and their bounds
  set s3 := (twoSum p (c 3) (c 4)).1 with hs3
  set s2 := (twoSum p (c 2) s3).1 with hs2
  set s1 := (twoSum p (c 1) s2).1 with hs1
  have b4 : |c 4| ≤ 2 ^ (a - 144) := by
    refine B4.trans ?_
    rw [show a - 144 = a - 192 + 48 by ring, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (48 : ℤ) = 2 ^ 48 by norm_num]
    have : (0 : ℝ) < 2 ^ (a - 192) := zpow_pos (by norm_num) _
    nlinarith
  have b3 : |s3| ≤ 2 ^ (a - 96) := by
    have := ozPartial p hK48 B3 b4
    ring_nf at this ⊢
    exact this
  have b2 : |s2| ≤ 2 ^ (a - 48) := by
    have := ozPartial p hK48 B2 b3
    ring_nf at this ⊢
    exact this
  have b1 : |s1| ≤ 2 ^ a := by
    have := ozPartial p hK48 B1 b2
    ring_nf at this ⊢
    exact this
  have b0 : |(twoSum p (c 0) s1).1| ≤ 2 ^ (a + 48) := ozPartial p hK48 B0 b1
  -- the first pass: each `FastTwoSum` has its first operand zero or at least the partial sum
  have h3 : c 3 = 0 ∨ |c 4| ≤ |c 3| := Z3.imp_right fun h => b4.trans h
  have h2 : c 2 = 0 ∨ |s3| ≤ |c 2| := Z2.imp_right fun h => b3.trans h
  have h1 : c 1 = 0 ∨ |s2| ≤ |c 1| := Z1.imp_right fun h => b2.trans h
  have h0 : c 0 = 0 ∨ |s1| ≤ |c 0| := Z0.imp_right fun h => b1.trans h
  -- the second pass: at step `j`, `v_0, …, v_j` are multiples of `2^{G_j}`, `G_j` the exponent of `s_j`'s ulp
  have Fs3 : F p s3 := F_twoSum_fst p _ _
  have Fs2 : F p s2 := F_twoSum_fst p _ _
  have Fs1 : F p s1 := F_twoSum_fst p _ _
  obtain ⟨G3, hG3, M3s, L3⟩ := ozLevel p hp1 F3 F4 (E := a - 148)
    (by rw [show a - 148 + p - 1 = a - 96 by rw [hp]; ring]; exact b3)
  obtain ⟨G2, hG2, M2s, L2⟩ := ozLevel p hp1 F2 Fs3 (E := a - 100)
    (by rw [show a - 100 + p - 1 = a - 48 by rw [hp]; ring]; exact b2)
  obtain ⟨G1, hG1, M1s, L1⟩ := ozLevel p hp1 F1 Fs2 (E := a - 52)
    (by rw [show a - 52 + p - 1 = a by rw [hp]; ring]; exact b1)
  obtain ⟨G0, hG0, M0s, L0⟩ := ozLevel p hp1 F0 Fs1 (E := a - 4)
    (by rw [show a - 4 + p - 1 = a + 48 by rw [hp]; ring]; exact b0)
  obtain ⟨e0, e1, e2, e3, e4⟩ := vecSum_four p c
  have hex : ∀ j, ∃ G : ℤ, j < 4 → (∀ i ≤ j, Mult G (vecSum p 4 c i)) ∧ |vecSum p 4 c (j + 1)| < 2 ^ G := by
    intro j
    match j with
    | 0 => exact ⟨G0, fun _ => ⟨fun i hi => by interval_cases i; rw [e0]; exact M0s, by rw [e1]; exact L0⟩⟩
    | 1 =>
      have T0 := twoSum_mult p (M0.mono (by linarith)) M1s
      exact ⟨G1, fun _ => ⟨fun i hi => by
        interval_cases i
        · rw [e0]; exact T0.1
        · rw [e1]; exact T0.2, by rw [e2]; exact L1⟩⟩
    | 2 =>
      have T1 := twoSum_mult p (M1.mono (by linarith)) M2s
      have T0 := twoSum_mult p (M0.mono (by linarith)) T1.1
      exact ⟨G2, fun _ => ⟨fun i hi => by
        interval_cases i
        · rw [e0]; exact T0.1
        · rw [e1]; exact T0.2
        · rw [e2]; exact T1.2, by rw [e3]; exact L2⟩⟩
    | 3 =>
      have T2 := twoSum_mult p (M2.mono (by linarith)) M3s
      have T1 := twoSum_mult p (M1.mono (by linarith)) T2.1
      have T0 := twoSum_mult p (M0.mono (by linarith)) T1.1
      exact ⟨G3, fun _ => ⟨fun i hi => by
        interval_cases i
        · rw [e0]; exact T0.1
        · rw [e1]; exact T0.2
        · rw [e2]; exact T1.2
        · rw [e3]; exact T2.2, by rw [e4]; exact L3⟩⟩
    | _ + 4 => exact ⟨0, fun h => absurd h (by omega)⟩
  choose G hG using hex
  have hsum := qdRenorm5_sum p hp1 hcF h3 h2 h1 h0 (G := G) hG
  have hErr : ∑ m ∈ range 5, c m - (qdRenorm5 p c).sum = renErr p 4 c := by rw [hsum]; rfl
  rw [hErr]
  -- Theorem 9 (b) with `k = 0`, and (d)
  have hB := renErr_le p hp1 4 (by norm_num) c hcF 0 (by norm_num)
  have hIoc : ∑ j ∈ Ioc 0 4, us p ^ (4 + 1 - j) * |vecSum p 4 c j| = us p ^ 4 * |vecSum p 4 c 1| +
      us p ^ 3 * |vecSum p 4 c 2| + us p ^ 2 * |vecSum p 4 c 3| + us p * |vecSum p 4 c 4| := by
    rw [show Finset.Ioc 0 4 = {1, 2, 3, 4} by decide]
    simp [Finset.sum_insert]
    ring
  rw [hIoc, Nat.sub_zero] at hB
  obtain ⟨-, hvj⟩ := vecSum_bounds p hp1 4 c hcF
  have hσ0 : sigma 4 c 0 = |c 0| + |c 1| + |c 2| + |c 3| + |c 4| := by simp [sigma, Finset.sum_range_succ]
  have hσ1 : sigma 4 c 1 = |c 1| + |c 2| + |c 3| + |c 4| := by
    simp [sigma, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  have hσ2 : sigma 4 c 2 = |c 2| + |c 3| + |c 4| := by
    simp [sigma, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  have hσ3 : sigma 4 c 3 = |c 3| + |c 4| := by simp [sigma, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ]
  have v1 := (hvj 1 (by norm_num) (by norm_num)).2
  have v2 := (hvj 2 (by norm_num) (by norm_num)).2
  have v3 := (hvj 3 (by norm_num) (by norm_num)).2
  have v4 := (hvj 4 (by norm_num) (by norm_num)).2
  simp only [Nat.reduceSub, hσ0, hσ1, hσ2, hσ3] at v1 v2 v3 v4
  -- `v_0 = x - v_1 - … - v_4`
  have hS := vecSum_sum p hp1 4 c hcF
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hS
  have hx : ∑ m ∈ range 5, c m = c 0 + c 1 + c 2 + c 3 + c 4 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hv0 : |vecSum p 4 c 0| ≤ |∑ m ∈ range 5, c m| + |vecSum p 4 c 1| + |vecSum p 4 c 2| +
      |vecSum p 4 c 3| + |vecSum p 4 c 4| := by
    rw [hx, abs_le]
    constructor <;> linarith [le_abs_self (c 0 + c 1 + c 2 + c 3 + c 4), neg_abs_le (c 0 + c 1 + c 2 + c 3 + c 4),
      le_abs_self (vecSum p 4 c 1), neg_abs_le (vecSum p 4 c 1), le_abs_self (vecSum p 4 c 2),
      neg_abs_le (vecSum p 4 c 2), le_abs_self (vecSum p 4 c 3), neg_abs_le (vecSum p 4 c 3),
      le_abs_self (vecSum p 4 c 4), neg_abs_le (vecSum p 4 c 4)]
  -- the numbers: `ū ≤ u = 2^{-53}`, and the parts in units of `2^a`
  have hu : u p = 2 ^ (-53 : ℤ) := by rw [u, hp]
  have hU0 := us_nonneg p
  have hUu : us p ≤ 2 ^ (-53 : ℤ) := (us_le_u p).trans_eq hu
  rw [hu] at v1 v2 v3 v4
  set A : ℝ := 2 ^ a with hAdef
  have hz : ∀ n : ℕ, (2 : ℝ) ^ (a - n) = A * (2 ^ n)⁻¹ := fun n => by
    rw [zpow_sub₀ (by norm_num), div_eq_mul_inv, zpow_natCast]
  rw [show a - 192 = a - (192 : ℕ) by norm_num, hz] at B4
  rw [show a - 144 = a - (144 : ℕ) by norm_num, hz] at B3
  rw [show a - 96 = a - (96 : ℕ) by norm_num, hz] at B2
  rw [show a - 48 = a - (48 : ℕ) by norm_num, hz] at B1
  rw [show a - 202 = a - (202 : ℕ) by norm_num, hz]
  have hσ' : 0 ≤ K * A := by rw [hK]; positivity
  set w : ℝ := (2 : ℝ) ^ (-53 : ℤ) with hw
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set V4 := w * (K * A * (2 ^ 144)⁻¹ + K * A * (2 ^ 192)⁻¹) with hV4
  set V3 := w * (1 + w) * (K * A * (2 ^ 96)⁻¹ + K * A * (2 ^ 144)⁻¹ + K * A * (2 ^ 192)⁻¹) with hV3
  set V2 := w * (1 + w) ^ 2 * (K * A * (2 ^ 48)⁻¹ + K * A * (2 ^ 96)⁻¹ + K * A * (2 ^ 144)⁻¹ +
    K * A * (2 ^ 192)⁻¹) with hV2
  set V1 := w * (1 + w) ^ 3 * (K * A + K * A * (2 ^ 48)⁻¹ + K * A * (2 ^ 96)⁻¹ + K * A * (2 ^ 144)⁻¹ +
    K * A * (2 ^ 192)⁻¹) with hV1
  have W4 : |vecSum p 4 c 4| ≤ V4 := by
    refine v4.trans ?_
    rw [pow_zero, mul_one, hV4]
    gcongr
    · linarith
    · linarith
  have W3 : |vecSum p 4 c 3| ≤ V3 := by
    refine v3.trans ?_
    rw [pow_one, hV3]
    gcongr
    · linarith
    · linarith
    · linarith
  have W2 : |vecSum p 4 c 2| ≤ V2 := by
    refine v2.trans ?_
    rw [hV2]
    gcongr
    · linarith
    · linarith
    · linarith
    · linarith
  have W1 : |vecSum p 4 c 1| ≤ V1 := by
    refine v1.trans ?_
    rw [hV1]
    gcongr
    · linarith
    · linarith
    · linarith
    · linarith
  have hU4 : us p ^ 4 ≤ w ^ 4 := pow_le_pow_left₀ hU0 hUu 4
  have hU3 : us p ^ 3 ≤ w ^ 3 := pow_le_pow_left₀ hU0 hUu 3
  have hU2 : us p ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hU0 hUu 2
  have t0 : us p ^ 4 * |vecSum p 4 c 0| ≤ w ^ 4 * (|∑ m ∈ range 5, c m| + V1 + V2 + V3 + V4) :=
    mul_le_mul hU4 (by linarith) (abs_nonneg _) (by positivity)
  have t1 : us p ^ 4 * |vecSum p 4 c 1| ≤ w ^ 4 * V1 := mul_le_mul hU4 W1 (abs_nonneg _) (by positivity)
  have t2 : us p ^ 3 * |vecSum p 4 c 2| ≤ w ^ 3 * V2 := mul_le_mul hU3 W2 (abs_nonneg _) (by positivity)
  have t3 : us p ^ 2 * |vecSum p 4 c 3| ≤ w ^ 2 * V3 := mul_le_mul hU2 W3 (abs_nonneg _) (by positivity)
  have t4 : us p * |vecSum p 4 c 4| ≤ w * V4 := mul_le_mul hUu W4 (abs_nonneg _) hw0
  have hw4 : w ^ 4 = 2 ^ (-212 : ℤ) := by rw [hw, ← zpow_natCast, ← zpow_mul]; norm_num
  have hnum : w ^ 4 * (V1 + V2 + V3 + V4) + w ^ 4 * V1 + w ^ 3 * V2 + w ^ 2 * V3 + w * V4 ≤
      A * (2 ^ 202)⁻¹ := by
    have e : w ^ 4 * (V1 + V2 + V3 + V4) + w ^ 4 * V1 + w ^ 3 * V2 + w ^ 2 * V3 + w * V4 = A * ozRqd w K := by
      simp only [ozRqd]
      rw [hV1, hV2, hV3, hV4]
      ring
    rw [e, hw, hK]
    exact mul_le_mul_of_nonneg_left ozRqd_le hA.le
  rw [← hw4]
  calc |renErr p 4 c|
      ≤ w ^ 4 * (|∑ m ∈ range 5, c m| + V1 + V2 + V3 + V4) + (w ^ 4 * V1 + w ^ 3 * V2 + w ^ 2 * V3 + w * V4) :=
        hB.trans (add_le_add t0 (add_le_add (add_le_add (add_le_add t1 t2) t3) t4))
    _ = w ^ 4 * |∑ m ∈ range 5, c m| +
        (w ^ 4 * (V1 + V2 + V3 + V4) + w ^ 4 * V1 + w ^ 3 * V2 + w ^ 2 * V3 + w * V4) := by ring
    _ ≤ w ^ 4 * |∑ m ∈ range 5, c m| + A * (2 ^ 202)⁻¹ := add_le_add le_rfl hnum


/-- quad-double's pairs, largest first as the rounding takes them: `c_m = k_m 2^{-26 - 48 m}` with
`|k_m| ≤ 2^{47} + 2^{23}`, for digits of at most `2^{23}` -/
theorem ozPairs_qd (hp : p = 53) {dig : ℕ → ℝ} {D : ℕ → ℤ} (hd : ∀ n < 12, dig n = D n)
    (hD : ∀ n, 2 * |D n| ≤ 2 ^ 24) (m : ℕ) (hm : m ≤ 4) :
    ozPairC p 24 7 2 218 dig (4 - m) =
        ((D (2 + 2 * (4 - m) + 1) * 2 ^ 24 + D (2 + 2 * (4 - m)) : ℤ) : ℝ) * 2 ^ ((-26 : ℤ) - 48 * (m : ℤ)) ∧
      |D (2 + 2 * (4 - m) + 1) * 2 ^ 24 + D (2 + 2 * (4 - m))| ≤ 2 ^ 47 + 2 ^ 23 := by
  constructor
  · unfold ozPairC
    rw [hd (2 + 2 * (4 - m) + 1) (by omega), hd (2 + 2 * (4 - m)) (by omega),
      ozPair_exact p hp (W := 24) (by norm_num) (hD (2 + 2 * (4 - m))) (hD (2 + 2 * (4 - m) + 1))]
    congr 2
    omega
  · have h1 := hD (2 + 2 * (4 - m) + 1)
    have h0 := hD (2 + 2 * (4 - m))
    calc |D (2 + 2 * (4 - m) + 1) * 2 ^ 24 + D (2 + 2 * (4 - m))|
        ≤ |D (2 + 2 * (4 - m) + 1)| * 2 ^ 24 + |D (2 + 2 * (4 - m))| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 24)]
      _ ≤ 2 ^ 47 + 2 ^ 23 := by nlinarith

/-- the pairs taken largest first sum as the pairs -/
theorem ozPairs_rev (f : ℕ → ℝ) : ∑ m ∈ range 5, f (4 - m) = ∑ v ∈ range 5, f v := by
  simp [Finset.sum_range_succ]
  ring

/-- `2^{206}` against `2^{-219}(1 + 2^{-40}) D S`, from the guard's `T ≲ 2^{10} S` and `D T ≥ 2 c^2` -/
theorem ozR_qd_low : (2 : ℝ) ^ 206 * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) ≤
    2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) *
      (2 * (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) ^ 2 * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2)) := by
  norm_num

/-- the total: Proposition 52's `(13/4)(1 + 2^{-20}) 2^{-208}`, the rounding's `2^{-212}` of `|x| ≤ (1 + …) S`, and
`2^{-219}(1 + 2^{-40})` -/
theorem ozR_qd_tot : 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) +
      2 ^ (-212 : ℤ) * (1 + 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ)) + 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) ≤
    (6785 / 2048 : ℝ) * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) := by
  norm_num

/-- `(6785/2048)(1 + 2^{-20}) ≤ 2^{7/4}`: the total is under `2^{-206.25} S` -/
theorem ozR_qd_74 : (6785 / 2048 : ℝ) * (1 + 2 ^ (-20 : ℤ)) ≤ 2 ^ (7 / 4 : ℝ) := by
  have h4 : ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ (4 : ℕ) = 2 ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ (7 / 4 : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ (by positivity) h0 (by norm_num : (4 : ℕ) ≠ 0), h4]
  norm_num

/-- quad-double after the rounding to the format: under the guard, the pairs `c_m` of Proposition 52's `Xt 2^{-434}`
rounded by `renorm5` and scaled back give an entry of `L U` within `(6785/2048)(1 + 2^{-20}) 2^{-208} S` -/
theorem ozakiR_qd (hp : p = 53) {K : ℕ} (hK : K ≤ 32) {l u L U : ℕ → ℝ} {s s' Lm Um Xt : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hL : ∀ h < K, |s * l h - L h| ≤ 3 / 2) (hU : ∀ h < K, |s' * u h - U h| ≤ 3 / 2)
    (hLm : 2 ^ 217 * (1 - 2 ^ (-51 : ℤ)) ≤ s * Lm) (hUm : 2 ^ 217 * (1 - 2 ^ (-51 : ℤ)) ≤ s' * Um)
    (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    (hX : |Xt - ∑ h ∈ range K, L h * U h| ≤ ozDQD) {l0 u0 : ℕ → ℝ} {rmax cmax : ℝ}
    (hl : ∀ h < K, |l h| ≤ (1 + 2 ^ (-51 : ℤ)) * |l0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |l0 h| ≤ |l h|)
    (hu : ∀ h < K, |u h| ≤ (1 + 2 ^ (-51 : ℤ)) * |u0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |u0 h| ≤ |u h|)
    (hLm' : Lm ≤ (1 + 2 ^ (-51 : ℤ)) * rmax) (hUm' : Um ≤ (1 + 2 ^ (-51 : ℤ)) * cmax) (hr : 0 ≤ rmax)
    (hcm : 0 ≤ cmax)
    (hg : RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
      2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K)
    {c : ℕ → ℝ} {k : ℕ → ℤ}
    (hc : ∀ m ≤ 4, c m = (k m : ℝ) * 2 ^ ((-26 : ℤ) - 48 * (m : ℤ)) ∧ |k m| ≤ 2 ^ 47 + 2 ^ 23)
    (hcs : ∑ m ∈ range 5, c m = Xt * 2 ^ (-434 : ℤ)) :
    |(qdRenorm5 p c).sum * 2 ^ (434 : ℤ) / (s * s') - ∑ h ∈ range K, l h * u h| ≤
      6785 / 2048 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) * ∑ h ∈ range K, |l h * u h| := by
  have hpre := (ozaki_qd p hp hK hs hs' hL hU hLm hUm hLs hUs hX).2 hl hu hLm' hUm' hr hcm hg
  have hR := ozRound_qd p hp hc
  have hu53 : ExpansionBounds.u p = 2 ^ (-53 : ℤ) := by rw [ExpansionBounds.u, hp]
  have hgd := ozGuard p (by rw [hu53]; norm_num) (η := 2 ^ (-51 : ℤ)) (by positivity) (by norm_num) hl hu hLm'
    hUm' hr hcm hg
  rw [hu53] at hgd
  have hD : 0 < s * s' := mul_pos hs hs'
  have hc0 : (0 : ℝ) < 2 ^ 217 * (1 - 2 ^ (-51 : ℤ)) := by norm_num
  have hLm0 : 0 ≤ Lm := (mul_nonneg_iff_of_pos_left hs).1 (hc0.le.trans hLm)
  have hUm0 : 0 ≤ Um := (mul_nonneg_iff_of_pos_left hs').1 (hc0.le.trans hUm)
  have a1 := hUm.trans (mul_le_mul_of_nonneg_left hUs hs'.le)
  have a2 := hLm.trans (mul_le_mul_of_nonneg_left hLs hs.le)
  have b1 := mul_le_mul hLm a1 hc0.le (hc0.le.trans hLm)
  have b2 := mul_le_mul hUm a2 hc0.le (hc0.le.trans hUm)
  have hz : (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34 ≤ (1 - 2 ^ (-53 : ℤ)) ^ (K + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hy : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (K + 1) ≤ (1 + 2 ^ (-53 : ℤ)) ^ 33 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hsl : |∑ h ∈ range K, l h * u h| ≤ ∑ h ∈ range K, |l h * u h| := abs_sum_le_sum_abs _ _
  have hS0 : 0 ≤ ∑ h ∈ range K, |l h * u h| := sum_nonneg fun h _ => abs_nonneg _
  have hSu : 0 ≤ ∑ h ∈ range K, |u h| := sum_nonneg fun h _ => abs_nonneg _
  have hSl : 0 ≤ ∑ h ∈ range K, |l h| := sum_nonneg fun h _ => abs_nonneg _
  have hx : Xt = (∑ m ∈ range 5, c m) * 2 ^ (434 : ℤ) := by
    rw [hcs, mul_assoc, ← zpow_add₀ (by norm_num)]
    norm_num
  have h228 : (2 : ℝ) ^ ((-26 : ℤ) - 202) * 2 ^ (434 : ℤ) = 2 ^ 206 := by
    rw [← zpow_add₀ (by norm_num)]
    norm_num
  have hQ : (0 : ℝ) < 2 ^ (434 : ℤ) := by positivity
  generalize ∑ h ∈ range K, |l h * u h| = S at hpre hsl hS0 hgd ⊢
  generalize ∑ h ∈ range K, l h * u h = P at hpre hsl ⊢
  generalize ∑ h ∈ range K, |u h| = Su at hgd a1 b1 hSu
  generalize ∑ h ∈ range K, |l h| = Sl at hgd a2 b2 hSl
  generalize ∑ m ∈ range 5, c m = X at hR hx
  generalize (qdRenorm5 p c).sum = R at hR ⊢
  have hT0 : 0 ≤ Lm * Su + Um * Sl := by positivity
  -- the guard, for `K ≤ 32`: `Z E_1 T ≤ 2^{10} E_2 Y S`
  have g1 : (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2 * (Lm * Su + Um * Sl) ≤
      2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33 * S :=
    calc (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2 * (Lm * Su + Um * Sl)
        ≤ (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ (K + 2) * (1 - 2 ^ (-51 : ℤ)) ^ 2 * (Lm * Su + Um * Sl) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity)) hT0
      _ ≤ 2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ (K + 1) * S := hgd
      _ ≤ 2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33 * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) hS0
  -- `D T ≥ 2 c^2`
  have hDT : 2 * (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) ^ 2 ≤ s * s' * (Lm * Su + Um * Sl) := by
    have e2 : s * s' * (Lm * Su + Um * Sl) = s * Lm * (s' * Su) + s' * Um * (s * Sl) := by ring
    rw [e2, sq]
    linarith [b1, b2]
  -- `2^{206} / D ≤ 2^{-219}(1 + 2^{-40}) S`
  have hY0 : (0 : ℝ) < 2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33 := by positivity
  have hlow : (2 : ℝ) ^ 206 / (s * s') ≤ 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) * S := by
    rw [div_le_iff₀ hD]
    have h2 : (2 : ℝ) ^ 206 * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) ≤
        2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) * S * (s * s') *
          (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) :=
      calc (2 : ℝ) ^ 206 * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33)
          ≤ 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) *
            (2 * (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) ^ 2 * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2)) :=
            ozR_qd_low
        _ ≤ 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) *
            (s * s' * (Lm * Su + Um * Sl) * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2)) := by gcongr
        _ = 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) * (s * s') *
            ((1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2 * (Lm * Su + Um * Sl)) := by ring
        _ ≤ 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) * (s * s') *
            (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33 * S) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hY0
  -- `|Xt / D| ≤ (1 + t_{52}) S`
  have hXt : |Xt / (s * s')| ≤ S + 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) * S := by
    have := abs_sub_abs_le_abs_sub (Xt / (s * s')) P
    linarith
  have hq : |(X - R) * 2 ^ (434 : ℤ) / (s * s')| ≤ 2 ^ (-212 : ℤ) * |Xt / (s * s')| + 2 ^ 206 / (s * s') :=
    calc |(X - R) * 2 ^ (434 : ℤ) / (s * s')| = |X - R| * 2 ^ (434 : ℤ) / (s * s') := by
          rw [abs_div, abs_mul, abs_of_pos hQ, abs_of_pos hD]
      _ ≤ (2 ^ (-212 : ℤ) * |X| + 2 ^ ((-26 : ℤ) - 202)) * 2 ^ (434 : ℤ) / (s * s') := by gcongr
      _ = 2 ^ (-212 : ℤ) * (|X| * 2 ^ (434 : ℤ) / (s * s')) + 2 ^ ((-26 : ℤ) - 202) * 2 ^ (434 : ℤ) / (s * s') := by
          ring
      _ = 2 ^ (-212 : ℤ) * |Xt / (s * s')| + 2 ^ 206 / (s * s') := by
          rw [h228, hx, abs_div, abs_mul, abs_of_pos hQ, abs_of_pos hD]
  have e : R * 2 ^ (434 : ℤ) / (s * s') - P = (Xt / (s * s') - P) - (X - R) * 2 ^ (434 : ℤ) / (s * s') := by
    rw [hx]
    ring
  rw [e]
  have hv : (0 : ℝ) ≤ 2 ^ (-212 : ℤ) := by positivity
  calc |(Xt / (s * s') - P) - (X - R) * 2 ^ (434 : ℤ) / (s * s')|
      ≤ |Xt / (s * s') - P| + |(X - R) * 2 ^ (434 : ℤ) / (s * s')| := abs_sub _ _
    _ ≤ 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) * S + (2 ^ (-212 : ℤ) *
          (S + 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) * S) + 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) * S) :=
        add_le_add hpre (hq.trans (add_le_add (mul_le_mul_of_nonneg_left hXt hv) hlow))
    _ = (13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) +
          2 ^ (-212 : ℤ) * (1 + 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ)) +
          2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ))) * S := by ring
    _ ≤ 6785 / 2048 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) * S := mul_le_mul_of_nonneg_right ozR_qd_tot hS0

end ExpansionBounds
