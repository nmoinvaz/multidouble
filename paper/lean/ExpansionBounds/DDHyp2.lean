import ExpansionBounds.DDHyp
import ExpansionBounds.DDSpec
import ExpansionBounds.DWDivB

/-!
# `DD::sinh` within `9.83u²|sinh x|` and `DD::cosh` within `8.96u² cosh x`

multidouble's double-double hyperbolic functions at `p = 53`, with binary64's subnormals, for a double word `x` with
`|x_h| ≤ 745.2` (`ddSinh`, `ddCosh`, as in `DDHyp.lean`): every DWTimesDW2 is binary64's (`ddOpsB`), within
`e_P|xy| + 2^{-1070}` and within `e_P|xy|` where `|xy| ≥ 2^{-967}`, and so is the quotient `1/(4y)` (`DWDivB.lean`).

* The series. Horner's rule is that of `DDHorner.lean` at `z`, with `p_1` within `e_1`; then `w` is within
  `a²G + H` of `a²P(a²)` (`hyp_w_good`). For `sinh` no product is below `2^{-967}`, so `H = 0` and the error is
  relative down to `a_h = 2^{-53}`. The bounds divided by `1 + a²/8` and `1 + a²/2` are largest at the top of the
  range, where the kernel evaluates them (`sinh_consts`, `cosh_consts`).
* The branch through `e^a`. `2y` is within `5.465u² + 2^{-1072}` of `e^a` (`prop44_exp_both`), `q` within
  `15u² + 56u³` of `1/(4y)` up to `2^{-900}`, and `hyp_sub_real`, `hyp_add_real` and `hyp_far_real` give the bounds
  from `e^3 ≥ 20.08`, `e^2 ≥ 7.389` and `e^{80} ≥ 2^{108}`.

`ddSinh_ddB` and `ddCosh_ddB` are the theorems on the four double-word algorithms and the quotient, with no hypothesis
on them.
-/

namespace ExpansionBounds

open Finset

/-! ### The constants, over the rationals -/

/-- the coefficient `1/(2j + o)!` over `ℚ` -/
def hypCQ (o j : ℕ) : ℚ := 1 / ((2 * j + o).factorial : ℚ)

/-- the distance of the coefficient's double word from it -/
def hypPhi (o j : ℕ) : ℚ := dd2Phi (2 * j + o)

/-- `v_k`, Horner's exact sum at `z̄`, over `ℚ` -/
def hypVQ (o K : ℕ) (zb : ℚ) (k : ℕ) : ℚ := ∑ l ∈ range (K + 1 - k), hypCQ o (k + l) * zb ^ l

/-- the slope `V'` over `ℚ` -/
def hypDQ (o K : ℕ) (zb : ℚ) : ℚ := ∑ l ∈ range K, ((l : ℚ) + 1) * hypCQ o (1 + l) * zb ^ l

/-- Horner's bound `e_1` over `ℚ`, each MUL within `e_P|xy| + η_P` -/
def hypE1Q (o K : ℕ) (zb : ℚ) : ℚ := ddHornerBQ red8U zb dd2EtaP (hypPhi o) (hypVQ o K zb) K (K - 1)

/-- `e_P(v_1 + e_1) + e_1` -/
def hypSQ (o K : ℕ) (zb : ℚ) : ℚ := ePQ red8U * (hypVQ o K zb 1 + hypE1Q o K zb) + hypE1Q o K zb

/-- `G = (1 + e_P)(e_P(v_1 + e_1) + e_1) + V'e_P`: `w` is within `a²G` of `a²P(a²)` -/
def hypGQ (o K : ℕ) (zb : ℚ) : ℚ := (1 + ePQ red8U) * hypSQ o K zb + hypDQ o K zb * ePQ red8U

/-- what the slack `η_P` of each MUL adds to `w` -/
def hypHQ (o K : ℕ) (zb : ℚ) : ℚ := dd2EtaP * hypSQ o K zb + dd2EtaP + hypDQ o K zb * dd2EtaP

/-- `t^{d+1-m}/((d + 1)!(1 - t/(d + 2)))`, which times `A^m` bounds `E^tr_d` at `A ≤ t` -/
def hypTrQ (t : ℚ) (d m : ℕ) : ℚ := t ^ (d + 1 - m) / (((d + 1).factorial : ℚ) * (1 - t / (d + 2)))

/-- the top of `a` for the series of `sinh`, and of `z` -/
def sinhTop : ℚ := 3 / 2 * (1 + 1 / 2 ^ 50)

/-- the top of `z` for the series of `sinh` -/
def sinhZb : ℚ := 9 / 4 + 1 / 2 ^ 40

/-- the top of `a` for the series of `cosh` -/
def coshTop : ℚ := 1 + 1 / 2 ^ 50

/-- the top of `z` for the series of `cosh` -/
def coshZb : ℚ := 1 + 1 / 2 ^ 40

/-- `M`: the sum `a + a w` is within `a³M` of `sinh a`, for a series of `K` terms after the first -/
def sinhM (K : ℕ) : ℚ :=
  ePQ red8U * (hypVQ 1 K sinhZb 1 + hypGQ 1 K sinhZb) + hypGQ 1 K sinhZb + hypTrQ sinhTop (2 * K + 2) 3

/-- what the kernel checks for the series of `sinh` with `K` terms and the bound `c u²` -/
def SinhOk (K : ℕ) (c : ℚ) : Prop :=
  (1 + ePQ red8U) * sinhTop ^ 2 ≤ sinhZb ∧ hypE1Q 1 K sinhZb ≤ 1 / 100 ∧ 0 ≤ hypGQ 1 K sinhZb ∧
    hypGQ 1 K sinhZb ≤ 1 / 100 ∧ 0 ≤ sinhM K ∧ 0 ≤ c * red8U ^ 2 - eAQ red8U ∧
    (1 + eAQ red8U) * sinhM K * sinhTop ^ 2 ≤ (c * red8U ^ 2 - eAQ red8U) * (1 + sinhTop ^ 2 / 8)

instance (K : ℕ) (c : ℚ) : Decidable (SinhOk K c) := by
  unfold SinhOk
  infer_instance

/-- what the kernel checks for the series of `cosh` with `K` terms and the bound `c u²` -/
def CoshOk (K : ℕ) (c : ℚ) : Prop :=
  (1 + ePQ red8U) * coshTop ^ 2 + dd2EtaP ≤ coshZb ∧
    (1 + eFQ red8U) * hypHQ 0 K coshZb ≤ c * red8U ^ 2 - eFQ red8U ∧
    (1 + eFQ red8U) * (coshTop ^ 2 * (hypGQ 0 K coshZb + hypTrQ coshTop (2 * K + 1) 2) + hypHQ 0 K coshZb) ≤
      (c * red8U ^ 2 - eFQ red8U) * (1 + coshTop ^ 2 / 2)

instance (K : ℕ) (c : ℚ) : Decidable (CoshOk K c) := by
  unfold CoshOk
  infer_instance

set_option maxHeartbeats 4000000 in
/-- the series of `sinh`: 17 terms, within `9.83u²` -/
theorem sinh_consts : SinhOk 17 (983 / 100) := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- the series of `cosh`: 15 terms, within `8.96u²` -/
theorem cosh_consts : CoshOk 15 (896 / 100) := by decide +kernel

theorem cast_hypVQ (o K : ℕ) (zb : ℚ) (k : ℕ) : ((hypVQ o K zb k : ℚ) : ℝ) = hornerE (hypC o) (zb : ℝ) K k := by
  simp [hypVQ, hypCQ, hornerE, hypC, invF]

theorem cast_hypDQ (o K : ℕ) (zb : ℚ) : ((hypDQ o K zb : ℚ) : ℝ) = hypD (hypC o) (zb : ℝ) K := by
  simp [hypDQ, hypCQ, hypD, hypC, invF]

/-- `E^tr_d` at `A ≤ t` is at most `A^m` times `hypTrQ` -/
theorem eTr_le_top {A : ℝ} {t : ℚ} (hA : 0 ≤ A) (hAt : A ≤ (t : ℝ)) (d m : ℕ) (hm : m ≤ d + 1)
    (ht : (t : ℝ) < d + 2) : eTr A d ≤ A ^ m * ((hypTrQ t d m : ℚ) : ℝ) := by
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hf : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : 0 < 1 - (t : ℝ) / (d + 2) := by rw [sub_pos, div_lt_one hd]; exact ht
  have h2 : 1 - (t : ℝ) / (d + 2) ≤ 1 - A / (d + 2) := by
    have := div_le_div_of_nonneg_right hAt hd.le
    linarith
  have h3 : A ^ (d + 1) = A ^ m * A ^ (d + 1 - m) := by rw [← pow_add]; congr 1; omega
  have h4 : A ^ (d + 1 - m) ≤ (t : ℝ) ^ (d + 1 - m) := pow_le_pow_left₀ hA hAt _
  unfold eTr hypTrQ
  push_cast
  rw [h3, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA _)
  exact div_le_div₀ (pow_nonneg (hA.trans hAt) _) h4 (mul_pos hf h1) (mul_le_mul_of_nonneg_left h2 hf.le)

variable (p : ℤ)

variable {T : ℝ}

/-- `p_1` of the series: Horner's rule on the double words of `1/(2j + o)!`, `j = K, …, 1`, with `z = MUL(a, a)` -/
noncomputable def hypP1 (O : DWOps) (o K : ℕ) (a : ℝ × ℝ) : ℝ × ℝ :=
  ddHornerP O (O.mul (O.mul a a)) (fun j => dd2F (2 * j + o)) K (K - 1)

/-- `w = MUL(z, p_1)` -/
noncomputable def hypW (O : DWOps) (o K : ℕ) (a : ℝ × ℝ) : ℝ × ℝ := O.mul (O.mul a a) (hypP1 O o K a)

variable [Prec_gt_0 p]

omit [Prec_gt_0 p] in
/-- the kernel's `u` is `2^{-53}` -/
theorem red8U_eq (hp : p = 53) : ((red8U : ℚ) : ℝ) = u p := by
  unfold red8U
  exact u_53_rat p hp

omit [Prec_gt_0 p] in
/-- `u = 2^{-53}` as a fraction -/
theorem u_eq (hp : p = 53) : u p = 1 / 9007199254740992 := by
  unfold u
  rw [hp]
  norm_num

/-- a double word with `a_h ≥ 0` has its value between `(1 - u)a_h` and `(1 + u)a_h` -/
theorem DW.val_bounds {a : ℝ × ℝ} (ha : DW p a) (h0 : 0 ≤ a.1) :
    (1 - u p) * a.1 ≤ dwVal a ∧ dwVal a ≤ (1 + u p) * a.1 := by
  have h := (DW.parts p ha).1
  rw [abs_of_nonneg h0] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold dwVal
  constructor <;> linarith

/-- the errors of `p_1` and `w`, for `z` within `e_P a² + ζ` of `a²` and `w` within `e_P|z p_1| + ω` of `z p_1` -/
theorem hyp_w_good (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) T) (o K : ℕ) (hK : 1 ≤ K)
    {a : ℝ × ℝ} (ha : DW p a) {zb : ℚ} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hz : |dwVal (O.mul a a) - dwVal a ^ 2| ≤ eP p * dwVal a ^ 2 + ζ)
    (hzb : (1 + eP p) * dwVal a ^ 2 + ζ ≤ (zb : ℝ)) :
    DW p (hypP1 O o K a) ∧
      |dwVal (hypP1 O o K a) - hornerE (hypC o) (dwVal (O.mul a a)) K 1| ≤ ((hypE1Q o K zb : ℚ) : ℝ) ∧
      ∀ ω, |dwVal (hypW O o K a) - dwVal (O.mul a a) * dwVal (hypP1 O o K a)| ≤
          eP p * |dwVal (O.mul a a) * dwVal (hypP1 O o K a)| + ω →
        |dwVal (hypW O o K a) - dwVal a ^ 2 * hornerE (hypC o) (dwVal a ^ 2) K 1| ≤
          dwVal a ^ 2 * ((hypGQ o K zb : ℚ) : ℝ) +
            (ζ * ((hypSQ o K zb : ℚ) : ℝ) + ω + ((hypDQ o K zb : ℚ) : ℝ) * ζ) := by
  have hu := red8U_eq p hp
  have h4u : 4 * u p < 1 := by rw [u_eq p hp]; norm_num
  have heP := eP_nonneg p
  have hC := hypC_nonneg o
  obtain ⟨X, hX⟩ : ∃ X, X = dwVal a ^ 2 := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = O.mul a a := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = dwVal z := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hzdw : DW p z := hzd ▸ hO.mul_dw a a ha ha
  rw [← hX] at hz hzb
  rw [← hzd, ← hZ] at hz
  have hePX : 0 ≤ eP p * X := mul_nonneg heP hX0
  have hXb : |X| ≤ (zb : ℝ) := by rw [abs_of_nonneg hX0]; linarith
  have hZb : |Z| ≤ (zb : ℝ) := by
    have := abs_sub_abs_le_abs_sub Z X
    rw [abs_of_nonneg hX0] at this
    linarith
  have hzb0 : (0 : ℝ) ≤ (zb : ℝ) := (abs_nonneg _).trans hXb
  -- Horner's rule at `z`
  have hφ : ∀ k, |dwVal (dd2F (2 * k + o)) - hypC o k| ≤ ((hypPhi o k : ℚ) : ℝ) := fun k => by
    unfold hypPhi dd2Phi dd2F dwVal hypC invF
    push_cast
    exact le_rfl
  have hM : ∀ b, DW p b → True →
      DW p (O.mul z b) ∧ |dwVal (O.mul z b) - Z * dwVal b| ≤ eP p * |Z * dwVal b| + ((dd2EtaP : ℚ) : ℝ) :=
    fun b hb _ => ⟨hO.mul_dw z b hzdw hb, by rw [hZ]; exact hO.mul_err z b hzdw hb⟩
  obtain ⟨q1, q2⟩ := dd_horner_step p hO h4u hZb hM (fun j => dd2F (2 * j + o)) (fun j => dd2F_dw p hp _) (hypC o)
    (fun j => ((hypPhi o j : ℚ) : ℝ)) (hornerE (hypC o) (zb : ℝ) K) hφ K 1
    (fun k _ _ => hyp_hornerE_le hC hZb K k) (K - 1) le_rfl (fun _ _ => trivial)
  rw [show K - (K - 1) = 1 by omega] at q1
  have hP1 : ddHornerP O (O.mul z) (fun j => dd2F (2 * j + o)) K (K - 1) = hypP1 O o K a := by
    unfold hypP1
    rw [hzd]
  rw [hP1] at q1 q2
  have hE1 : ((hypE1Q o K zb : ℚ) : ℝ) = ddHornerB p (zb : ℝ) ((dd2EtaP : ℚ) : ℝ)
      (fun j => ((hypPhi o j : ℚ) : ℝ)) (hornerE (hypC o) (zb : ℝ) K) K (K - 1) := by
    unfold hypE1Q
    rw [cast_ddHornerBQ p hu, funext fun k => cast_hypVQ o K zb k]
  rw [← hE1] at q1
  rw [← hzd, ← hZ, ← hX]
  refine ⟨q2, q1, fun ω hω => ?_⟩
  have h := hyp_w_real hX0 heP (hypD_nonneg hC hzb0 K) hz q1 (hyp_hornerE_le hC hZb K 1) (hyp_slope hC hZb hXb K) hω
  refine h.trans_eq ?_
  unfold hypGQ hypSQ
  push_cast
  rw [cast_ePQ p hu, cast_hypVQ, cast_hypDQ]

/-- `2^{-967}`, above which DWTimesDW2 keeps its relative bound, is far below the products of the series of `sinh` -/
theorem floor_le : ((dd2Floor : ℚ) : ℝ) ≤ 1 / 2 ^ 200 := by
  unfold dd2Floor
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- the series of `sinh`: for `2^{-53} ≤ a_h < 3/2`, `ADD(a, MUL(a, w))` is within `9.83u² sinh a` -/
theorem ddSinh_series (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) ((dd2Floor : ℚ) : ℝ))
    {a : ℝ × ℝ} (ha : DW p a) (h0 : (2 : ℝ) ^ (-53 : ℤ) ≤ a.1) (h1 : a.1 < 3 / 2) :
    |dwVal (O.add a (O.mul a (hypW O 1 17 a))) - Real.sinh (dwVal a)| ≤
      983 / 100 * u p ^ 2 * Real.sinh (dwVal a) := by
  have hu := red8U_eq p hp
  have huv := u_eq p hp
  have heP := eP_nonneg p
  have heA := eA_nonneg p (by rw [huv]; norm_num : 4 * u p < 1)
  have hfl := floor_le
  have hC := hypC_nonneg 1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := sinh_consts
  have h0' : (0 : ℝ) < a.1 := lt_of_lt_of_le (by positivity) h0
  obtain ⟨v1, v2⟩ := ha.val_bounds p h0'.le
  obtain ⟨A, hA⟩ : ∃ A, A = dwVal a := ⟨_, rfl⟩
  rw [← hA] at v1 v2 ⊢
  -- `2^{-54} ≤ A ≤ 3/2 (1 + 2^{-50})`
  have hA1 : 1 / 2 ^ 54 ≤ A := by
    have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [e] at h0
    rw [huv] at v1
    linarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hAt : A ≤ ((sinhTop : ℚ) : ℝ) := by
    unfold sinhTop
    push_cast
    rw [huv] at v2
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = A ^ 2 := ⟨_, rfl⟩
  have hX1 : (1 / 2 ^ 54) ^ 2 ≤ X := by rw [hX]; exact pow_le_pow_left₀ (by positivity) hA1 2
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have hXt : X ≤ ((sinhTop : ℚ) : ℝ) ^ 2 := by rw [hX]; exact pow_le_pow_left₀ hA0.le hAt 2
  have hePs : eP p ≤ 1 / 100 := by unfold eP; rw [huv]; norm_num
  -- `z`
  have hz : |dwVal (O.mul a a) - X| ≤ eP p * X + 0 := by
    have e : dwVal a * dwVal a = X := by rw [hX, ← hA]; ring
    have h := hO.mul_err_big a a ha ha (by
      rw [e, abs_of_pos hX0]
      exact hfl.trans (le_trans (by norm_num) hX1))
    rwa [e, abs_of_pos hX0, ← add_zero (eP p * X)] at h
  have hzb : (1 + eP p) * X + 0 ≤ ((sinhZb : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr c1
    push_cast at h
    rw [cast_ePQ p hu] at h
    rw [add_zero]
    exact (mul_le_mul_of_nonneg_left hXt (by linarith)).trans h
  have hX' : X = dwVal a ^ 2 := by rw [hX, hA]
  rw [hX'] at hz hzb
  obtain ⟨g1, g2, g3⟩ := hyp_w_good p hp hO 1 17 (by norm_num) ha le_rfl hz hzb
  rw [← hX'] at hz hzb g3
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = dwVal (O.mul a a) := ⟨_, rfl⟩
  obtain ⟨P1, hP1⟩ : ∃ P1, P1 = dwVal (hypP1 O 1 17 a) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = hypW O 1 17 a := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = dwVal w := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ PX, PX = hornerE (hypC 1) X 17 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ((hypGQ 1 17 sinhZb : ℚ) : ℝ) := ⟨_, rfl⟩
  have hzdw : DW p (O.mul a a) := hO.mul_dw a a ha ha
  have hwdw : DW p w := hw ▸ hO.mul_dw _ _ hzdw g1
  rw [← hZ] at hz g2 g3
  rw [← hP1] at g2 g3
  rw [← hw, ← hW, ← hPX, ← hG] at g3
  have hC1 : hypC 1 1 = 1 / 6 := by
    unfold hypC invF
    norm_num [Nat.factorial]
  have hZ1 : X / 2 ≤ Z := by
    have h := (abs_le.mp hz).1
    have h' : eP p * X ≤ 1 / 100 * X := mul_le_mul_of_nonneg_right hePs hX0.le
    linarith
  have hZ0 : 0 < Z := by linarith
  have hP17 : 1 / 7 ≤ P1 := by
    have h := hyp_hornerE_ge hC hZ0.le (by norm_num : 1 ≤ 17)
    rw [hC1] at h
    have h' : ((hypE1Q 1 17 sinhZb : ℚ) : ℝ) ≤ 1 / 100 := by
      have := (Rat.cast_le (K := ℝ)).mpr c2
      push_cast at this
      exact this
    have h2 := (abs_le.mp g2).1
    linarith
  -- `w`, with `z p_1 ≥ 2^{-967}`
  have hZP : (1 / 2 ^ 54) ^ 2 / 14 ≤ Z * P1 := by
    calc (1 / 2 ^ 54 : ℝ) ^ 2 / 14 ≤ X / 2 * (1 / 7) := by linarith
      _ ≤ Z * P1 := mul_le_mul hZ1 hP17 (by norm_num) hZ0.le
  have hwe : |W - Z * P1| ≤ eP p * |Z * P1| + 0 := by
    have h := hO.mul_err_big (O.mul a a) (hypP1 O 1 17 a) hzdw g1 (by
      rw [← hZ, ← hP1]
      exact (hfl.trans (le_trans (by norm_num) hZP)).trans (le_abs_self _))
    rw [← hZ, ← hP1] at h
    rw [add_zero, hW, hw]
    exact h
  have hwX := g3 0 hwe
  rw [zero_mul, mul_zero, add_zero, add_zero, add_zero] at hwX
  have hG0 : 0 ≤ G := by rw [hG]; exact_mod_cast c3
  have hG1 : G ≤ 1 / 100 := by
    have := (Rat.cast_le (K := ℝ)).mpr c4
    push_cast at this
    rw [hG]
    exact this
  have hPX1 : 1 / 6 ≤ PX := by rw [hPX, ← hC1]; exact hyp_hornerE_ge hC hX0.le (by norm_num)
  have hXG : X * G ≤ X * (1 / 100) := mul_le_mul_of_nonneg_left hG1 hX0.le
  have hXP : X * (1 / 6) ≤ X * PX := mul_le_mul_of_nonneg_left hPX1 hX0.le
  have hW1 : X / 7 ≤ W := by linarith [(abs_le.mp hwX).1]
  have hW0 : 0 < W := by linarith
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = ((hypVQ 1 17 sinhZb 1 : ℚ) : ℝ) := ⟨_, rfl⟩
  have hPXV : PX ≤ V1 := by
    rw [hPX, hV1, cast_hypVQ]
    refine (le_abs_self _).trans (hyp_hornerE_le hC ?_ 17 1)
    rw [abs_of_pos hX0]
    linarith [mul_nonneg heP hX0.le]
  have hW2 : W ≤ X * (V1 + G) := by
    have := mul_le_mul_of_nonneg_left hPXV hX0.le
    linarith [(abs_le.mp hwX).2]
  -- `v = MUL(a, w)` and `y = ADD(a, v)`
  obtain ⟨v, hv⟩ : ∃ v, v = O.mul a w := ⟨_, rfl⟩
  have hvdw : DW p v := hv ▸ hO.mul_dw a w ha hwdw
  have hAW0 : 0 < A * W := mul_pos hA0 hW0
  have hAWl : 1 / 2 ^ 54 * ((1 / 2 ^ 54) ^ 2 / 7) ≤ A * W :=
    mul_le_mul hA1 (by linarith) (by positivity) hA0.le
  have hve : |dwVal v - A * W| ≤ eP p * (A * W) := by
    have h := hO.mul_err_big a w ha hwdw (by
      rw [← hA, ← hW]
      exact (hfl.trans (le_trans (by norm_num) hAWl)).trans (le_abs_self _))
    rw [← hA, ← hW, abs_of_pos hAW0] at h
    rw [hv]
    exact h
  have hye := hO.add_err a v ha hvdw
  rw [← hA] at hye
  rw [← hw, ← hv]
  obtain ⟨y, hy⟩ : ∃ y, y = dwVal (O.add a v) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = dwVal v := ⟨_, rfl⟩
  rw [← hy, ← hV] at hye
  rw [← hV] at hve
  rw [← hy]
  -- the truncated series
  obtain ⟨tr, htr⟩ : ∃ tr : ℝ, tr = ((hypTrQ sinhTop (2 * 17 + 2) 3 : ℚ) : ℝ) := ⟨_, rfl⟩
  have hser : |A * (1 + X * PX) - Real.sinh A| ≤ A ^ 3 * tr := by
    have hA2 : A ≤ 2 := by
      rw [huv] at v2
      linarith
    have h := sinh_series hA0.le 17 (by push_cast; linarith)
    rw [← hX, ← hPX] at h
    refine h.trans ?_
    rw [htr]
    refine eTr_le_top hA0.le hAt _ 3 (by norm_num) ?_
    unfold sinhTop
    push_cast
    norm_num
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((sinhM 17 : ℚ) : ℝ) := ⟨_, rfl⟩
  have hMe : M = eP p * (V1 + G) + G + tr := by
    rw [hM, hV1, hG, htr]
    unfold sinhM
    push_cast
    rw [cast_ePQ p hu]
  have hA3 : A ^ 3 = A * X := by rw [hX]; ring
  have hsum : |A + V - Real.sinh A| ≤ A * X * M := by
    have e1 : eP p * (A * W) ≤ eP p * (A * (X * (V1 + G))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2 hA0.le) heP
    have e2 : |A * (W - X * PX)| ≤ A * (X * G) := by
      rw [abs_mul, abs_of_pos hA0]
      exact mul_le_mul_of_nonneg_left hwX hA0.le
    calc |A + V - Real.sinh A| = |(V - A * W) + A * (W - X * PX) + (A * (1 + X * PX) - Real.sinh A)| := by ring_nf
      _ ≤ |V - A * W| + |A * (W - X * PX)| + |A * (1 + X * PX) - Real.sinh A| := abs_add_three _ _ _
      _ ≤ eP p * (A * (X * (V1 + G))) + A * (X * G) + A ^ 3 * tr :=
          add_le_add (add_le_add (hve.trans e1) e2) hser
      _ = A * X * M := by rw [hMe, hA3]; ring
  have hsh := le_sinh_cube hA0.le
  have hsh0 : 0 < Real.sinh A := lt_of_lt_of_le hA0 (le_sinh hA0.le)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sinh A := ⟨_, rfl⟩
  rw [← hs] at hsum hsh hsh0 ⊢
  rw [← hX] at hsh
  have hAV : |A + V| ≤ s + A * X * M := by
    have := abs_sub_abs_le_abs_sub (A + V) s
    rw [abs_of_pos hsh0] at this
    linarith
  -- `(1 + e_A)M X ≤ c(1 + X/8)` from its value at the top
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 983 / 100 * u p ^ 2 - eA p := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    have h := (Rat.cast_le (K := ℝ)).mpr c6
    push_cast at h
    rw [cast_eAQ p hu, hu] at h
    rw [hc]
    exact h
  have htop : (1 + eA p) * M * X + 0 ≤ c / 8 * X + c := by
    refine linear_between hX0.le hXt hc0 ?_
    have h := (Rat.cast_le (K := ℝ)).mpr c7
    push_cast at h
    rw [cast_eAQ p hu, hu, ← hM, ← hc] at h
    linarith
  have hfin : (1 + eA p) * (A * X * M) ≤ c * s := by
    calc (1 + eA p) * (A * X * M) = A * ((1 + eA p) * M * X + 0) := by ring
      _ ≤ A * (c / 8 * X + c) := mul_le_mul_of_nonneg_left htop hA0.le
      _ = c * (A * (1 + X / 8)) := by ring
      _ ≤ c * s := mul_le_mul_of_nonneg_left hsh hc0
  calc |y - s| = |(y - (A + V)) + (A + V - s)| := by ring_nf
    _ ≤ |y - (A + V)| + |A + V - s| := abs_add_le _ _
    _ ≤ eA p * (s + A * X * M) + A * X * M :=
        add_le_add (hye.trans (mul_le_mul_of_nonneg_left hAV heA)) hsum
    _ = eA p * s + (1 + eA p) * (A * X * M) := by ring
    _ ≤ eA p * s + c * s := by linarith
    _ = 983 / 100 * u p ^ 2 * s := by rw [hc]; ring

/-- the series of `cosh`: for `0 ≤ a_h < 1`, `DWPlusFP(w, 1)` is within `8.96u² cosh a` -/
theorem ddCosh_series (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) T) {a : ℝ × ℝ} (ha : DW p a)
    (h0 : 0 ≤ a.1) (h1 : a.1 < 1) :
    |dwVal (O.addF (hypW O 0 15 a) 1) - Real.cosh (dwVal a)| ≤ 896 / 100 * u p ^ 2 * Real.cosh (dwVal a) := by
  have hu := red8U_eq p hp
  have huv := u_eq p hp
  have heP := eP_nonneg p
  have heF := eF_nonneg p
  obtain ⟨c1, c2, c3⟩ := cosh_consts
  obtain ⟨v1, v2⟩ := ha.val_bounds p h0
  obtain ⟨A, hA⟩ : ∃ A, A = dwVal a := ⟨_, rfl⟩
  rw [← hA] at v1 v2 ⊢
  have hA0 : 0 ≤ A := (mul_nonneg (by rw [huv]; norm_num) h0).trans v1
  have hAt : A ≤ ((coshTop : ℚ) : ℝ) := by
    unfold coshTop
    push_cast
    rw [huv] at v2
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = A ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXt : X ≤ ((coshTop : ℚ) : ℝ) ^ 2 := by rw [hX]; exact pow_le_pow_left₀ hA0 hAt 2
  obtain ⟨ηP, hη⟩ : ∃ ηP : ℝ, ηP = ((dd2EtaP : ℚ) : ℝ) := ⟨_, rfl⟩
  have hη0 : 0 ≤ ηP := hη ▸ dd2EtaP_nonneg
  have hX' : X = dwVal a ^ 2 := by rw [hX, hA]
  have hz : |dwVal (O.mul a a) - dwVal a ^ 2| ≤ eP p * dwVal a ^ 2 + ηP := by
    have h := hO.mul_err a a ha ha
    rwa [← sq, abs_of_nonneg (sq_nonneg (dwVal a)), ← hη] at h
  have hzb : (1 + eP p) * dwVal a ^ 2 + ηP ≤ ((coshZb : ℚ) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr c1
    push_cast at h
    rw [cast_ePQ p hu, ← hη] at h
    rw [← hX']
    exact (add_le_add (mul_le_mul_of_nonneg_left hXt (by linarith)) le_rfl).trans h
  obtain ⟨g1, -, g3⟩ := hyp_w_good p hp hO 0 15 (by norm_num) ha hη0 hz hzb
  have hzdw : DW p (O.mul a a) := hO.mul_dw a a ha ha
  have hwX := g3 ηP (by rw [hη]; exact hO.mul_err _ _ hzdw g1)
  have hwdw : DW p (hypW O 0 15 a) := hO.mul_dw _ _ hzdw g1
  have hye := hO.addF_err _ 1 hwdw (F_one p)
  obtain ⟨W, hW⟩ : ∃ W, W = dwVal (hypW O 0 15 a) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = dwVal (O.addF (hypW O 0 15 a) 1) := ⟨_, rfl⟩
  obtain ⟨PX, hPX⟩ : ∃ PX, PX = hornerE (hypC 0) X 15 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ((hypGQ 0 15 coshZb : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((hypHQ 0 15 coshZb : ℚ) : ℝ) := ⟨_, rfl⟩
  have hHe : ηP * ((hypSQ 0 15 coshZb : ℚ) : ℝ) + ηP + ((hypDQ 0 15 coshZb : ℚ) : ℝ) * ηP = H := by
    rw [hH, hη]
    unfold hypHQ
    push_cast
    ring
  rw [← hX', ← hW, ← hPX, ← hG, hHe] at hwX
  rw [← hW, ← hy] at hye
  rw [← hy]
  obtain ⟨tr, htr⟩ : ∃ tr : ℝ, tr = ((hypTrQ coshTop (2 * 15 + 1) 2 : ℚ) : ℝ) := ⟨_, rfl⟩
  have hser : |1 + X * PX - Real.cosh A| ≤ X * tr := by
    have hA2 : A ≤ 2 := by
      rw [huv] at v2
      linarith
    have h := cosh_series hA0 15 (by push_cast; linarith)
    rw [← hX, ← hPX] at h
    refine h.trans ?_
    rw [htr, hX]
    refine eTr_le_top hA0 hAt _ 2 (by norm_num) ?_
    unfold coshTop
    push_cast
    norm_num
  have hsum : |W + 1 - Real.cosh A| ≤ X * (G + tr) + H := by
    calc |W + 1 - Real.cosh A| = |(W - X * PX) + (1 + X * PX - Real.cosh A)| := by ring_nf
      _ ≤ |W - X * PX| + |1 + X * PX - Real.cosh A| := abs_add_le _ _
      _ ≤ X * G + H + X * tr := add_le_add hwX hser
      _ = _ := by ring
  have hch := le_cosh hA0
  rw [← hX] at hch
  obtain ⟨s, hs⟩ : ∃ s, s = Real.cosh A := ⟨_, rfl⟩
  rw [← hs] at hsum hch ⊢
  have hs0 : 0 < s := by linarith
  have hWb : |W + 1| ≤ s + (X * (G + tr) + H) := by
    have := abs_sub_abs_le_abs_sub (W + 1) s
    rw [abs_of_pos hs0] at this
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 896 / 100 * u p ^ 2 - eF p := ⟨_, rfl⟩
  have k2 := (Rat.cast_le (K := ℝ)).mpr c2
  have k3 := (Rat.cast_le (K := ℝ)).mpr c3
  push_cast at k2 k3
  rw [cast_eFQ p hu, hu, ← hH, ← hc] at k2
  rw [cast_eFQ p hu, hu, ← hH, ← hG, ← hc] at k3
  have htr' : ((hypTrQ coshTop (2 * 15 + 1) 2 : ℚ) : ℝ) = tr := htr.symm
  rw [htr'] at k3
  have hc0 : 0 ≤ c := by rw [hc]; unfold eF; rw [huv]; norm_num
  have htop : (1 + eF p) * (G + tr) * X + (1 + eF p) * H ≤ c / 2 * X + c :=
    linear_between hX0 hXt k2 (by linarith)
  calc |y - s| = |(y - (W + 1)) + (W + 1 - s)| := by ring_nf
    _ ≤ |y - (W + 1)| + |W + 1 - s| := abs_add_le _ _
    _ ≤ eF p * (s + (X * (G + tr) + H)) + (X * (G + tr) + H) :=
        add_le_add (hye.trans (mul_le_mul_of_nonneg_left hWb heF)) hsum
    _ = eF p * s + ((1 + eF p) * (G + tr) * X + (1 + eF p) * H) := by ring
    _ ≤ eF p * s + c * (1 + X / 2) := by linarith
    _ ≤ eF p * s + c * s := by linarith [mul_le_mul_of_nonneg_left hch hc0]
    _ = 896 / 100 * u p ^ 2 * s := by rw [hc]; ring

/-! ### The branch through `e^a` -/

/-- `y ≈ e^a/2`: `DWPlusFP(t, 1)` of `DD::exp`'s steps, scaled by `2^{k-1}` -/
noncomputable def hypY (O : DWOps) (S : ℝ → ℝ) (e : ℤ) (a : ℝ × ℝ) : ℝ × ℝ :=
  dwScale (expK p a.1 - 1) (O.addF (ddExpT O (fun v => (S v.1, S v.2)) e (dd2R p O a) dd2F (ddDeg e)) 1)

/-- `q ≈ 1/(4y)`: DWDivDW2 in binary64 -/
noncomputable def hypQ (y : ℝ × ℝ) : ℝ × ℝ := dwDivDW2B p (-1074) (1 / 4) 0 y.1 y.2

/-- `e` is the exponent of step (2)'s `U` of `DD::exp` on `a` -/
def ExpSel (O : DWOps) (a : ℝ × ℝ) (e : ℤ) : Prop :=
  ((2 : ℝ) ^ e ≤ dd2U p (dd2R p O a) ∧ dd2U p (dd2R p O a) < (2 : ℝ) ^ (e + 1)) ∨
    (dd2U p (dd2R p O a) < (2 : ℝ) ^ (-1022 : ℤ) ∧ e = -1023)

/-- `y` is a double word and `2y` within `5.465u² + 2^{-1072}` of `e^a`, relatively, for `a ≥ 0` -/
theorem hypY_good (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) T) (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    {a : ℝ × ℝ} (ha : DW p a) (ha0 : |a.1| ≤ 7452 / 10) (hA : 0 ≤ dwVal a) (e : ℤ) (hsel : ExpSel p O a e) :
    DW p (hypY p O S e a) ∧ |2 * dwVal (hypY p O S e a) - Real.exp (dwVal a)| ≤
      (5465 / 1000 * u p ^ 2 + (2 : ℝ) ^ (-1072 : ℤ)) * Real.exp (dwVal a) := by
  obtain ⟨ht, hb⟩ := prop44_exp_both p hp hO S hS a ha ha0 (expK p a.1) 0 (add_zero _) le_rfl e hsel
  have hy := hO.addF_dw _ 1 ht (F_one p)
  unfold hypY
  obtain ⟨y, hyd⟩ : ∃ y, y = O.addF (ddExpT O (fun v => (S v.1, S v.2)) e (dd2R p O a) dd2F (ddDeg e)) 1 :=
    ⟨_, rfl⟩
  rw [← hyd] at hy hb ⊢
  refine ⟨DW.dwScale p hy _, ?_⟩
  -- a scaling moves a part by at most `2^{-1075}`
  have hS1 : ∀ v, |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ) := fun v => by
    rcases hS v with h | ⟨-, -, h⟩
    · rw [h, sub_self, abs_zero]
      positivity
    · exact h
  have hS2 : ∀ v, |S ((2 : ℝ) ^ (0 : ℤ) * S v) - v| ≤ 2 * (2 : ℝ) ^ (-1075 : ℤ) := fun v => by
    rw [zpow_zero, one_mul]
    calc |S (S v) - v| = |(S (S v) - S v) + (S v - v)| := by ring_nf
      _ ≤ |S (S v) - S v| + |S v - v| := abs_add_le _ _
      _ ≤ (2 : ℝ) ^ (-1075 : ℤ) + (2 : ℝ) ^ (-1075 : ℤ) := add_le_add (hS1 _) (hS1 _)
      _ = 2 * (2 : ℝ) ^ (-1075 : ℤ) := (two_mul _).symm
  have h1 := hS2 ((2 : ℝ) ^ expK p a.1 * y.1)
  have h2 := hS2 ((2 : ℝ) ^ expK p a.1 * y.2)
  have hv : 2 * dwVal (dwScale (expK p a.1 - 1) y) = (2 : ℝ) ^ expK p a.1 * y.1 + (2 : ℝ) ^ expK p a.1 * y.2 := by
    have e2 : (2 : ℝ) ^ expK p a.1 = 2 * (2 : ℝ) ^ (expK p a.1 - 1) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (expK p a.1 - 1) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (expK p a.1 - 1) by
        rw [zpow_one], ← zpow_add₀ two_ne_zero]
      congr 1
      ring
    rw [dwVal_dwScale, e2]
    unfold dwVal
    ring
  have hE : 1 ≤ Real.exp (dwVal a) := Real.one_le_exp hA
  have e73 : (2 : ℝ) ^ (-1073 : ℤ) = 4 * (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [show (-1073 : ℤ) = 2 + -1075 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have e72 : (2 : ℝ) ^ (-1072 : ℤ) = 8 * (2 : ℝ) ^ (-1075 : ℤ) := by
    rw [show (-1072 : ℤ) = 3 + -1075 by norm_num, zpow_add₀ two_ne_zero]
    norm_num
  have h8 : 8 * (2 : ℝ) ^ (-1075 : ℤ) ≤ 8 * (2 : ℝ) ^ (-1075 : ℤ) * Real.exp (dwVal a) :=
    le_mul_of_one_le_right (by positivity) hE
  rw [e73] at hb
  rw [hv, e72]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (2 : ℝ) ^ (-1075 : ℤ) := ⟨_, rfl⟩
  rw [← hτ] at h1 h2 hb h8 ⊢
  generalize S ((2 : ℝ) ^ (0 : ℤ) * S ((2 : ℝ) ^ expK p a.1 * y.1)) = s1 at h1 hb
  generalize S ((2 : ℝ) ^ (0 : ℤ) * S ((2 : ℝ) ^ expK p a.1 * y.2)) = s2 at h2 hb
  generalize (2 : ℝ) ^ expK p a.1 * y.1 = m1 at h1 ⊢
  generalize (2 : ℝ) ^ expK p a.1 * y.2 = m2 at h2 ⊢
  generalize Real.exp (dwVal a) = E at hb h8 ⊢
  rw [abs_le] at h1 h2 hb ⊢
  obtain ⟨h3, h4⟩ := h1
  obtain ⟨h5, h6⟩ := h2
  obtain ⟨h7, h9⟩ := hb
  constructor <;> linarith

omit [Prec_gt_0 p] in
/-- the constants of the branch at `p = 53` -/
theorem hypConst (hp : p = 53) :
    HypConst (u p ^ 2) (5465 / 1000 * u p ^ 2 + (2 : ℝ) ^ (-1072 : ℤ)) (15 * u p ^ 2 + 56 * u p ^ 3)
      ((2 : ℝ) ^ (-900 : ℤ)) (eA p) := by
  have hu := u_eq p hp
  have h1 : (2 : ℝ) ^ (-1072 : ℤ) ≤ (2 : ℝ) ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-900 : ℤ) ≤ (2 : ℝ) ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (-200 : ℤ) ≤ 1 / 100000 * u p ^ 2 := by rw [hu]; norm_num
  have h0 : 0 < u p ^ 2 := pow_pos (u_pos p) 2
  have hε : 5465 / 1000 * u p ^ 2 + (2 : ℝ) ^ (-1072 : ℤ) ≤ 54651 / 10000 * u p ^ 2 :=
    (add_le_add le_rfl (h1.trans h3)).trans (by linarith)
  exact {
    U_pos := h0
    U_le := by rw [hu]; norm_num
    ε_nonneg := by positivity
    ε_le := hε
    eD_nonneg := by have := u_pos p; positivity
    eD_le := by rw [hu]; norm_num
    η_nonneg := by positivity
    η_le := h2.trans h3
    eA_nonneg := eA_nonneg p (by rw [hu]; norm_num)
    eA_le := by unfold eA; rw [hu]; norm_num }

omit [Prec_gt_0 p] in
/-- `e^t ≥ 2.7182818283^n (1 - δ)` for `t ≥ n - δ` -/
theorem exp_ge_nat {t δ : ℝ} (n : ℕ) (h : (n : ℝ) - δ ≤ t) :
    (2.7182818283 : ℝ) ^ n * (1 - δ) ≤ Real.exp t := by
  have h1 : Real.exp ((n : ℝ) - δ) = Real.exp 1 ^ n * Real.exp (-δ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h2 : (2.7182818283 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n
  have h3 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  calc (2.7182818283 : ℝ) ^ n * (1 - δ) ≤ (2.7182818283 : ℝ) ^ n * Real.exp (-δ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ Real.exp 1 ^ n * Real.exp (-δ) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) - δ) := h1.symm
    _ ≤ Real.exp t := Real.exp_le_exp.mpr h

/-- for `1 ≤ a_h ≤ 40`, `y_h` lies in `[1, 2^60]` -/
theorem hypY_range (hp : p = 53) {a y : ℝ × ℝ} (ha : DW p a) (h1 : 1 ≤ a.1) (h40 : a.1 ≤ 40) (hy : DW p y)
    (hye : |2 * dwVal y - Real.exp (dwVal a)| ≤
      (5465 / 1000 * u p ^ 2 + (2 : ℝ) ^ (-1072 : ℤ)) * Real.exp (dwVal a)) : 1 ≤ y.1 ∧ y.1 ≤ 2 ^ 60 := by
  have hu := u_eq p hp
  have hc := hypConst p hp
  obtain ⟨v1, v2⟩ := ha.val_bounds p (by linarith)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (dwVal a) := ⟨_, rfl⟩
  rw [← hE] at hye
  have hE1 : 27 / 10 ≤ E := by
    have h := exp_ge_nat (t := dwVal a) (δ := 1 / 1000) 1 (by rw [hu] at v1; push_cast; linarith)
    rw [hE]
    refine le_trans ?_ h
    norm_num
  have hE2 : E ≤ 2 ^ 60 := by
    have h2 : Real.exp (dwVal a) ≤ Real.exp 1 ^ 41 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [hu] at v2
      push_cast
      linarith
    rw [hE]
    refine h2.trans ((pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 41).trans ?_)
    norm_num
  have hε : 5465 / 1000 * u p ^ 2 + (2 : ℝ) ^ (-1072 : ℤ) ≤ 1 / 1000 :=
    hc.ε_le.trans (by rw [hu]; norm_num)
  have hεE := mul_le_mul_of_nonneg_right hε (by linarith : 0 ≤ E)
  obtain ⟨h3, h4⟩ := abs_le.mp (hye.trans hεE)
  have hl := (DW.parts p hy).1
  have hyv : dwVal y = y.1 + y.2 := rfl
  rw [hyv] at h3 h4
  have hpos : 0 < y.1 := by
    by_contra hn
    rw [abs_of_nonpos (not_lt.mp hn)] at hl
    have h5 := (abs_le.mp hl).2
    rw [hu] at h5
    linarith [not_lt.mp hn]
  rw [abs_of_pos hpos, hu] at hl
  obtain ⟨h5, h6⟩ := abs_le.mp hl
  constructor <;> linarith

/-! ### The functions -/

/-- the negation of a pair -/
def dwNeg (x : ℝ × ℝ) : ℝ × ℝ := (-x.1, -x.2)

omit [Prec_gt_0 p] in
theorem dwVal_dwNeg (x : ℝ × ℝ) : dwVal (dwNeg x) = -dwVal x := by
  simp only [dwVal, dwNeg]
  ring

/-- the negation of a double word is one -/
theorem DW.neg {x : ℝ × ℝ} (hx : DW p x) : DW p (dwNeg x) :=
  DW.of_neg p (by simpa [dwNeg] using hx)

/-- `|x|` as `DD::sinh` and `DD::cosh` take it -/
noncomputable def dwAbs (x : ℝ × ℝ) : ℝ × ℝ := if x.1 < 0 then dwNeg x else x

/-- `DD::sinh` on `a = |x|` -/
noncomputable def ddSinhPos (O : DWOps) (S : ℝ → ℝ) (e : ℤ) (a : ℝ × ℝ) : ℝ × ℝ :=
  if a.1 < (2 : ℝ) ^ (-53 : ℤ) then a
  else if a.1 < 3 / 2 then O.add a (O.mul a (hypW O 1 17 a))
  else if a.1 ≤ 40 then O.add (hypY p O S e a) (dwNeg (hypQ p (hypY p O S e a)))
  else hypY p O S e a

/-- `DD::sinh`: the sign of `x` on the result for `|x|` -/
noncomputable def ddSinh (O : DWOps) (S : ℝ → ℝ) (e : ℤ) (x : ℝ × ℝ) : ℝ × ℝ :=
  if x.1 < 0 then dwNeg (ddSinhPos p O S e (dwAbs x)) else ddSinhPos p O S e (dwAbs x)

/-- `DD::cosh` on `a = |x|` -/
noncomputable def ddCoshPos (O : DWOps) (S : ℝ → ℝ) (e : ℤ) (a : ℝ × ℝ) : ℝ × ℝ :=
  if a.1 < 1 then O.addF (hypW O 0 15 a) 1
  else if a.1 ≤ 40 then O.add (hypY p O S e a) (hypQ p (hypY p O S e a))
  else hypY p O S e a

/-- `DD::cosh` -/
noncomputable def ddCosh (O : DWOps) (S : ℝ → ℝ) (e : ℤ) (x : ℝ × ℝ) : ℝ × ℝ := ddCoshPos p O S e (dwAbs x)

/-- `|x|` is a double word with a nonnegative high part, and its value is `|x|` -/
theorem dwAbs_good {x : ℝ × ℝ} (hx : DW p x) (hu : u p ≤ 1) :
    DW p (dwAbs x) ∧ 0 ≤ (dwAbs x).1 ∧ |(dwAbs x).1| = |x.1| ∧ dwVal (dwAbs x) = |dwVal x| := by
  have hv : ∀ {y : ℝ × ℝ}, DW p y → 0 ≤ y.1 → 0 ≤ dwVal y := fun {y} hy h0 =>
    (mul_nonneg (by linarith) h0).trans (hy.val_bounds p h0).1
  unfold dwAbs
  split_ifs with h
  · have hn := hx.neg p
    have h1 : 0 ≤ (dwNeg x).1 := by
      show 0 ≤ -x.1
      linarith
    have h2 := hv hn h1
    refine ⟨hn, h1, by show |-x.1| = |x.1|; exact abs_neg _, ?_⟩
    rw [dwVal_dwNeg] at h2 ⊢
    rw [abs_of_nonpos (by linarith)]
  · have h1 := not_lt.mp h
    exact ⟨hx, h1, rfl, (abs_of_nonneg (hv hx h1)).symm⟩

/-- `E = e^a` and `I = e^{-a}` -/
theorem exp_mul_exp_neg (A : ℝ) : Real.exp A * Real.exp (-A) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- `e^{2a}` from below: `2.7182818283^n (1 - δ)` for `2a ≥ n - δ` -/
theorem exp_sq_ge {A δ : ℝ} (n : ℕ) (h : (n : ℝ) - δ ≤ 2 * A) :
    (2.7182818283 : ℝ) ^ n * (1 - δ) ≤ Real.exp A ^ 2 := by
  have h1 := exp_ge_nat n h
  rwa [show (2 : ℝ) * A = ((2 : ℕ) : ℝ) * A by norm_num, Real.exp_nat_mul] at h1

/-- `DD::sinh` on `a = |x|` is within `9.83u² sinh a` -/
theorem ddSinhPos_good (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) ((dd2Floor : ℚ) : ℝ))
    (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    {a : ℝ × ℝ} (ha : DW p a) (h0 : 0 ≤ a.1) (ha0 : |a.1| ≤ 7452 / 10) (e : ℤ) (hsel : 1 ≤ a.1 → ExpSel p O a e) :
    |dwVal (ddSinhPos p O S e a) - Real.sinh (dwVal a)| ≤ 983 / 100 * u p ^ 2 * Real.sinh (dwVal a) := by
  have hu := u_eq p hp
  obtain ⟨v1, v2⟩ := ha.val_bounds p h0
  have hA0 : 0 ≤ dwVal a := (mul_nonneg (by rw [hu]; norm_num) h0).trans v1
  have hc := hypConst p hp
  unfold ddSinhPos
  split_ifs with b1 b2 b3
  · -- `a` itself, within `a³/5`
    obtain ⟨A, hA⟩ : ∃ A, A = dwVal a := ⟨_, rfl⟩
    rw [← hA] at v1 v2 hA0 ⊢
    have e53 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 9007199254740992 := by norm_num
    rw [e53] at b1
    have hAu : A ≤ 2 * u p := by rw [hu] at v2 ⊢; linarith
    have hA1 : A ≤ 1 / 100 := by rw [hu] at hAu; linarith
    have h := sinh_series hA0 0 (by push_cast; linarith)
    have h2 : hornerE (hypC 1) (A ^ 2) 0 1 = 0 := by simp [hornerE]
    rw [h2, mul_zero, add_zero, mul_one] at h
    have h3 : eTr A (2 * 0 + 2) ≤ A ^ 3 / 5 := by
      unfold eTr
      have hf : ((2 * 0 + 2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf]
      refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
      push_cast
      linarith
    have h4 : A ^ 3 / 5 ≤ 983 / 100 * u p ^ 2 * A := by
      have h5 : A ^ 2 ≤ (2 * u p) ^ 2 := pow_le_pow_left₀ hA0 hAu 2
      have h6 := mul_le_mul_of_nonneg_right h5 hA0
      have h7 : 0 ≤ u p ^ 2 * A := by positivity
      nlinarith
    exact (h.trans (h3.trans h4)).trans (mul_le_mul_of_nonneg_left (le_sinh hA0) (by positivity))
  · exact ddSinh_series p hp hO ha (not_lt.mp b1) b2
  · have h32 := not_lt.mp b2
    obtain ⟨hy, hye⟩ := hypY_good p hp hO S hS ha ha0 hA0 e (hsel (by linarith))
    obtain ⟨r1, r2⟩ := hypY_range p hp ha (by linarith) b3 hy hye
    obtain ⟨hqd, hq⟩ := dwQuarterB_good p hp hy r1 r2
    have hs := hO.add_err _ _ hy (DW.neg p hqd)
    rw [dwVal_dwNeg, ← sub_eq_add_neg] at hs
    rw [Real.sinh_eq]
    refine hyp_sub_real hc (Real.one_le_exp hA0) (exp_mul_exp_neg _) ?_ hye hq hs
    refine le_trans ?_ (exp_sq_ge (δ := 1 / 100000) 3 (by rw [hu] at v1; push_cast; linarith))
    norm_num
  · have h40 := not_le.mp b3
    obtain ⟨-, hye⟩ := hypY_good p hp hO S hS ha ha0 hA0 e (hsel (by linarith))
    rw [Real.sinh_eq]
    refine (hyp_far_real hc (Real.one_le_exp hA0) (exp_mul_exp_neg _) ?_ ?_ hye (by norm_num) (by norm_num)).1
    · rw [hu]
      norm_num
    · refine le_trans ?_ (exp_sq_ge (δ := 1 / 100000) 80 (by rw [hu] at v1; push_cast; linarith))
      norm_num

/-- `DD::cosh` on `a = |x|` is within `8.96u² cosh a` -/
theorem ddCoshPos_good (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) T) (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    {a : ℝ × ℝ} (ha : DW p a) (h0 : 0 ≤ a.1) (ha0 : |a.1| ≤ 7452 / 10) (e : ℤ) (hsel : 1 ≤ a.1 → ExpSel p O a e) :
    |dwVal (ddCoshPos p O S e a) - Real.cosh (dwVal a)| ≤ 896 / 100 * u p ^ 2 * Real.cosh (dwVal a) := by
  have hu := u_eq p hp
  obtain ⟨v1, -⟩ := ha.val_bounds p h0
  have hA0 : 0 ≤ dwVal a := (mul_nonneg (by rw [hu]; norm_num) h0).trans v1
  have hc := hypConst p hp
  unfold ddCoshPos
  split_ifs with b1 b2
  · exact ddCosh_series p hp hO ha h0 b1
  · have h1 := not_lt.mp b1
    obtain ⟨hy, hye⟩ := hypY_good p hp hO S hS ha ha0 hA0 e (hsel h1)
    obtain ⟨r1, r2⟩ := hypY_range p hp ha h1 b2 hy hye
    obtain ⟨hqd, hq⟩ := dwQuarterB_good p hp hy r1 r2
    have hs := hO.add_err _ _ hy hqd
    rw [Real.cosh_eq]
    refine hyp_add_real hc (Real.one_le_exp hA0) (exp_mul_exp_neg _) ?_ hye hq hs
    refine le_trans ?_ (exp_sq_ge (δ := 1 / 1000000) 2 (by rw [hu] at v1; push_cast; linarith))
    norm_num
  · have h40 := not_le.mp b2
    obtain ⟨-, hye⟩ := hypY_good p hp hO S hS ha ha0 hA0 e (hsel (by linarith))
    rw [Real.cosh_eq]
    refine (hyp_far_real hc (Real.one_le_exp hA0) (exp_mul_exp_neg _) ?_ ?_ hye (by norm_num) (by norm_num)).2
    · rw [hu]
      norm_num
    · refine le_trans ?_ (exp_sq_ge (δ := 1 / 100000) 80 (by rw [hu] at v1; push_cast; linarith))
      norm_num

/-- `DD::sinh` of a double word `x` with `|x_h| ≤ 745.2` is within `9.83u²|sinh x|`, at `p = 53` with multidouble's
constants and binary64's subnormals, on any four operations within their published bounds and binary64's quotient.

What remains assumed, as in Proposition 44: the rounding rule `hS` of the scaling back in step (3) of `DD::exp`; that
`e` is the exponent which that step selects (`hsel`, for `|x_h| ≥ 1`); and no overflow, the model having no largest
number. multidouble returns an infinity where the result exceeds the largest finite value, from `|x| = 710.4758…` on.
The scaling of `y` by `2^{k-1}`, `k ≥ 1`, is exact in binary64 -/
theorem ddSinh_good (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) ((dd2Floor : ℚ) : ℝ))
    (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    (x : ℝ × ℝ) (hx : DW p x) (hx0 : |x.1| ≤ 7452 / 10) (e : ℤ) (hsel : 1 ≤ |x.1| → ExpSel p O (dwAbs x) e) :
    |dwVal (ddSinh p O S e x) - Real.sinh (dwVal x)| ≤ 983 / 100 * u p ^ 2 * |Real.sinh (dwVal x)| := by
  have hu := u_eq p hp
  obtain ⟨d1, d2, d3, d4⟩ := dwAbs_good p hx (by rw [hu]; norm_num)
  have h := ddSinhPos_good p hp hO S hS d1 d2 (d3 ▸ hx0) e fun h1 => hsel (by rw [← d3, abs_of_nonneg d2]; exact h1)
  have hs0 : 0 ≤ Real.sinh (dwVal (dwAbs x)) := by
    rw [d4]
    exact (abs_nonneg _).trans (le_sinh (abs_nonneg _))
  unfold ddSinh
  split_ifs with hneg
  · have hv : dwVal x = -dwVal (dwAbs x) := by
      simp only [dwAbs, hneg, ↓reduceIte, dwVal_dwNeg, neg_neg]
    rw [dwVal_dwNeg, hv, Real.sinh_neg, abs_neg, abs_of_nonneg hs0]
    rw [show -dwVal (ddSinhPos p O S e (dwAbs x)) - -Real.sinh (dwVal (dwAbs x)) =
      -(dwVal (ddSinhPos p O S e (dwAbs x)) - Real.sinh (dwVal (dwAbs x))) by ring, abs_neg]
    exact h
  · have hv : dwVal x = dwVal (dwAbs x) := by
      simp only [dwAbs, hneg, ↓reduceIte]
    rw [hv, abs_of_nonneg hs0]
    exact h

/-- `DD::cosh` of a double word `x` with `|x_h| ≤ 745.2` is within `8.96u² cosh x`, with what `ddSinh_good` assumes -/
theorem ddCosh_good (hp : p = 53) {O : DWOps} (hO : DWSpec p O ((dd2EtaP : ℚ) : ℝ) T) (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    (x : ℝ × ℝ) (hx : DW p x) (hx0 : |x.1| ≤ 7452 / 10) (e : ℤ) (hsel : 1 ≤ |x.1| → ExpSel p O (dwAbs x) e) :
    |dwVal (ddCosh p O S e x) - Real.cosh (dwVal x)| ≤ 896 / 100 * u p ^ 2 * Real.cosh (dwVal x) := by
  have hu := u_eq p hp
  obtain ⟨d1, d2, d3, d4⟩ := dwAbs_good p hx (by rw [hu]; norm_num)
  have h := ddCoshPos_good p hp hO S hS d1 d2 (d3 ▸ hx0) e fun h1 => hsel (by rw [← d3, abs_of_nonneg d2]; exact h1)
  rw [d4, Real.cosh_abs] at h
  exact h

/-- `ddSinh_good` on AccurateDWPlusDW, DWPlusFP, DWTimesFP3 and DWTimesDW2 in binary64 with subnormals, with no
hypothesis on the operations -/
theorem ddSinh_ddB (hp : p = 53) (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    (x : ℝ × ℝ) (hx : DW p x) (hx0 : |x.1| ≤ 7452 / 10) (e : ℤ)
    (hsel : 1 ≤ |x.1| → ExpSel p (ddOpsB p) (dwAbs x) e) :
    |dwVal (ddSinh p (ddOpsB p) S e x) - Real.sinh (dwVal x)| ≤ 983 / 100 * u p ^ 2 * |Real.sinh (dwVal x)| :=
  ddSinh_good p hp (ddOpsB_spec p hp) S hS x hx hx0 e hsel

/-- `ddCosh_good` on the same four algorithms, with no hypothesis on the operations -/
theorem ddCosh_ddB (hp : p = 53) (S : ℝ → ℝ)
    (hS : ∀ v, S v = v ∨ (Mult (-1074) (S v) ∧ |v| < (2 : ℝ) ^ (-1022 : ℤ) ∧ |S v - v| ≤ (2 : ℝ) ^ (-1075 : ℤ)))
    (x : ℝ × ℝ) (hx : DW p x) (hx0 : |x.1| ≤ 7452 / 10) (e : ℤ)
    (hsel : 1 ≤ |x.1| → ExpSel p (ddOpsB p) (dwAbs x) e) :
    |dwVal (ddCosh p (ddOpsB p) S e x) - Real.cosh (dwVal x)| ≤ 896 / 100 * u p ^ 2 * Real.cosh (dwVal x) :=
  ddCosh_good p hp (ddOpsB_spec p hp) S hS x hx hx0 e hsel

end ExpansionBounds
