import ExpansionBounds.OzakiJoin

/-!
# `ozaki`: the error of an entry, and the guard

An entry's parts on the ladder lose at most `(P - 1)/2` to their digits (`ozEntry_loss`). Entries `l_h, u_h` scaled
by `s, s'` and taken to `L_h, U_h` within `α`, with `X̃` within `Δ` of `∑ L_h U_h`, give `X̃/(s s')` within
`(α/c + (Δ + K α^2)/(2 c^2)) T` of `∑ l_h u_h`, `T = L_m ∑|u_h| + U_m ∑|l_h|`, where `c ≤ s L_m` and `c ≤ s' U_m`
(`ozT_bound`). The guard forms `T̂ = RN(RN(r_max ∑̂|u_{h0}|) + RN(∑̂|l_{h0}| c_max))` and
`Ŝ = ∑̂ RN(|l_{h0}| |u_{h0}|)` from the leading parts, the sums `∑̂` in binary64 in order (`ozFsum`); where
`T̂ ≤ 2^{10} Ŝ`, `(1 - u)^{K+2} (1 - η)^2 T ≤ 2^{10} (1 + η)^2 (1 + u)^{K+1} S`, `S = ∑|l_h u_h|`, for entries within
`η` of their leading parts relatively (`ozGuard`).
-/

namespace ExpansionBounds

open Finset

section Loss

variable {rnd : ℝ → ℤ} (hrnd : ∀ x, |x - rnd x| ≤ 1 / 2)
include hrnd

/-- an entry of `P ≥ 4` parts on the ladder, the first an integer from `2^{52}` up, loses at most `(P - 1)/2` to
its digits: its integer `∑_q (y_q - r_q)`, `r_q` what is left of the part `y_q`, is within `(P - 1)/2` of `∑_q y_q` -/
theorem ozEntry_loss {P W t : ℕ} (hP : 4 ≤ P) (hW : 1 ≤ W) {y : ℕ → ℝ}
    (hlad : ∀ q < P, |y q| ≤ (2 ^ 52 : ℝ)⁻¹ ^ q * |y 0|) (hint : 2 ^ 52 ≤ |y 0| → ∃ z : ℤ, y 0 = z) :
    |∑ q ∈ range P, y q - ∑ q ∈ range P, (y q - ozRem rnd W t (y q) (t + 1))| ≤ ((P : ℝ) - 1) / 2 := by
  rw [← sum_sub_distrib]
  simp only [sub_sub_cancel]
  exact ozLadder_loss hP hlad hint (fun q _ => ozRem_loss hrnd hW t (y q))

end Loss

/-- the T form of an entry's error, before the rounding to the format -/
theorem ozT_bound {K : ℕ} {l u L U : ℕ → ℝ} {s s' α c Lm Um Xt Δ : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hc : 0 < c) (hα : 0 ≤ α) (hΔ : 0 ≤ Δ)
    (hL : ∀ h < K, |s * l h - L h| ≤ α) (hU : ∀ h < K, |s' * u h - U h| ≤ α)
    (hLm : c ≤ s * Lm) (hUm : c ≤ s' * Um) (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    (hX : |Xt - ∑ h ∈ range K, L h * U h| ≤ Δ) :
    |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤
      (α / c + (Δ + K * α ^ 2) / (2 * c ^ 2)) * (Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) := by
  have hterm : ∀ h < K, |L h * U h - s * s' * (l h * u h)| ≤ α * s' * |u h| + α * s * |l h| + α ^ 2 := by
    intro h hh
    have ha := hL h hh
    have hb := hU h hh
    have e : L h * U h - s * s' * (l h * u h) =
        -((s * l h - L h) * (s' * u h)) - (s' * u h - U h) * (s * l h) + (s * l h - L h) * (s' * u h - U h) := by
      ring
    rw [e]
    have h1 : |(s * l h - L h) * (s' * u h)| ≤ α * s' * |u h| := by
      rw [abs_mul, abs_mul, abs_of_pos hs', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hs'.le) (abs_nonneg _)
    have h2 : |(s' * u h - U h) * (s * l h)| ≤ α * s * |l h| := by
      rw [abs_mul, abs_mul, abs_of_pos hs, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hs.le) (abs_nonneg _)
    have h3 : |(s * l h - L h) * (s' * u h - U h)| ≤ α ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul ha hb (abs_nonneg _) hα
    have h4 := abs_add_le (-((s * l h - L h) * (s' * u h)) - (s' * u h - U h) * (s * l h))
      ((s * l h - L h) * (s' * u h - U h))
    have h5 := abs_sub (-((s * l h - L h) * (s' * u h))) ((s' * u h - U h) * (s * l h))
    rw [abs_neg] at h5
    linarith
  have hsum : |∑ h ∈ range K, L h * U h - s * s' * ∑ h ∈ range K, l h * u h| ≤
      α * s' * ∑ h ∈ range K, |u h| + α * s * ∑ h ∈ range K, |l h| + K * α ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ h ∈ range K, |L h * U h - s * s' * (l h * u h)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ range K, (α * s' * |u h| + α * s * |l h| + α ^ 2) :=
          sum_le_sum fun h hh => hterm h (mem_range.1 hh)
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hE : |Xt - s * s' * ∑ h ∈ range K, l h * u h| ≤
      Δ + (α * s' * ∑ h ∈ range K, |u h| + α * s * ∑ h ∈ range K, |l h| + K * α ^ 2) := by
    have := abs_add_le (Xt - ∑ h ∈ range K, L h * U h)
      (∑ h ∈ range K, L h * U h - s * s' * ∑ h ∈ range K, l h * u h)
    rw [show Xt - ∑ h ∈ range K, L h * U h + (∑ h ∈ range K, L h * U h - s * s' * ∑ h ∈ range K, l h * u h) =
      Xt - s * s' * ∑ h ∈ range K, l h * u h by ring] at this
    linarith
  have hss : 0 < s * s' := mul_pos hs hs'
  have e4 : Xt / (s * s') - ∑ h ∈ range K, l h * u h = (Xt - s * s' * ∑ h ∈ range K, l h * u h) / (s * s') := by
    field_simp
  rw [e4, abs_div, abs_of_pos hss, div_le_iff₀ hss]
  -- the three parts of the bound
  have hLm0 : 0 ≤ s * Lm := hc.le.trans hLm
  have hUm0 : 0 ≤ s' * Um := hc.le.trans hUm
  have hLm0' : 0 ≤ Lm := (mul_nonneg_iff_of_pos_left hs).1 hLm0
  have hUm0' : 0 ≤ Um := (mul_nonneg_iff_of_pos_left hs').1 hUm0
  have hci0 : 0 < c⁻¹ := inv_pos.2 hc
  have hci : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  have hA : 1 ≤ c⁻¹ * (s * Lm) := by
    calc (1 : ℝ) = c⁻¹ * c := hci.symm
      _ ≤ c⁻¹ * (s * Lm) := mul_le_mul_of_nonneg_left hLm hci0.le
  have hB : 1 ≤ c⁻¹ * (s' * Um) := by
    calc (1 : ℝ) = c⁻¹ * c := hci.symm
      _ ≤ c⁻¹ * (s' * Um) := mul_le_mul_of_nonneg_left hUm hci0.le
  have hT2 : 2 * (Lm * Um) ≤ Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h| := by
    have := mul_le_mul_of_nonneg_left hUs hLm0'
    have := mul_le_mul_of_nonneg_left hLs hUm0'
    linarith
  have hC : 1 ≤ c⁻¹ ^ 2 * ((Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) * (s * s')) / 2 := by
    have h1 : c * c ≤ (s * Lm) * (s' * Um) := mul_le_mul hLm hUm hc.le hLm0
    have h2 : 2 * ((s * Lm) * (s' * Um)) ≤ (Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) * (s * s') := by
      have := mul_le_mul_of_nonneg_right hT2 hss.le
      nlinarith
    have h3 : c⁻¹ ^ 2 * (2 * (c * c)) = 2 := by
      have : c⁻¹ ^ 2 * (c * c) = 1 := by rw [sq]; calc c⁻¹ * c⁻¹ * (c * c) = (c⁻¹ * c) * (c⁻¹ * c) := by ring
        _ = 1 := by rw [hci]; ring
      linarith
    have h4 : c⁻¹ ^ 2 * (2 * (c * c)) ≤ c⁻¹ ^ 2 *
        ((Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) * (s * s')) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hDK : 0 ≤ Δ + K * α ^ 2 := by positivity
  have i1 := le_mul_of_one_le_right (by positivity : 0 ≤ α * s' * ∑ h ∈ range K, |u h|) hA
  have i2 := le_mul_of_one_le_right (by positivity : 0 ≤ α * s * ∑ h ∈ range K, |l h|) hB
  have i3 := le_mul_of_one_le_right hDK hC
  have key : (α / c + (Δ + K * α ^ 2) / (2 * c ^ 2)) *
      (Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) * (s * s') =
      (α * s' * ∑ h ∈ range K, |u h|) * (c⁻¹ * (s * Lm)) + (α * s * ∑ h ∈ range K, |l h|) * (c⁻¹ * (s' * Um)) +
        (Δ + K * α ^ 2) * (c⁻¹ ^ 2 * ((Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) * (s * s')) / 2) := by
    have e2 : (Δ + K * α ^ 2) / (2 * c ^ 2) = (Δ + K * α ^ 2) * c⁻¹ ^ 2 / 2 := by field_simp
    rw [div_eq_mul_inv α c, e2]
    ring
  rw [key]
  linarith

variable (p : ℤ) [Prec_gt_0 p]

/-- binary64 sums in order, `s ← RN(s + a_h)` -/
noncomputable def ozFsum (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => RN p (ozFsum a n + a n)

theorem ozRN_nonneg {x : ℝ} (hx : 0 ≤ x) : (1 - u p) * x ≤ RN p x ∧ RN p x ≤ (1 + u p) * x := by
  have h := abs_le.1 ((ozRN_rel p x).trans_eq (by rw [abs_of_nonneg hx]))
  constructor <;> linarith [h.1, h.2]

/-- a sum of `n` nonnegative terms in binary64 is within `(1 ∓ u)^n` of the exact one -/
theorem ozFsum_bounds (hu : u p ≤ 1) {a : ℕ → ℝ} (n : ℕ) (ha : ∀ h < n, 0 ≤ a h) :
    (1 - u p) ^ n * ∑ h ∈ range n, a h ≤ ozFsum p a n ∧ ozFsum p a n ≤ (1 + u p) ^ n * ∑ h ∈ range n, a h := by
  induction n with
  | zero => simp [ozFsum]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun h hh => ha h (by omega))
    have han := ha n (by omega)
    have hu0 := u_pos p
    have hS0 : 0 ≤ ∑ h ∈ range n, a h := sum_nonneg fun h hh => ha h (by have := mem_range.1 hh; omega)
    have hp1 : (1 - u p) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hp0 : 0 ≤ (1 - u p) ^ n := pow_nonneg (by linarith) n
    have hp2 : 1 ≤ (1 + u p) ^ n := one_le_pow₀ (by linarith)
    have hx : 0 ≤ ozFsum p a n + a n := by linarith [mul_nonneg hp0 hS0]
    obtain ⟨l1, l2⟩ := ozRN_nonneg p hx
    simp only [ozFsum]
    rw [sum_range_succ, pow_succ, pow_succ]
    constructor
    · have : (1 - u p) ^ n * a n ≤ a n := mul_le_of_le_one_left han hp1
      have h3 : (1 - u p) ^ n * (∑ h ∈ range n, a h + a n) ≤ ozFsum p a n + a n := by linarith
      calc (1 - u p) ^ n * (1 - u p) * (∑ h ∈ range n, a h + a n)
          = (1 - u p) * ((1 - u p) ^ n * (∑ h ∈ range n, a h + a n)) := by ring
        _ ≤ (1 - u p) * (ozFsum p a n + a n) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ ≤ _ := l1
    · have : a n ≤ (1 + u p) ^ n * a n := le_mul_of_one_le_left han hp2
      have h3 : ozFsum p a n + a n ≤ (1 + u p) ^ n * (∑ h ∈ range n, a h + a n) := by linarith
      calc RN p (ozFsum p a n + a n) ≤ (1 + u p) * (ozFsum p a n + a n) := l2
        _ ≤ (1 + u p) * ((1 + u p) ^ n * (∑ h ∈ range n, a h + a n)) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = _ := by ring

/-- the guard: where `T̂ ≤ 2^{10} Ŝ`, `(1 - u)^{K+2} (1 - η)^2 T ≤ 2^{10} (1 + η)^2 (1 + u)^{K+1} S` -/
theorem ozGuard (hu1 : u p ≤ 1) {K : ℕ} {lx ux l0 u0 : ℕ → ℝ} {Lm Um rmax cmax η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hl : ∀ h < K, |lx h| ≤ (1 + η) * |l0 h| ∧ (1 - η) * |l0 h| ≤ |lx h|)
    (hux : ∀ h < K, |ux h| ≤ (1 + η) * |u0 h| ∧ (1 - η) * |u0 h| ≤ |ux h|)
    (hLm : Lm ≤ (1 + η) * rmax) (hUm : Um ≤ (1 + η) * cmax) (hr : 0 ≤ rmax) (hc : 0 ≤ cmax)
    (hguard : RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
      2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K) :
    (1 - u p) ^ (K + 2) * (1 - η) ^ 2 * (Lm * ∑ h ∈ range K, |ux h| + Um * ∑ h ∈ range K, |lx h|) ≤
      2 ^ 10 * (1 + η) ^ 2 * (1 + u p) ^ (K + 1) * ∑ h ∈ range K, |lx h * ux h| := by
  have hu0 := u_pos p
  have hη0 : 0 ≤ 1 - η := by linarith
  set SU := ∑ h ∈ range K, |u0 h| with hSU
  set SL := ∑ h ∈ range K, |l0 h| with hSL
  set S0 := ∑ h ∈ range K, |l0 h| * |u0 h| with hS0
  have hSU0 : 0 ≤ SU := sum_nonneg fun h _ => abs_nonneg _
  have hSL0 : 0 ≤ SL := sum_nonneg fun h _ => abs_nonneg _
  have hS00 : 0 ≤ S0 := sum_nonneg fun h _ => by positivity
  -- `T ≤ (1 + η)^2 T0`
  have hsu : ∑ h ∈ range K, |ux h| ≤ (1 + η) * SU := by
    rw [hSU, mul_sum]; exact sum_le_sum fun h hh => (hux h (mem_range.1 hh)).1
  have hsl : ∑ h ∈ range K, |lx h| ≤ (1 + η) * SL := by
    rw [hSL, mul_sum]; exact sum_le_sum fun h hh => (hl h (mem_range.1 hh)).1
  have hT : Lm * ∑ h ∈ range K, |ux h| + Um * ∑ h ∈ range K, |lx h| ≤ (1 + η) ^ 2 * (rmax * SU + cmax * SL) := by
    have a1 : Lm * ∑ h ∈ range K, |ux h| ≤ (1 + η) * rmax * ((1 + η) * SU) :=
      mul_le_mul hLm hsu (sum_nonneg fun h _ => abs_nonneg _) (by positivity)
    have a2 : Um * ∑ h ∈ range K, |lx h| ≤ (1 + η) * cmax * ((1 + η) * SL) :=
      mul_le_mul hUm hsl (sum_nonneg fun h _ => abs_nonneg _) (by positivity)
    linarith
  -- `T̂ ≥ (1 - u)^{K+2} T0`
  obtain ⟨fu1, _⟩ := ozFsum_bounds p hu1 (a := fun h => |u0 h|) K (fun h _ => abs_nonneg _)
  obtain ⟨fl1, _⟩ := ozFsum_bounds p hu1 (a := fun h => |l0 h|) K (fun h _ => abs_nonneg _)
  have hpK : 0 ≤ (1 - u p) ^ K := pow_nonneg (by linarith) K
  set Fu := ozFsum p (fun h => |u0 h|) K
  set Fl := ozFsum p (fun h => |l0 h|) K
  have hFu0 : 0 ≤ Fu := le_trans (by positivity) fu1
  have hFl0 : 0 ≤ Fl := le_trans (by positivity) fl1
  obtain ⟨r1, _⟩ := ozRN_nonneg p (mul_nonneg hr hFu0)
  obtain ⟨r2, _⟩ := ozRN_nonneg p (mul_nonneg hFl0 hc)
  have hR1 : 0 ≤ RN p (rmax * Fu) := le_trans (mul_nonneg (by linarith) (mul_nonneg hr hFu0)) r1
  have hR2 : 0 ≤ RN p (Fl * cmax) := le_trans (mul_nonneg (by linarith) (mul_nonneg hFl0 hc)) r2
  obtain ⟨r3, _⟩ := ozRN_nonneg p (add_nonneg hR1 hR2)
  have hThat : (1 - u p) ^ (K + 2) * (rmax * SU + cmax * SL) ≤
      RN p (RN p (rmax * Fu) + RN p (Fl * cmax)) := by
    have b1 : (1 - u p) ^ K * (rmax * SU) ≤ rmax * Fu := by
      have := mul_le_mul_of_nonneg_left fu1 hr
      linarith
    have b2 : (1 - u p) ^ K * (cmax * SL) ≤ Fl * cmax := by
      have := mul_le_mul_of_nonneg_left fl1 hc
      linarith
    have b3 : (1 - u p) ^ (K + 1) * (rmax * SU + cmax * SL) ≤ RN p (rmax * Fu) + RN p (Fl * cmax) := by
      have c1 := mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 1 - u p)
      have c2 := mul_le_mul_of_nonneg_left b2 (by linarith : (0 : ℝ) ≤ 1 - u p)
      rw [pow_succ]
      linarith
    have c3 := mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ 1 - u p)
    rw [show (1 - u p) ^ (K + 2) = (1 - u p) ^ (K + 1) * (1 - u p) from pow_succ _ _]
    linarith
  -- `Ŝ ≤ (1 + u)^{K+1} S0`
  have hRN0 : ∀ h < K, 0 ≤ RN p (|l0 h| * |u0 h|) := fun h _ =>
    le_trans (mul_nonneg (by linarith) (mul_nonneg (abs_nonneg (l0 h)) (abs_nonneg (u0 h))))
      (ozRN_nonneg p (mul_nonneg (abs_nonneg (l0 h)) (abs_nonneg (u0 h)))).1
  obtain ⟨_, fs2⟩ := ozFsum_bounds p hu1 (a := fun h => RN p (|l0 h| * |u0 h|)) K hRN0
  have hsS : ∑ h ∈ range K, RN p (|l0 h| * |u0 h|) ≤ (1 + u p) * S0 := by
    rw [hS0, mul_sum]
    exact sum_le_sum fun h _ => (ozRN_nonneg p (mul_nonneg (abs_nonneg (l0 h)) (abs_nonneg (u0 h)))).2
  have hShat : ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K ≤ (1 + u p) ^ (K + 1) * S0 := by
    have := mul_le_mul_of_nonneg_left hsS (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + u p) K)
    rw [pow_succ]
    linarith
  -- `S ≥ (1 - η)^2 S0`
  have hS : (1 - η) ^ 2 * S0 ≤ ∑ h ∈ range K, |lx h * ux h| := by
    rw [hS0, mul_sum]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨_, a1⟩ := hl h (mem_range.1 hh)
    obtain ⟨_, a2⟩ := hux h (mem_range.1 hh)
    rw [abs_mul]
    have := mul_le_mul a1 a2 (by positivity) (abs_nonneg _)
    linarith
  -- the chain
  have hpK2 : 0 ≤ (1 - u p) ^ (K + 2) := pow_nonneg (by linarith) _
  have hpK1 : 0 ≤ (1 + u p) ^ (K + 1) := pow_nonneg (by linarith) _
  have d1 := mul_le_mul_of_nonneg_left hT (mul_nonneg hpK2 (pow_nonneg hη0 2))
  have d2 : (1 - u p) ^ (K + 2) * (rmax * SU + cmax * SL) ≤ 2 ^ 10 * ((1 + u p) ^ (K + 1) * S0) :=
    hThat.trans (hguard.trans (by linarith))
  have d3 := mul_le_mul_of_nonneg_left d2 (by positivity : (0 : ℝ) ≤ (1 - η) ^ 2 * (1 + η) ^ 2)
  have d4 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 2 ^ 10 * (1 + η) ^ 2 * (1 + u p) ^ (K + 1))
  linarith

/-- `1/57100 ≤ 2^{-15.8}` -/
theorem oz_57100 : (1 : ℝ) / 57100 ≤ (2 : ℝ) ^ (-(79 / 5 : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), one_div]
  apply inv_anti₀ (by positivity)
  have h5 : ((2 : ℝ) ^ (79 / 5 : ℝ)) ^ (5 : ℕ) = 2 ^ (79 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h0 : 0 ≤ (2 : ℝ) ^ (79 / 5 : ℝ) := by positivity
  rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (5 : ℕ) ≠ 0), h5]
  norm_num

end ExpansionBounds
