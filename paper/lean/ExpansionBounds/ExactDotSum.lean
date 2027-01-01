import ExpansionBounds.ExactDot
import ExpansionBounds.FastDotBound

/-!
# What the default dot product's sums lose before their rounding

A run of `l ≤ 32` steps loses at most `37864u³` of its `∑|x_h y_h|` (`exRun_bounds`), `K` runs folded into a total
`O(K⁴u⁴)` more (`exLanes_bounds`), and the 8 lanes' totals added the same. At `p = 53` the sums of a lane of up to
`2^{21}` steps (`exLane_53`, an entry of `ExactRows`), and of a vector of up to `2^{24}` pairs (`exDotTotal_53`), are
within `2^{-143} ∑|x_i y_i|` of `∑ x_i y_i`.
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) [Prec_gt_0 p]

/-- the run of steps `i, ..., i + l - 1` of `exact_step`: its three levels, and its loss -/
theorem exRun_bounds (hp : 1 < p) (x y : ℕ → ℝ × ℝ) (i l : ℕ) (hx : ∀ k < l, FPair p (x (i + k)))
    (hy : ∀ k < l, FPair p (y (i + k))) :
    let a := runFrom (fun k a => exStep p a (x k) (y k)) 0 i l
    let Q := ∑ k ∈ range l, |(x (i + k)).1 * (y (i + k)).1|
    (F p a.1 ∧ F p a.2.1 ∧ F p a.2.2) ∧ |a.1| ≤ (1 + u p) ^ (8 * l) * Q ∧
      |a.2.1| ≤ u p * ((1 + u p) ^ (8 * l) * ((l + 3) * Q)) ∧
      |a.2.2| ≤ u p ^ 2 * ((1 + u p) ^ (8 * l) * ((2 * l ^ 2 + 14 * l + 3) * Q)) ∧
      |sum3 a - ∑ k ∈ range l, dwVal (x (i + k)) * dwVal (y (i + k))| ≤
        u p ^ 3 * ((1 + u p) ^ (8 * l) * ((2 * l ^ 3 + 42 * l ^ 2 + 157 * l + 24) / 3 * Q)) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  induction l with
  | zero => simp [runFrom, sum3, F_zero]
  | succ l ih =>
    obtain ⟨hF, h1, h2, h3, h4⟩ := ih (fun k hk => hx k (by omega)) fun k hk => hy k (by omega)
    obtain ⟨hF', b1, b2, b3, b4⟩ := exStep_bounds p hp hF (hx l (by omega)) (hy l (by omega)) h1 h2 h3
    have hQ0 : 0 ≤ ∑ k ∈ range l, |(x (i + k)).1 * (y (i + k)).1| := sum_nonneg fun _ _ => abs_nonneg _
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have e1 : (1 + u p) ^ (8 * (l + 1)) = (1 + u p) ^ 8 * (1 + u p) ^ (8 * l) := by ring
    have g1 : (1 : ℝ) ≤ (1 + u p) ^ (8 * l) := one_le_pow₀ hg
    simp only [runFrom, sum_range_succ, e1]
    push_cast
    set a := runFrom (fun k a => exStep p a (x k) (y k)) 0 i l
    set Q := ∑ k ∈ range l, |(x (i + k)).1 * (y (i + k)).1|
    set X := ∑ k ∈ range l, dwVal (x (i + k)) * dwVal (y (i + k))
    set q := |(x (i + l)).1 * (y (i + l)).1| with hq
    have hq0 : 0 ≤ q := abs_nonneg _
    generalize (1 + u p) ^ (8 * l) = G at *
    have hqG : q ≤ G * q := le_mul_of_one_le_left hq0 g1
    have g8 : 1 ≤ (1 + u p) ^ 8 := one_le_pow₀ hg
    generalize (1 + u p) ^ 8 = g at *
    have g0 : 0 < g := by linarith
    generalize (l : ℝ) = k at *
    have hlQ : 0 ≤ k * Q := mul_nonneg hl0 hQ0
    have hlq : 0 ≤ k * q := mul_nonneg hl0 hq0
    have hllq : 0 ≤ k ^ 2 * q := by positivity
    have hlllq : 0 ≤ k ^ 3 * q := by positivity
    -- `C_1`, the sum of the bounds of the middle level
    have hC1 : G * ((k + 3) * Q) + G * Q + 4 * q ≤ G * ((k + 4) * (Q + q)) := by
      calc _ ≤ G * ((k + 3) * Q) + G * Q + 4 * (G * q) := by linarith
        _ = G * ((k + 4) * Q + 4 * q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    refine ⟨hF', b1.trans ?_, b2.trans ?_, b3.trans ?_, ?_⟩
    · calc g * (G * Q + q) ≤ g * (G * Q + G * q) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p * (g * (G * ((k + 4) * (Q + q)))) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p ^ 2 * (g * (G * ((2 * k ^ 2 + 14 * k + 3) * Q) + 4 * (G * ((k + 4) * (Q + q))) + 3 * (G * q))) := by
            gcongr
        _ = u p ^ 2 * (g * G * ((2 * k ^ 2 + 14 * k + 3) * Q + 4 * ((k + 4) * (Q + q)) + 3 * q)) := by ring
        _ ≤ _ := by
            have : (2 * k ^ 2 + 14 * k + 3) * Q + 4 * ((k + 4) * (Q + q)) + 3 * q ≤
                (2 * (k + 1) ^ 2 + 14 * (k + 1) + 3) * (Q + q) := by nlinarith
            gcongr
    · calc _ = |(sum3 (exStep p a (x (i + l)) (y (i + l))) - (sum3 a + dwVal (x (i + l)) * dwVal (y (i + l)))) +
              (sum3 a - X)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ u p ^ 3 * (g * (G * ((2 * k ^ 2 + 14 * k + 3) * Q) + 16 * (G * ((k + 4) * (Q + q))) + 11 * (G * q))) +
              u p ^ 3 * (g * G * ((2 * k ^ 3 + 42 * k ^ 2 + 157 * k + 24) / 3 * Q)) := by
            refine add_le_add (b4.trans ?_) (h4.trans ?_)
            · gcongr
            · have : G ≤ g * G := le_mul_of_one_le_left (by linarith) g8
              gcongr
        _ = u p ^ 3 * (g * G * ((2 * k ^ 2 + 14 * k + 3) * Q + 16 * ((k + 4) * (Q + q)) + 11 * q +
              (2 * k ^ 3 + 42 * k ^ 2 + 157 * k + 24) / 3 * Q)) := by ring
        _ ≤ _ := by
            have : (2 * k ^ 2 + 14 * k + 3) * Q + 16 * ((k + 4) * (Q + q)) + 11 * q +
                (2 * k ^ 3 + 42 * k ^ 2 + 157 * k + 24) / 3 * Q ≤
                (2 * (k + 1) ^ 3 + 42 * (k + 1) ^ 2 + 157 * (k + 1) + 24) / 3 * (Q + q) := by nlinarith
            gcongr

/-- the third level's bound after `K` additions of totals with bounds `M` and `Λ` on the second and third -/
def exB2 (M Λ K : ℝ) : ℝ := K ^ 2 + (2 * M + 1) * K + Λ

/-- `K` totals of four floats, `|(v i)_0| ≤ B i`, `|(v i)_1| ≤ u M B i`, `|(v i)_2| ≤ u² Λ B i` and
`|(v i)_3| ≤ u³ Γ B i`, added in order by `exAdd`: the four levels, and the loss -/
theorem exLanes_bounds (hp : 1 < p) (v : ℕ → ℝ × ℝ × ℝ × ℝ) (B : ℕ → ℝ) {M Λ Γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hΓ : 0 ≤ Γ) (K : ℕ) (hF : ∀ i < K, F p (v i).1 ∧ F p (v i).2.1 ∧ F p (v i).2.2.1)
    (hv : ∀ i < K, |(v i).1| ≤ B i ∧ |(v i).2.1| ≤ u p * (M * B i) ∧ |(v i).2.2.1| ≤ u p ^ 2 * (Λ * B i) ∧
      |(v i).2.2.2| ≤ u p ^ 3 * (Γ * B i)) :
    let t := exLanes p v K
    let H := ∑ i ∈ range K, B i
    (F p t.1 ∧ F p t.2.1 ∧ F p t.2.2.1 ∧ F p t.2.2.2) ∧ |t.1| ≤ (1 + u p) ^ (7 * K) * H ∧
      |t.2.1| ≤ u p * ((1 + u p) ^ (7 * K) * ((K + M) * H)) ∧
      |t.2.2.1| ≤ u p ^ 2 * ((1 + u p) ^ (7 * K) * (exB2 M Λ K * H)) ∧
      |t.2.2.2| ≤ u p ^ 3 * ((1 + u p) ^ (7 * K) * ((3 * K * exB2 M Λ K + Γ) * H)) ∧
      |sum4 t - ∑ i ∈ range K, sum4 (v i)| ≤
        u p ^ 4 * ((1 + u p) ^ (7 * K) * (K * ((3 * K + 11) * exB2 M Λ K + 3 * Γ) * H)) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  induction K with
  | zero => simp [exLanes, sum4, F_zero]
  | succ r ih =>
    obtain ⟨hFt, h0, h1, h2, h3, h4⟩ := ih (fun i hi => hF i (by omega)) fun i hi => hv i (by omega)
    obtain ⟨v0, v1, v2, v3⟩ := hv r (by omega)
    have hH0 : 0 ≤ ∑ i ∈ range r, B i := sum_nonneg fun i hi => (abs_nonneg _).trans (hv i (by
      have := mem_range.mp hi
      omega)).1
    have hb0 : 0 ≤ B r := (abs_nonneg _).trans v0
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have e1 : (1 + u p) ^ (7 * (r + 1)) = (1 + u p) ^ 7 * (1 + u p) ^ (7 * r) := by ring
    have g1 : (1 : ℝ) ≤ (1 + u p) ^ (7 * r) := one_le_pow₀ hg
    have hβ : 0 ≤ exB2 M Λ r := by unfold exB2; positivity
    have hβ' : exB2 M Λ (r + 1) = exB2 M Λ r + 2 * (r + 1 + M) := by unfold exB2; ring
    have hβ'' : 2 * (r + 1 + M) + Λ ≤ exB2 M Λ (r + 1) := by unfold exB2; nlinarith
    have hG0 : 0 ≤ (1 + u p) ^ (7 * r) := by linarith
    obtain ⟨hF', b0, b1, b2, b3, b4⟩ := exAdd_bounds p hp hFt (hF r (by omega)) (mul_nonneg hG0 hH0)
      (mul_nonneg hG0 (mul_nonneg (add_nonneg hr0 hM) hH0)) (mul_nonneg hG0 (mul_nonneg hβ hH0))
      (mul_nonneg hG0 (mul_nonneg (by positivity) hH0)) hb0 (mul_nonneg hM hb0) (mul_nonneg hΛ hb0)
      (mul_nonneg hΓ hb0) h0 h1 h2 h3 v0 v1 v2 v3
    simp only [exLanes, sum_range_succ, e1]
    push_cast
    set t := exLanes p v r
    set H := ∑ i ∈ range r, B i
    set X := ∑ i ∈ range r, sum4 (v i)
    set b := B r
    generalize (1 + u p) ^ (7 * r) = G at *
    have g7 : (1 : ℝ) ≤ (1 + u p) ^ 7 := one_le_pow₀ hg
    generalize (1 + u p) ^ 7 = g at *
    generalize (r : ℝ) = ρ at *
    have hbG : ∀ {c : ℝ}, 0 ≤ c → c * b ≤ G * (c * b) := fun hc => le_mul_of_one_le_left (mul_nonneg hc hb0) g1
    have hbG1 : b ≤ G * b := le_mul_of_one_le_left hb0 g1
    have hρH : 0 ≤ ρ * b := mul_nonneg hr0 hb0
    have hHb : 0 ≤ H + b := add_nonneg hH0 hb0
    generalize hE : exB2 M Λ ρ = β at *
    generalize hE' : exB2 M Λ (ρ + 1) = β' at *
    have hβ1 : 0 ≤ β' := by rw [hβ']; positivity
    have hC1 : G * H + b + G * ((ρ + M) * H) + M * b ≤ G * ((ρ + 1 + M) * (H + b)) := by
      calc _ ≤ G * H + G * b + G * ((ρ + M) * H) + G * (M * b) := by linarith [hbG hM]
        _ = G * ((ρ + 1 + M) * H + (1 + M) * b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hG0
    have hC2 : G * (β * H) + Λ * b + 2 * (G * H + b + G * ((ρ + M) * H) + M * b) ≤ G * (β' * (H + b)) := by
      calc _ ≤ G * (β * H) + G * (Λ * b) + 2 * (G * ((ρ + 1 + M) * (H + b))) := by linarith [hbG hΛ]
        _ = G * ((β + 2 * (ρ + 1 + M)) * H + (2 * (ρ + 1 + M) + Λ) * b) := by ring
        _ ≤ G * (β' * H + β' * b) := by
            rw [← hβ']
            gcongr
        _ = _ := by ring
    have hββ : β ≤ β' := by rw [hβ']; linarith
    have hρβ : 3 * ρ * β ≤ 3 * ρ * β' := by gcongr
    refine ⟨hF', b0.trans ?_, b1.trans ?_, b2.trans ?_, b3.trans ?_, ?_⟩
    · calc g * (G * H + b) ≤ g * (G * H + G * b) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p * (g * (G * ((ρ + 1 + M) * (H + b)))) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p ^ 2 * (g * (G * (β' * (H + b)))) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p ^ 3 * (g * (G * ((3 * ρ * β + Γ) * H) + G * (Γ * b) + 3 * (G * (β' * (H + b))))) := by
            have := hbG hΓ
            gcongr
        _ = u p ^ 3 * (g * G * ((3 * ρ * β + Γ) * H + Γ * b + 3 * (β' * (H + b)))) := by ring
        _ ≤ u p ^ 3 * (g * G * ((3 * ρ * β' + Γ) * H + (3 * ρ * β' + Γ) * b + 3 * (β' * (H + b)))) := by
            have : Γ ≤ 3 * ρ * β' + Γ := by
              have : 0 ≤ 3 * ρ * β' := by positivity
              linarith
            gcongr
        _ = _ := by ring
    · calc _ = |(sum4 (exAdd p t (v r)) - (sum4 t + sum4 (v r))) + (sum4 t - X)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ u p ^ 4 * (g * (G * ((3 * ρ * β + Γ) * H) + 2 * (G * (Γ * b)) + 11 * (G * (β' * (H + b))))) +
              u p ^ 4 * (g * G * (ρ * ((3 * ρ + 11) * β + 3 * Γ) * H)) := by
            refine add_le_add (b4.trans ?_) (h4.trans ?_)
            · have := hbG hΓ
              gcongr
            · have : G ≤ g * G := le_mul_of_one_le_left hG0 g7
              gcongr
        _ = u p ^ 4 * (g * G * ((3 * ρ * β + Γ + ρ * ((3 * ρ + 11) * β + 3 * Γ)) * H + 2 * Γ * b +
              11 * (β' * (H + b)))) := by ring
        _ ≤ u p ^ 4 * (g * G * ((3 * ρ * β' + 3 * β' + 3 * Γ + ρ * ((3 * ρ + 14) * β' + 3 * Γ)) * H +
              (3 * ρ * β' + 3 * β' + 3 * Γ + ρ * ((3 * ρ + 14) * β' + 3 * Γ)) * b + 11 * (β' * (H + b)))) := by
            have k1 : 3 * ρ * β + Γ + ρ * ((3 * ρ + 11) * β + 3 * Γ) ≤
                3 * ρ * β' + 3 * β' + 3 * Γ + ρ * ((3 * ρ + 14) * β' + 3 * Γ) := by
              have : (3 * ρ + 11) * β ≤ (3 * ρ + 14) * β' := by gcongr; norm_num
              have : ρ * ((3 * ρ + 11) * β + 3 * Γ) ≤ ρ * ((3 * ρ + 14) * β' + 3 * Γ) := by gcongr
              linarith
            have k2 : 2 * Γ ≤ 3 * ρ * β' + 3 * β' + 3 * Γ + ρ * ((3 * ρ + 14) * β' + 3 * Γ) := by
              have : 0 ≤ ρ * ((3 * ρ + 14) * β' + 3 * Γ) := by positivity
              have : 0 ≤ 3 * ρ * β' := by positivity
              linarith
            gcongr
        _ = _ := by ring

end ExpansionBounds
