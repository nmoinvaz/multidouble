import ExpansionBounds.OzakiFmt

/-!
# `ozaki`: the residues of quad-double and octo-double, and the size of their product

An operand's residue modulo `m_k` is a chain of `N_D` multiply-adds of its digits, sums over `P` parts of digits at
most `2^{W-1}`, by weights `2|w_j| ≤ m_k`, and then `reduce`. Every operation is exact at quad-double's `P = 4`,
`W = 24`, `N_D = 10` and octo-double's `P = 8`, `W = 22`, `N_D = 20` (`ozRes_operand`). So is a product's residue,
a chain of `K ≤ 32` multiply-adds of residues `2|a| ≤ m_k + 3` (`ozRes_prod`). Weights `c 2^{W j}` and `2^{W j}` give
`y_k ≡ c_k X` (`ozRes_chain`). An entry within `2^B + 2^{B-51}` that loses at most `7/2` gives an integer within
`2^B + 2^{B-50}` (`ozEntry_le`), and `K ≤ 32` products of those are at most `2^{2B+6}`, as `ozJoin_qd` and
`ozJoin_od` take (`ozX_le`, `ozX_qd`, `ozX_od`).
-/

namespace ExpansionBounds

open Finset

set_option exponentiation.threshold 1000

/-- one modulus: `2^{24} < m_k ≤ 2^{25} - 17`, odd -/
theorem ozMod_k {k : ℕ} (hk : k < 36) : 2 ^ 24 < ozMod k ∧ ozMod k ≤ 2 ^ 25 - 17 ∧ ozMod k % 2 = 1 :=
  (ozMod_facts (le_refl 36)).2.1 k hk

/-- the residues compose: operand residues `r_h ≡ ∑_j d_{hj} w_j` with `w_j ≡ c 2^{W j}` and `s_h ≡ ∑_j e_{hj} v_j`
with `v_j ≡ 2^{W j}`, and a product's residue `y ≡ ∑_h r_h s_h`, give `y ≡ c X` for the digits' integers' product -/
theorem ozRes_chain {K ND W : ℕ} {m c y : ℤ} {d e : ℕ → ℕ → ℤ} {w v r s : ℕ → ℤ}
    (hw : ∀ j < ND, w j ≡ c * 2 ^ (W * j) [ZMOD m]) (hv : ∀ j < ND, v j ≡ 2 ^ (W * j) [ZMOD m])
    (hr : ∀ h < K, r h ≡ ∑ j ∈ range ND, d h j * w j [ZMOD m])
    (hs : ∀ h < K, s h ≡ ∑ j ∈ range ND, e h j * v j [ZMOD m])
    (hy : y ≡ ∑ h ∈ range K, r h * s h [ZMOD m]) :
    y ≡ c * ∑ h ∈ range K, (∑ j ∈ range ND, d h j * 2 ^ (W * j)) * ∑ j ∈ range ND, e h j * 2 ^ (W * j)
      [ZMOD m] := by
  refine hy.trans (ozProd_congr (A := fun h => ∑ j ∈ range ND, d h j * 2 ^ (W * j))
    (B := fun h => ∑ j ∈ range ND, e h j * 2 ^ (W * j)) (fun h hh => (hr h hh).trans (ozDigits_congr hw))
    (fun h hh => ?_))
  have := ozDigits_congr (n := ND) (W := W) (d := e h) (pw := v) (c := 1) (m := m)
    (fun j hj => by rw [one_mul]; exact hv j hj)
  rw [one_mul] at this
  exact (hs h hh).trans this

/-- an entry's integer: a scaled entry at most `2^B + 2^{B-51}` that loses at most `7/2` gives an integer at most
`2^B + 2^{B-50}`, for `B ≥ 53` -/
theorem ozEntry_le {B : ℕ} (hB : 53 ≤ B) {x : ℝ} {L : ℤ} (hx : |x| ≤ 2 ^ B + 2 ^ (B - 51))
    (hL : |x - L| ≤ 7 / 2) : |(L : ℝ)| ≤ 2 ^ B + 2 ^ (B - 50) := by
  have e : (2 : ℝ) ^ (B - 50) = 2 * 2 ^ (B - 51) := by
    rw [show B - 50 = (B - 51) + 1 by omega, pow_succ]; ring
  have h4 : (4 : ℝ) ≤ 2 ^ (B - 51) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (B - 51) := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  obtain ⟨h3, h5⟩ := abs_le.mp hL
  rw [abs_le]
  constructor <;> linarith

/-- `K ≤ 32` products of integers at most `A`: `|X| ≤ 32 A^2` -/
theorem ozX_le {K : ℕ} (hK : K ≤ 32) {L U : ℕ → ℤ} {A : ℤ} (hL : ∀ h < K, |L h| ≤ A) (hU : ∀ h < K, |U h| ≤ A) :
    |∑ h ∈ range K, L h * U h| ≤ 32 * A ^ 2 := by
  calc |∑ h ∈ range K, L h * U h| ≤ ∑ h ∈ range K, |L h * U h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ range K, A ^ 2 := sum_le_sum fun h hh => by
        have hh' := mem_range.1 hh
        rw [abs_mul, sq]
        exact mul_le_mul (hL h hh') (hU h hh') (abs_nonneg _) ((abs_nonneg _).trans (hL h hh'))
    _ = K * A ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 32 * A ^ 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (sq_nonneg _)

/-- quad-double: entries' integers at most `2^{218} + 2^{168}` give `|X| ≤ 2^{442}` -/
theorem ozX_qd {K : ℕ} (hK : K ≤ 32) {L U : ℕ → ℤ} (hL : ∀ h < K, |L h| ≤ 2 ^ 218 + 2 ^ 168)
    (hU : ∀ h < K, |U h| ≤ 2 ^ 218 + 2 ^ 168) : |∑ h ∈ range K, L h * U h| ≤ 2 ^ 442 :=
  (ozX_le hK hL hU).trans (by norm_num)

/-- octo-double: entries' integers at most `2^{439} + 2^{389}` give `|X| ≤ 2^{884}` -/
theorem ozX_od {K : ℕ} (hK : K ≤ 32) {L U : ℕ → ℤ} (hL : ∀ h < K, |L h| ≤ 2 ^ 439 + 2 ^ 389)
    (hU : ∀ h < K, |U h| ≤ 2 ^ 439 + 2 ^ 389) : |∑ h ∈ range K, L h * U h| ≤ 2 ^ 884 :=
  (ozX_le hK hL hU).trans (by norm_num)

variable (p : ℤ) [Prec_gt_0 p]

/-- an operand's residue modulo `m_k`: `N_D` digits at most `P 2^{W-1}` times weights `2|w_j| ≤ m_k`, multiply-added
and reduced, exactly, at quad-double's and octo-double's `P`, `W`, `N_D` -/
theorem ozRes_operand (hp : p = 53) (fused : Bool) {P W ND k : ℕ}
    (hf : P = 4 ∧ W = 24 ∧ ND = 10 ∨ P = 8 ∧ W = 22 ∧ ND = 20) (hk : k < 36) {d w : ℕ → ℤ}
    (hd : ∀ j < ND, |d j| ≤ P * 2 ^ (W - 1)) (hw : ∀ j < ND, 2 * |w j| ≤ ozMod k) :
    ∃ r : ℤ, RN p (ozFold p fused d w ND - RN p (RN p (RN p (RN p (ozFold p fused d w ND *
        RN p (1 / (ozMod k : ℝ))) + magicM) - magicM) * ozMod k)) = r ∧
      r ≡ ∑ j ∈ range ND, d j * w j [ZMOD ozMod k] ∧ 2 * |r| ≤ ozMod k + 3 := by
  obtain ⟨hm1, hm2, hodd⟩ := ozMod_k hk
  have e25 : (2 : ℤ) ^ 25 = 2 * 2 ^ 24 := by norm_num
  have hc : ∀ j < ND, |d j * w j| ≤ P * 2 ^ (W - 1) * 2 ^ 24 := fun j hj => by
    rw [abs_mul]
    have h2 : |w j| ≤ 2 ^ 24 := by have := hw j hj; linarith
    exact mul_le_mul (hd j hj) h2 (abs_nonneg _) (by positivity)
  refine ozFold_reduce p hp fused hc ?_ hm1 (by linarith) hodd
  rcases hf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- a product's residue modulo `m_k`: `K ≤ 32` products of residues `2|a_h|, 2|b_h| ≤ m_k + 3`, multiply-added and
reduced, exactly -/
theorem ozRes_prod (hp : p = 53) (fused : Bool) {K k : ℕ} (hK : K ≤ 32) (hk : k < 36) {a b : ℕ → ℤ}
    (ha : ∀ h < K, 2 * |a h| ≤ ozMod k + 3) (hb : ∀ h < K, 2 * |b h| ≤ ozMod k + 3) :
    ∃ r : ℤ, RN p (ozFold p fused a b K - RN p (RN p (RN p (RN p (ozFold p fused a b K *
        RN p (1 / (ozMod k : ℝ))) + magicM) - magicM) * ozMod k)) = r ∧
      r ≡ ∑ h ∈ range K, a h * b h [ZMOD ozMod k] ∧ 2 * |r| ≤ ozMod k + 3 := by
  obtain ⟨hm1, hm2, hodd⟩ := ozMod_k hk
  have e25 : (2 : ℤ) ^ 25 = 2 * 2 ^ 24 := by norm_num
  have hc : ∀ h < K, |a h * b h| ≤ (2 ^ 24 - 7) * (2 ^ 24 - 7) := fun h hh => by
    rw [abs_mul]
    have h1 : |a h| ≤ 2 ^ 24 - 7 := by have := ha h hh; linarith
    have h2 : |b h| ≤ 2 ^ 24 - 7 := by have := hb h hh; linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  refine ozFold_reduce p hp fused hc ?_ hm1 (by linarith) hodd
  have hK' : (K : ℤ) ≤ 32 := by exact_mod_cast hK
  calc (K : ℤ) * ((2 ^ 24 - 7) * (2 ^ 24 - 7)) ≤ 32 * ((2 ^ 24 - 7) * (2 ^ 24 - 7)) :=
        mul_le_mul_of_nonneg_right hK' (by norm_num)
    _ ≤ 2 ^ 53 - 2 ^ 25 := by norm_num

end ExpansionBounds
