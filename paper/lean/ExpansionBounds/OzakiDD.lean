import ExpansionBounds.NearestDDSpec
import ExpansionBounds.OzakiRound

/-!
# `ozaki` at double-double

`dd_matmul` with each of its dimensions from 128 up forms its entries by Ozaki scheme II in the format `Dd` of
`src/ozaki.rs`: two parts an entry, `B = 186`, 18 moduli, 8 digits of 24 bits for an entry and 23-bit digits for the
product, and an inner dimension up to `2^{16}`. What differs from quad-double is here. A product's residue is reduced
after every 32 terms (`ozLong`, `ozRes_long`), an entry of two parts loses at most 1 to its digits, and the pairs lie
46 bits apart (`ozJoin_dd`, `ozPairs_dd`), on which `renorm5` sums as `Ren_4` (`qdRenorm5_ren`). `OzakiDDRound.lean` has
the rounding and the bound of an entry.
-/

namespace ExpansionBounds

open Finset

set_option exponentiation.threshold 1000

variable (p : ℤ) [Prec_gt_0 p]

/-! ### The residues -/

/-- the code's `reduce` -/
noncomputable def ozReduceC (x : ℝ) (m : ℤ) : ℝ :=
  RN p (x - RN p (RN p (RN p (RN p (x * RN p (1 / (m : ℝ))) + magicM) - magicM) * m))

/-- the code's sum of `K` products of residues (`products_long`): multiply-adds, the sum reduced before every term whose
number is a positive multiple of 32 -/
noncomputable def ozLong (fused : Bool) (a b : ℕ → ℤ) (m : ℤ) : ℕ → ℝ
  | 0 => 0
  | h + 1 =>
    let s := ozLong fused a b m h
    let s := if h % 32 = 0 ∧ 0 < h then ozReduceC p s m else s
    if fused then RN p ((a h : ℝ) * b h + s) else RN p (RN p ((a h : ℝ) * b h) + s)

/-- a product's residue modulo `m_k` for any number of terms: exact, congruent to the sum, and `2|r| ≤ m_k + 3` -/
theorem ozRes_long (hp : p = 53) (fused : Bool) {K k : ℕ} (hk : k < 36) {a b : ℕ → ℤ}
    (ha : ∀ h < K, 2 * |a h| ≤ ozMod k + 3) (hb : ∀ h < K, 2 * |b h| ≤ ozMod k + 3) :
    ∃ r : ℤ, ozReduceC p (ozLong p fused a b (ozMod k) K) (ozMod k) = r ∧
      r ≡ ∑ h ∈ range K, a h * b h [ZMOD ozMod k] ∧ 2 * |r| ≤ ozMod k + 3 := by
  obtain ⟨hm1, hm2, hodd⟩ := ozMod_k hk
  have e25 : (2 : ℤ) ^ 25 = 2 * 2 ^ 24 := by norm_num
  have hred : ∀ z : ℤ, |z| ≤ 2 ^ 53 - 2 ^ 25 →
      ∃ r : ℤ, ozReduceC p (z : ℝ) (ozMod k) = r ∧ r ≡ z [ZMOD ozMod k] ∧ 2 * |r| ≤ ozMod k + 3 := by
    intro z hz
    obtain ⟨q, hq, hr⟩ := ozReduce_spec p hp hz hm1 (by linarith) hodd
    exact ⟨_, hq, Int.modEq_of_dvd ⟨q, by ring⟩, hr⟩
  -- `j` terms since the last reduction
  have key : ∀ n ≤ K, ∃ (z : ℤ) (j : ℕ), ozLong p fused a b (ozMod k) n = z ∧
      z ≡ ∑ h ∈ range n, a h * b h [ZMOD ozMod k] ∧ |z| ≤ 2 ^ 24 + j * (2 ^ 24 - 7) ^ 2 ∧ j ≤ 32 ∧
      n % 32 = j % 32 ∧ (n = 0 → j = 0) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨0, 0, by simp [ozLong], by simp, by norm_num, by norm_num, rfl, fun _ => rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨z, j, h1, h2, h3, h4, h5, h6⟩ := ih (by omega)
      have hab : |a n * b n| ≤ (2 ^ 24 - 7) ^ 2 := by
        have h7 : |a n| ≤ 2 ^ 24 - 7 := by have := ha n (by omega); linarith
        have h8 : |b n| ≤ 2 ^ 24 - 7 := by have := hb n (by omega); linarith
        rw [abs_mul, sq]
        exact mul_le_mul h7 h8 (abs_nonneg _) (by norm_num)
      have hj : (j : ℤ) ≤ 32 := by exact_mod_cast h4
      have hj0 : (0 : ℤ) ≤ j := Nat.cast_nonneg j
      -- the sum before the term, reduced or not
      obtain ⟨z', j', g1, g2, g3, g4, g5⟩ : ∃ (z' : ℤ) (j' : ℕ),
          (if n % 32 = 0 ∧ 0 < n then ozReduceC p (ozLong p fused a b (ozMod k) n) (ozMod k)
            else ozLong p fused a b (ozMod k) n) = z' ∧ z' ≡ ∑ h ∈ range n, a h * b h [ZMOD ozMod k] ∧
          |z'| ≤ 2 ^ 24 + j' * (2 ^ 24 - 7) ^ 2 ∧ j' ≤ 31 ∧ n % 32 = j' % 32 := by
        by_cases hc : n % 32 = 0 ∧ 0 < n
        · obtain ⟨r, r1, r2, r3⟩ := hred z (h3.trans (by nlinarith))
          refine ⟨r, 0, by rw [ite_eq_left hc, h1, r1], r2.trans h2, ?_, by norm_num, by simpa using hc.1⟩
          have : |r| ≤ 2 ^ 24 - 7 := by linarith
          push_cast
          linarith
        · refine ⟨z, j, by rw [ite_eq_right hc, h1], h2, h3, ?_, h5⟩
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · rw [h6 h0]
            norm_num
          · omega
      have hj' : (j' : ℤ) ≤ 31 := by exact_mod_cast g4
      have hj0' : (0 : ℤ) ≤ j' := Nat.cast_nonneg j'
      have hsum : |a n * b n + z'| ≤ 2 ^ 24 + ((j' + 1 : ℕ) : ℤ) * (2 ^ 24 - 7) ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        push_cast
        linarith
      have h53 : |a n * b n + z'| ≤ 2 ^ 53 := by
        have h7 : ((j' + 1 : ℕ) : ℤ) * (2 ^ 24 - 7) ^ 2 ≤ 32 * (2 ^ 24 - 7) ^ 2 :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
        have h8 : (2 : ℤ) ^ 24 + 32 * (2 ^ 24 - 7) ^ 2 ≤ 2 ^ 53 := by norm_num
        linarith
      obtain ⟨e1, e2⟩ := ozMadd_exact p hp (hab.trans (by norm_num)) h53
      refine ⟨a n * b n + z', j' + 1, ?_, ?_, hsum, by omega, by omega, by omega⟩
      · simp only [ozLong, g1]
        push_cast
        split_ifs
        · exact e1
        · exact e2
      · rw [sum_range_succ, add_comm]
        exact g2.add_right _
  obtain ⟨z, j, h1, h2, h3, h4, -, -⟩ := key K le_rfl
  have hj : (j : ℤ) ≤ 32 := by exact_mod_cast h4
  obtain ⟨r, r1, r2, r3⟩ := hred z (h3.trans (by nlinarith))
  exact ⟨r, by rw [h1, r1], r2.trans h2, r3⟩

/-- an operand's residue modulo `m_k` at double-double: 8 digits of at most `2 · 2^{23}` -/
theorem ozRes_operand_dd (hp : p = 53) (fused : Bool) {k : ℕ} (hk : k < 36) {d w : ℕ → ℤ}
    (hd : ∀ j < 8, |d j| ≤ 2 * 2 ^ 23) (hw : ∀ j < 8, 2 * |w j| ≤ ozMod k) :
    ∃ r : ℤ, ozReduceC p (ozFold p fused d w 8) (ozMod k) = r ∧
      r ≡ ∑ j ∈ range 8, d j * w j [ZMOD ozMod k] ∧ 2 * |r| ≤ ozMod k + 3 := by
  obtain ⟨hm1, hm2, hodd⟩ := ozMod_k hk
  have e25 : (2 : ℤ) ^ 25 = 2 * 2 ^ 24 := by norm_num
  have hc : ∀ j < 8, |d j * w j| ≤ 2 * 2 ^ 23 * 2 ^ 24 := fun j hj => by
    rw [abs_mul]
    have h2 : |w j| ≤ 2 ^ 24 := by have := hw j hj; linarith
    exact mul_le_mul (hd j hj) h2 (abs_nonneg _) (by positivity)
  exact ozFold_reduce p hp fused hc (by norm_num) hm1 (by linarith) hodd

omit [Prec_gt_0 p] in
/-- an entry of two parts `y_0, y_1` loses at most `1/2` of each to its digits, `r_q` what is left of `y_q` -/
theorem ozEntry_loss_dd {rnd : ℝ → ℤ} (hrnd : ∀ x, |x - rnd x| ≤ 1 / 2) {W t : ℕ} (hW : 1 ≤ W) (y0 y1 : ℝ) :
    |y0 + y1 - ((y0 - ozRem rnd W t y0 (t + 1)) + (y1 - ozRem rnd W t y1 (t + 1)))| ≤ 1 := by
  have h0 := (ozRem_loss hrnd hW t y0).1
  have h1 := (ozRem_loss hrnd hW t y1).1
  calc _ = |ozRem rnd W t y0 (t + 1) + ozRem rnd W t y1 (t + 1)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 := by linarith

omit [Prec_gt_0 p] in
/-- entries' integers at most `2^{186} + 2^{136}` and `K ≤ 2^{16}` give `|X| ≤ 2^{389}` -/
theorem ozX_dd {K : ℕ} (hK : K ≤ 2 ^ 16) {L U : ℕ → ℤ} (hL : ∀ h < K, |L h| ≤ 2 ^ 186 + 2 ^ 136)
    (hU : ∀ h < K, |U h| ≤ 2 ^ 186 + 2 ^ 136) : |∑ h ∈ range K, L h * U h| ≤ 2 ^ 389 := by
  have hK' : (K : ℤ) ≤ 2 ^ 16 := by exact_mod_cast hK
  calc |∑ h ∈ range K, L h * U h| ≤ ∑ h ∈ range K, |L h * U h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ range K, (2 ^ 186 + 2 ^ 136) ^ 2 := sum_le_sum fun h hh => by
        have hh' := mem_range.1 hh
        rw [abs_mul, sq]
        exact mul_le_mul (hL h hh') (hU h hh') (abs_nonneg _) (by positivity)
    _ = K * (2 ^ 186 + 2 ^ 136) ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ 2 ^ 16 * (2 ^ 186 + 2 ^ 136) ^ 2 := mul_le_mul_of_nonneg_right hK' (by positivity)
    _ ≤ 2 ^ 389 := by norm_num

/-! ### The join -/

/-- what double-double's join leaves out, at most `2^{183}(1 + 2^{-16})` -/
def ozDDD : ℤ := (18 * (2 ^ 24 - 7) + 72) * (2 ^ 138 - 1) + 2 ^ 160 * (2 ^ 23 + 1)

omit [Prec_gt_0 p] in
theorem ozDDD_le : (ozDDD : ℝ) ≤ 2 ^ 183 * (1 + 2 ^ (-16 : ℤ)) := by norm_num [ozDDD]

/-- double-double's join: 18 moduli, 14 slots from `s_0 = 6` of 23 bits, 5 pairs from the digit 8 (`2^{184}`), for
`|X| ≤ 2^{389}` -/
theorem ozJoin_dd (hp : p = 53) (fused : Bool) {c y : ℕ → ℤ} {X : ℤ}
    (hc : ∀ k < 18, c k * (ozMk 18 k : ℤ) ≡ 1 [ZMOD ozMod k])
    (hy : ∀ k < 18, 2 * |y k| ≤ ozMod k + 3) (hcong : ∀ k < 18, y k ≡ c k * X [ZMOD ozMod k])
    (hX : |X| ≤ 2 ^ 389) :
    ∃ q : ℤ, RN p (RN p (ozQuot p y ozMod 18 + magicM) - magicM) = q ∧ |q| ≤ 72 ∧
      (∀ n < 14, ozDigitC p 23 (ozSlotC p fused 18 23 6 y) (ozQpC p 18 23 6 q) n =
        ozDigit (rndC p) 23 (ozSlot 18 23 6 y q) n) ∧
      ∑ n ∈ Ico 12 14, ozDigit (rndC p) 23 (ozSlot 18 23 6 y q) n * 2 ^ (23 * n) +
        ozCarry (rndC p) 23 (ozSlot 18 23 6 y q) 14 * 2 ^ (23 * 14) = 0 ∧
      ∃ lost : ℤ, |lost| ≤ ozDDD ∧
        ∑ v ∈ range 5, ozPairC p 23 6 2 186 (ozDigitC p 23 (ozSlotC p fused 18 23 6 y) (ozQpC p 18 23 6 q)) v =
          ((X - lost : ℤ) : ℝ) * 2 ^ (-(2 * ((186 : ℤ) - 1))) := by
  have hM := ozModQD_prod
  rw [← ozMM_eq (by norm_num)] at hM
  have hMZ : (2 : ℤ) ^ 449 < (ozMM 18 : ℤ) := by exact_mod_cast hM.1
  obtain ⟨q, hq, hq4, hdig, htop, lost, hlost, hsum⟩ :=
    ozJoin_fmt p hp fused (Q := 18) (W := 23) (s0 := 6) (N := 14) (d0 := 2) (NC := 5) (B := 186)
      (A := (18 * (2 ^ 24 - 7) + 72) * (2 ^ 23 - 1)) (C := 2 ^ 30) (Xb := 2 ^ 389)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hM.2.trans (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by norm_num) hc hy hcong hX
  refine ⟨q, hq, by push_cast at hq4; linarith, hdig, htop, lost, ?_, hsum⟩
  have h : (2 ^ 23 - 1) * |lost| ≤ (2 ^ 23 - 1) * ozDDD := by
    refine hlost.trans (le_of_eq ?_)
    norm_num [ozDDD]
  exact le_of_mul_le_mul_left h (by norm_num)

/-- double-double's pairs, largest first: `c_m = k_m 2^{-2 - 46 m}` with `|k_m| ≤ 2^{45} + 2^{22}`, for digits of at most
`2^{22}` -/
theorem ozPairs_dd (hp : p = 53) {dig : ℕ → ℝ} {D : ℕ → ℤ} (hd : ∀ n < 14, dig n = D n)
    (hD : ∀ n, 2 * |D n| ≤ 2 ^ 23) (m : ℕ) (hm : m ≤ 4) :
    ozPairC p 23 6 2 186 dig (4 - m) =
        ((D (2 + 2 * (4 - m) + 1) * 2 ^ 23 + D (2 + 2 * (4 - m)) : ℤ) : ℝ) * 2 ^ ((-2 : ℤ) - 46 * (m : ℤ)) ∧
      |D (2 + 2 * (4 - m) + 1) * 2 ^ 23 + D (2 + 2 * (4 - m))| ≤ 2 ^ 45 + 2 ^ 22 := by
  constructor
  · unfold ozPairC
    rw [hd (2 + 2 * (4 - m) + 1) (by omega), hd (2 + 2 * (4 - m)) (by omega),
      ozPair_exact p hp (W := 23) (by norm_num) (hD (2 + 2 * (4 - m))) (hD (2 + 2 * (4 - m) + 1))]
    congr 2
    omega
  · have h1 := hD (2 + 2 * (4 - m) + 1)
    have h0 := hD (2 + 2 * (4 - m))
    calc |D (2 + 2 * (4 - m) + 1) * 2 ^ 23 + D (2 + 2 * (4 - m))|
        ≤ |D (2 + 2 * (4 - m) + 1)| * 2 ^ 23 + |D (2 + 2 * (4 - m))| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2 ^ 23)]
      _ ≤ 2 ^ 45 + 2 ^ 22 := by nlinarith

/-! ### `renorm5` on pairs `g` bits apart -/

/-- `renorm5` sums as `Ren_4` on parts `c_m`, multiples of `2^{a - gm}` and at most `A 2^{a - gm}`, `A + 1 ≤ 2^g` -/
theorem qdRenorm5_ren (hp : p = 53) {g a : ℤ} (hg : 0 ≤ g) {A : ℝ} (hA : A + 1 ≤ 2 ^ g) {c : ℕ → ℝ}
    (hF : ∀ m ≤ 4, F p (c m)) (hM : ∀ m : ℕ, m ≤ 4 → Mult (a - g * (m : ℤ)) (c m))
    (hc : ∀ m : ℕ, m ≤ 4 → |c m| ≤ A * 2 ^ (a - g * (m : ℤ))) : (qdRenorm5 p c).sum = (ren p 4 4 c).sum := by
  have hp1 : 1 < p := by rw [hp]; norm_num
  -- a partial sum one level up
  have hpart : ∀ {x s : ℝ} {E : ℤ}, |x| ≤ A * 2 ^ E → |s| ≤ 2 ^ E → |(twoSum p x s).1| ≤ 2 ^ (E + g) := by
    intro x s E hx hs
    show |RN p (x + s)| ≤ _
    refine abs_RN_le_of_F p (F_two_zpow p _) ?_
    have hE : (0 : ℝ) < 2 ^ E := zpow_pos (by norm_num) E
    rw [zpow_add₀ (by norm_num)]
    calc |x + s| ≤ |x| + |s| := abs_add_le _ _
      _ ≤ A * 2 ^ E + 2 ^ E := by linarith
      _ = 2 ^ E * (A + 1) := by ring
      _ ≤ 2 ^ E * 2 ^ g := mul_le_mul_of_nonneg_left hA hE.le
  have hZ : ∀ m : ℕ, m ≤ 4 → c m = 0 ∨ (2 : ℝ) ^ (a - g * (m : ℤ)) ≤ |c m| := fun m hm => by
    by_cases h0 : c m = 0
    · exact Or.inl h0
    · exact Or.inr (mult_abs_ge (hM m hm) h0)
  have F0 := hF 0 (by norm_num)
  have F1 := hF 1 (by norm_num)
  have F2 := hF 2 (by norm_num)
  have F3 := hF 3 (by norm_num)
  have F4 := hF 4 (by norm_num)
  have M0 := hM 0 (by norm_num)
  have M1 := hM 1 (by norm_num)
  have M2 := hM 2 (by norm_num)
  have M3 := hM 3 (by norm_num)
  have B0 := hc 0 (by norm_num)
  have B1 := hc 1 (by norm_num)
  have B2 := hc 2 (by norm_num)
  have B3 := hc 3 (by norm_num)
  have B4 := hc 4 (by norm_num)
  have Z0 := hZ 0 (by norm_num)
  have Z1 := hZ 1 (by norm_num)
  have Z2 := hZ 2 (by norm_num)
  have Z3 := hZ 3 (by norm_num)
  set s3 := (twoSum p (c 3) (c 4)).1 with hs3
  set s2 := (twoSum p (c 2) s3).1 with hs2
  set s1 := (twoSum p (c 1) s2).1 with hs1
  have b4 : |c 4| ≤ 2 ^ (a - g * ((3 : ℕ) : ℤ)) := by
    refine B4.trans ?_
    rw [show a - g * ((3 : ℕ) : ℤ) = a - g * ((4 : ℕ) : ℤ) + g by push_cast; ring, zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b3 : |s3| ≤ 2 ^ (a - g * ((2 : ℕ) : ℤ)) := by
    have := hpart B3 b4
    rwa [show a - g * ((3 : ℕ) : ℤ) + g = a - g * ((2 : ℕ) : ℤ) by push_cast; ring] at this
  have b2 : |s2| ≤ 2 ^ (a - g * ((1 : ℕ) : ℤ)) := by
    have := hpart B2 b3
    rwa [show a - g * ((2 : ℕ) : ℤ) + g = a - g * ((1 : ℕ) : ℤ) by push_cast; ring] at this
  have b1 : |s1| ≤ 2 ^ (a - g * ((0 : ℕ) : ℤ)) := by
    have := hpart B1 b2
    rwa [show a - g * ((1 : ℕ) : ℤ) + g = a - g * ((0 : ℕ) : ℤ) by push_cast; ring] at this
  have b0 : |(twoSum p (c 0) s1).1| ≤ 2 ^ (a - g * ((0 : ℕ) : ℤ) + g) := hpart B0 b1
  -- the first pass: each `FastTwoSum` has its first operand zero or at least the partial sum
  have h3 : c 3 = 0 ∨ |c 4| ≤ |c 3| := Z3.imp_right fun h => b4.trans h
  have h2 : c 2 = 0 ∨ |s3| ≤ |c 2| := Z2.imp_right fun h => b3.trans h
  have h1 : c 1 = 0 ∨ |s2| ≤ |c 1| := Z1.imp_right fun h => b2.trans h
  have h0 : c 0 = 0 ∨ |s1| ≤ |c 0| := Z0.imp_right fun h => b1.trans h
  push_cast at M0 M1 M2 M3 b0 b1 b2 b3
  -- the second pass: at step `j`, `v_0, …, v_j` are multiples of `2^{G_j}`, `G_j` the exponent of `s_j`'s ulp
  have Fs3 : F p s3 := F_twoSum_fst p _ _
  have Fs2 : F p s2 := F_twoSum_fst p _ _
  have Fs1 : F p s1 := F_twoSum_fst p _ _
  have hE : ∀ {x s : ℝ} {E : ℤ}, F p x → F p s → |(twoSum p x s).1| ≤ 2 ^ E →
      ∃ G ≤ E - 52, Mult G (twoSum p x s).1 ∧ |(twoSum p x s).2| < 2 ^ G := fun {x s E} hx hs h =>
    ozLevel p hp1 hx hs (E := E - 52) (by rw [show E - 52 + p - 1 = E by rw [hp]; ring]; exact h)
  obtain ⟨G3, hG3, M3s, L3⟩ := hE F3 F4 b3
  obtain ⟨G2, hG2, M2s, L2⟩ := hE F2 Fs3 b2
  obtain ⟨G1, hG1, M1s, L1⟩ := hE F1 Fs2 b1
  obtain ⟨G0, hG0, M0s, L0⟩ := hE F0 Fs1 b0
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
  exact qdRenorm5_sum p hp1 hF h3 h2 h1 h0 (G := G) hG

end ExpansionBounds
