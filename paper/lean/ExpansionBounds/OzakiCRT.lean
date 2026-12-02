import ExpansionBounds.OzakiDigits

/-!
# `ozaki`: residues, the CRT and its quotient

A residue is a chain of multiply-adds of integers and then `reduce`: exact, and congruent to the exact sum
(`ozFold_reduce`). Digit weights congruent to `c 2^{W j}` give `c` times the digits' integer (`ozDigits_congr`), and
residues `a_h ≡ c A_h`, `b_h ≡ B_h` give `c ∑ A_h B_h` (`ozProd_congr`). For pairwise coprime moduli `m_k`, with
`c_k (M/m_k) ≡ 1 (mod m_k)` and `y_k ≡ c_k X`, `M` divides `∑ y_k M/m_k - X` (`ozCrt_dvd`). The code's estimate of the
quotient, `q ← RN(RN(y_k RN(1/m_k)) + q)`, is within `(2Q^2 + 3Q) u` of `∑ y_k/m_k` (`ozQuot_err`), so for
`16 |X| ≤ M` its rounding to an integer is the exact quotient, at most `4Q` (`ozQuot_exact`). `W`-bit limbs of `N`
sum to `N` (`ozLimb_sum`). The moduli of the code are pairwise coprime odd numbers in `(2^{24}, 2^{25} - 17]`, of
product above `2^{449}` (quad-double, 18) and `2^{899}` (octo-double, 36) (`ozMod_facts`, `ozModQD_prod`,
`ozModOD_prod`).
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) [Prec_gt_0 p]

/-- a chain of `n` multiply-adds of integers, then the code's `reduce`: an integer congruent to the exact sum, with
`2|r| ≤ m + 3` -/
theorem ozFold_reduce (hp : p = 53) (fused : Bool) {a b : ℕ → ℤ} {n : ℕ} {c m : ℤ} (hc : ∀ i < n, |a i * b i| ≤ c)
    (hn : n * c ≤ 2 ^ 53 - 2 ^ 25) (hm1 : 2 ^ 24 < m) (hm2 : m ≤ 2 ^ 25) (hodd : m % 2 = 1) :
    ∃ r : ℤ, RN p (ozFold p fused a b n - RN p (RN p (RN p (RN p (ozFold p fused a b n * RN p (1 / (m : ℝ))) +
        magicM) - magicM) * m)) = r ∧ r ≡ ∑ i ∈ range n, a i * b i [ZMOD m] ∧ 2 * |r| ≤ m + 3 := by
  have h25 : (0 : ℤ) ≤ 2 ^ 25 := by positivity
  rw [ozFold_eq p hp fused hc (by linarith)]
  have hx : |∑ i ∈ range n, a i * b i| ≤ 2 ^ 53 - 2 ^ 25 := by
    calc |∑ i ∈ range n, a i * b i| ≤ ∑ i ∈ range n, |a i * b i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, c := sum_le_sum (fun i hi => hc i (mem_range.1 hi))
      _ = n * c := by simp
      _ ≤ _ := hn
  obtain ⟨q, hq, hr⟩ := ozReduce_spec p hp hx hm1 hm2 hodd
  exact ⟨_, hq, Int.modEq_of_dvd ⟨q, by ring⟩, hr⟩

/-- digit weights `pw_j ≡ c 2^{W j}`: the weighted digits are congruent to `c` times the digits' integer -/
theorem ozDigits_congr {n W : ℕ} {d pw : ℕ → ℤ} {c m : ℤ} (h : ∀ j < n, pw j ≡ c * 2 ^ (W * j) [ZMOD m]) :
    ∑ j ∈ range n, d j * pw j ≡ c * ∑ j ∈ range n, d j * 2 ^ (W * j) [ZMOD m] := by
  apply Int.modEq_of_dvd
  rw [mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  have := Int.ModEq.dvd (h j (mem_range.1 hj))
  have e : c * (d j * 2 ^ (W * j)) - d j * pw j = d j * (c * 2 ^ (W * j) - pw j) := by ring
  rw [e]
  exact Dvd.dvd.mul_left this _

/-- residues `a_h ≡ c A_h` and `b_h ≡ B_h`: the sum of their products is congruent to `c ∑ A_h B_h` -/
theorem ozProd_congr {K : ℕ} {a b A B : ℕ → ℤ} {c m : ℤ} (ha : ∀ h < K, a h ≡ c * A h [ZMOD m])
    (hb : ∀ h < K, b h ≡ B h [ZMOD m]) :
    ∑ h ∈ range K, a h * b h ≡ c * ∑ h ∈ range K, A h * B h [ZMOD m] := by
  apply Int.modEq_of_dvd
  rw [mul_sum, ← sum_sub_distrib]
  apply dvd_sum
  intro h hh
  have := ((ha h (mem_range.1 hh)).mul (hb h (mem_range.1 hh))).dvd
  rwa [mul_assoc] at this

/-- the CRT: for pairwise coprime moduli, `c_k (M/m_k) ≡ 1` and `y_k ≡ c_k X`, `M ∣ ∑ y_k M/m_k - X` -/
theorem ozCrt_dvd {Q : ℕ} {m c y : ℕ → ℤ} {X : ℤ} (hcop : ∀ i < Q, ∀ j < Q, i ≠ j → IsCoprime (m i) (m j))
    (hc : ∀ k < Q, c k * ∏ j ∈ (range Q).erase k, m j ≡ 1 [ZMOD m k])
    (hy : ∀ k < Q, y k ≡ c k * X [ZMOD m k]) :
    (∏ j ∈ range Q, m j) ∣ ∑ k ∈ range Q, y k * ∏ j ∈ (range Q).erase k, m j - X := by
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact hcop i (mem_range.1 hi) j (mem_range.1 hj) hij
  · intro i hi
    have hi' := mem_range.1 hi
    rw [← add_sum_erase _ _ hi]
    have h1 : m i ∣ ∑ k ∈ (range Q).erase i, y k * ∏ j ∈ (range Q).erase k, m j := by
      apply dvd_sum
      intro k hk
      apply Dvd.dvd.mul_left
      apply dvd_prod_of_mem
      rw [mem_erase] at hk ⊢
      exact ⟨fun h => hk.1 h.symm, hi⟩
    have h2 : m i ∣ y i * ∏ j ∈ (range Q).erase i, m j - X := by
      have e1 := Int.ModEq.dvd (hy i hi')
      have e2 := Int.ModEq.dvd (hc i hi')
      have e : y i * ∏ j ∈ (range Q).erase i, m j - X =
          -((c i * X - y i) * ∏ j ∈ (range Q).erase i, m j) - X * (1 - c i * ∏ j ∈ (range Q).erase i, m j) := by
        ring
      rw [e]
      exact dvd_sub (dvd_neg.2 (Dvd.dvd.mul_right e1 _)) (Dvd.dvd.mul_left e2 _)
    have := dvd_add h2 h1
    convert this using 1
    ring

/-- the code's estimate of the CRT quotient, `q ← RN(RN(y_k RN(1/m_k)) + q)` -/
noncomputable def ozQuot (y m : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => RN p (RN p ((y n : ℝ) * RN p (1 / (m n : ℝ))) + ozQuot y m n)

theorem ozRN_rel (z : ℝ) : |RN p z - z| ≤ u p * |z| :=
  (abs_RN_sub_le_us p z).trans (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _))

/-- for residues `|y_k| ≤ m_k`, the estimate is at most `4n` and within `(2n^2 + 3n) u` of `∑ y_k/m_k` -/
theorem ozQuot_err {y m : ℕ → ℤ} (n : ℕ) (hm : ∀ k < n, 0 < m k) (hy : ∀ k < n, |y k| ≤ m k)
    (hu : u p * (4 * n + 3) ≤ 1) :
    |ozQuot p y m n| ≤ 4 * n ∧ |ozQuot p y m n - ∑ k ∈ range n, (y k : ℝ) / m k| ≤ (2 * n ^ 2 + 3 * n) * u p := by
  induction n with
  | zero => simp [ozQuot]
  | succ n ih =>
    have hu0 := u_pos p
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at hu
    have hu1 : u p ≤ 1 / 7 := by nlinarith
    obtain ⟨hq, he⟩ := ih (fun k hk => hm k (by omega)) (fun k hk => hy k (by omega)) (by nlinarith)
    have hmn : (0 : ℝ) < m n := by exact_mod_cast hm n (by omega)
    have hyn : |(y n : ℝ)| ≤ m n := by exact_mod_cast hy n (by omega)
    rw [sum_range_succ, div_eq_mul_one_div]
    simp only [ozQuot]
    have hmw : (m n : ℝ) * (1 / m n) = 1 := by field_simp
    have hw0 : 0 < 1 / (m n : ℝ) := by positivity
    set w := 1 / (m n : ℝ)
    clear_value w
    set a := (y n : ℝ)
    set S := ∑ k ∈ range n, (y k : ℝ) / m k
    set q := ozQuot p y m n
    clear_value a S q
    -- `RN(1/m)` within `u/m`, the product within `3u` of `a/m`
    have hμ : |RN p w - w| ≤ u p * w := by have := ozRN_rel p w; rwa [abs_of_pos hw0] at this
    have haw : |a * w| ≤ 1 := by
      rw [abs_mul, abs_of_pos hw0]
      calc |a| * w ≤ m n * w := mul_le_mul_of_nonneg_right hyn hw0.le
        _ = 1 := hmw
    have haμ : |a * RN p w - a * w| ≤ u p := by
      rw [← mul_sub, abs_mul]
      calc |a| * |RN p w - w| ≤ m n * (u p * w) := mul_le_mul hyn hμ (abs_nonneg _) hmn.le
        _ = u p := by linear_combination (u p) * hmw
    have haμ2 : |a * RN p w| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (a * RN p w) (a * w)
      linarith
    have hz := ozRN_rel p (a * RN p w)
    set z := RN p (a * RN p w)
    clear_value z
    have hz1 : |z - a * w| ≤ 3 * u p := by
      have e : z - a * w = (z - a * RN p w) + (a * RN p w - a * w) := by ring
      rw [e]
      have := abs_add_le (z - a * RN p w) (a * RN p w - a * w)
      nlinarith [abs_nonneg (a * RN p w)]
    have hzb : |z| ≤ 1 + 3 * u p := by
      have := abs_sub_abs_le_abs_sub z (a * w)
      linarith
    have hs : |z + q| ≤ 1 + 3 * u p + 4 * n := (abs_add_le z q).trans (by linarith)
    have hr := ozRN_rel p (z + q)
    have hr2 : |RN p (z + q) - (z + q)| ≤ u p * (1 + 3 * u p + 4 * n) :=
      hr.trans (mul_le_mul_of_nonneg_left hs hu0.le)
    constructor
    · have := abs_sub_abs_le_abs_sub (RN p (z + q)) (z + q)
      push_cast
      nlinarith
    · have e : RN p (z + q) - (S + a * w) = (RN p (z + q) - (z + q)) + (z - a * w) + (q - S) := by ring
      rw [e]
      have h3 := abs_add_le (RN p (z + q) - (z + q) + (z - a * w)) (q - S)
      have h4 := abs_add_le (RN p (z + q) - (z + q)) (z - a * w)
      push_cast
      nlinarith

/-- the CRT quotient: for `|y_k| ≤ m_k`, at most 64 moduli and `16|X| ≤ M`, with `∑ y_k M/m_k - X = q M`, the code's
`round` of its estimate is `q` -/
theorem ozQuot_exact (hp : p = 53) {Q : ℕ} {y m : ℕ → ℤ} {X qs : ℤ} (hm : ∀ k < Q, 0 < m k)
    (hy : ∀ k < Q, |y k| ≤ m k) (hQ : Q ≤ 64) (hX : 16 * |X| ≤ ∏ j ∈ range Q, m j)
    (hq : ∑ k ∈ range Q, y k * ∏ j ∈ (range Q).erase k, m j - X = qs * ∏ j ∈ range Q, m j) :
    |ozQuot p y m Q| < 2 ^ 51 ∧ rndC p (ozQuot p y m Q) = qs ∧
      RN p (RN p (ozQuot p y m Q + magicM) - magicM) = qs ∧ |qs| ≤ 4 * Q := by
  have hu : u p = 2 ^ (-53 : ℤ) := by rw [u, hp]
  have hQR : (Q : ℝ) ≤ 64 := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  obtain ⟨hb, he⟩ := ozQuot_err p Q hm hy (by rw [hu]; norm_num; nlinarith)
  have hb51 : |ozQuot p y m Q| < 2 ^ 51 := by nlinarith
  have hE : (2 * (Q : ℝ) ^ 2 + 3 * Q) * u p ≤ 1 / 4 := by rw [hu]; norm_num; nlinarith
  -- `∑ y_k/m_k = qs + X/M`
  have hMpos : (0 : ℤ) < ∏ j ∈ range Q, m j := prod_pos (fun j hj => hm j (mem_range.1 hj))
  have hMR : (0 : ℝ) < ((∏ j ∈ range Q, m j : ℤ) : ℝ) := by exact_mod_cast hMpos
  have hsum : ∑ k ∈ range Q, (y k : ℝ) / m k = qs + X / ((∏ j ∈ range Q, m j : ℤ) : ℝ) := by
    have hk : ∀ k ∈ range Q, (y k : ℝ) / m k =
        ((y k * ∏ j ∈ (range Q).erase k, m j : ℤ) : ℝ) / ((∏ j ∈ range Q, m j : ℤ) : ℝ) := by
      intro k hk
      have hmk : (0 : ℝ) < m k := by exact_mod_cast hm k (mem_range.1 hk)
      rw [div_eq_div_iff hmk.ne' hMR.ne', ← mul_prod_erase _ _ hk]
      push_cast
      ring
    rw [sum_congr rfl hk, ← sum_div, ← Int.cast_sum, eq_add_of_sub_eq hq]
    field_simp
    push_cast
    ring
  have hXM : |(X : ℝ) / ((∏ j ∈ range Q, m j : ℤ) : ℝ)| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos hMR, div_le_iff₀ hMR]
    have : (16 : ℝ) * |(X : ℝ)| ≤ ((∏ j ∈ range Q, m j : ℤ) : ℝ) := by exact_mod_cast hX
    linarith
  rw [hsum] at he
  have hclose : |ozQuot p y m Q - qs| < 1 / 2 := by
    have e : ozQuot p y m Q - qs = (ozQuot p y m Q - (qs + X / ((∏ j ∈ range Q, m j : ℤ) : ℝ))) +
        X / ((∏ j ∈ range Q, m j : ℤ) : ℝ) := by ring
    rw [e]
    have := abs_add_le (ozQuot p y m Q - (qs + X / ((∏ j ∈ range Q, m j : ℤ) : ℝ)))
      (X / ((∏ j ∈ range Q, m j : ℤ) : ℝ))
    linarith
  have hr := rndC_err p hp (ozQuot p y m Q)
  have heq : rndC p (ozQuot p y m Q) = qs := by
    have h1 : |((rndC p (ozQuot p y m Q) - qs : ℤ) : ℝ)| < 1 := by
      push_cast
      have e : (rndC p (ozQuot p y m Q) : ℝ) - qs =
          -(ozQuot p y m Q - rndC p (ozQuot p y m Q)) + (ozQuot p y m Q - qs) := by ring
      rw [e]
      have := abs_add_le (-(ozQuot p y m Q - rndC p (ozQuot p y m Q))) (ozQuot p y m Q - qs)
      rw [abs_neg] at this
      linarith
    have h2 : |rndC p (ozQuot p y m Q) - qs| < 1 := by exact_mod_cast h1
    have := abs_lt.1 h2
    omega
  have hqs : |qs| ≤ 4 * Q := by
    have h1 : |(qs : ℝ)| < 4 * Q + 1 := by
      have := abs_sub_abs_le_abs_sub (qs : ℝ) (ozQuot p y m Q)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |qs| < 4 * Q + 1 := by exact_mod_cast h1
    exact Int.lt_add_one_iff.1 h2
  refine ⟨hb51, heq, ?_, hqs⟩
  rw [← rndC_code p hp hb51, heq]

/-- the `j`-th `W`-bit limb of `N` -/
def ozLimb (W N j : ℕ) : ℕ := N / 2 ^ (W * j) % 2 ^ W

/-- the first `n` limbs sum to `N mod 2^{W n}` -/
theorem ozLimb_sum (W N n : ℕ) : ∑ j ∈ range n, ozLimb W N j * 2 ^ (W * j) = N % 2 ^ (W * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, show W * (n + 1) = W * n + W by ring, pow_add, Nat.mod_mul, ozLimb]
    ring

/-- the limbs from `s` up of `N < 2^{W n}`: `N` less its residue mod `2^{W s}` -/
theorem ozLimb_hi (W N s n : ℕ) (hs : s ≤ n) (hN : N < 2 ^ (W * n)) :
    ∑ j ∈ Ico s n, (ozLimb W N j : ℤ) * 2 ^ (W * j) = N - (N % 2 ^ (W * s) : ℕ) := by
  have h1 := ozLimb_sum W N n
  have h2 := ozLimb_sum W N s
  rw [Nat.mod_eq_of_lt hN] at h1
  rw [← sum_range_add_sum_Ico _ hs] at h1
  have h1' : ((∑ j ∈ range s, ozLimb W N j * 2 ^ (W * j) + ∑ j ∈ Ico s n, ozLimb W N j * 2 ^ (W * j) : ℕ) : ℤ) =
      N := by rw [h1]
  push_cast at h1'
  rw [← h2]
  push_cast
  linarith

/-- the moduli of octo-double: the 36 largest primes at most `2^{25} - 17`, from the top -/
def ozModOD : List ℕ := [33554393, 33554383, 33554371, 33554347, 33554341, 33554317, 33554291, 33554273, 33554267,
  33554249, 33554239, 33554221, 33554201, 33554167, 33554159, 33554137, 33554123, 33554093, 33554083, 33554077,
  33554051, 33554021, 33554011, 33554009, 33553999, 33553991, 33553969, 33553967, 33553909, 33553901, 33553879,
  33553837, 33553799, 33553787, 33553771, 33553769]

/-- the `k`-th modulus -/
def ozMod (k : ℕ) : ℤ := (ozModOD.getD k 0 : ℤ)

theorem ozMod_gcd : ∀ i < 36, ∀ j < 36, i ≠ j → Nat.gcd (ozModOD.getD i 0) (ozModOD.getD j 0) = 1 := by
  decide +kernel

theorem ozMod_range : ∀ k < 36, 2 ^ 24 < ozModOD.getD k 0 ∧ ozModOD.getD k 0 ≤ 33554415 ∧
    ozModOD.getD k 0 % 2 = 1 := by
  decide +kernel

/-- the first `n` entries' product over their indices -/
theorem ozProd_getD (L : List ℕ) (n : ℕ) (hn : n ≤ L.length) :
    ∏ j ∈ range n, (L.getD j 0 : ℤ) = ((L.take n).prod : ℤ) := by
  induction L generalizing n with
  | nil => simp at hn; subst hn; simp
  | cons a L ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [prod_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.prod_cons]
      rw [ih n (by simp at hn; omega)]
      push_cast
      ring

theorem ozModQD_prod : 2 ^ 449 < (ozModOD.take 18).prod ∧ (ozModOD.take 18).prod < 2 ^ 450 := by decide +kernel

theorem ozModOD_prod : 2 ^ 899 < (ozModOD.take 36).prod ∧ (ozModOD.take 36).prod < 2 ^ 900 := by decide +kernel

/-- the facts on the first `Q ≤ 36` moduli that the scheme uses: pairwise coprime, odd, in `(2^{24}, 2^{25} - 17]`,
and their product -/
theorem ozMod_facts {Q : ℕ} (hQ : Q ≤ 36) :
    (∀ i < Q, ∀ j < Q, i ≠ j → IsCoprime (ozMod i) (ozMod j)) ∧
      (∀ k < Q, 2 ^ 24 < ozMod k ∧ ozMod k ≤ 2 ^ 25 - 17 ∧ ozMod k % 2 = 1) ∧
      ∏ j ∈ range Q, ozMod j = ((ozModOD.take Q).prod : ℤ) := by
  refine ⟨fun i hi j hj hij => ?_, fun k hk => ?_, ozProd_getD ozModOD Q (by simp [ozModOD]; omega)⟩
  · rw [Int.isCoprime_iff_gcd_eq_one, ozMod, ozMod, Int.gcd_natCast_natCast]
    exact ozMod_gcd i (by omega) j (by omega) hij
  · obtain ⟨h1, h2, h3⟩ := ozMod_range k (by omega)
    simp only [ozMod]
    have h2' : (ozModOD.getD k 0 : ℤ) ≤ 33554415 := by exact_mod_cast h2
    refine ⟨by exact_mod_cast h1, ?_, by exact_mod_cast h3⟩
    rw [show (2 : ℤ) ^ 25 - 17 = 33554415 by norm_num]
    exact h2'

end ExpansionBounds
