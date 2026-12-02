import ExpansionBounds.MullowCode

/-!
# `ozaki`: binary64 operations on integers

The scheme's binary64 operations act on integers. An integer of size at most `2^{53}` is a float (`F_int_le`), so a
product, a sum or a fused multiply-add of integers whose exact result is at most `2^{53}` rounds to itself
(`ozMadd_exact`), and so does a chain of them, fused or not (`ozFold_eq`). A level of the digit loop is exact at any
weight `2^w`, as in `step_exact` (`ozStep_exact`). The code's `reduce`, `x - rnd(x RN(1/m)) m` for an integer
`|x| ≤ 2^{53} - 2^{25}` and an odd `m ∈ (2^{24}, 2^{25}]`, is exact and returns `x - q m` with `2|x - q m| ≤ m + 3`
(`ozReduce_spec`): `RN(1/m)` and `RN(x RN(1/m))` err by at most `2^{-78}` and `2^{-25}` on their grids.
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) [Prec_gt_0 p]

theorem two_zpow53 : (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 := by norm_num

/-- an integer of size at most `2^{53}` rounds to itself at `p = 53` -/
theorem ozRN_int (hp : p = 53) {z : ℤ} (hz : |z| ≤ 2 ^ 53) : RN p (z : ℝ) = z := by
  apply RN_of_F p
  apply F_int_le p
  rw [hp, two_zpow53]
  exact_mod_cast hz

/-- `a b + c` for integers whose product and sum are at most `2^{53}`: one rounding or two give it exactly -/
theorem ozMadd_exact (hp : p = 53) {a b c : ℤ} (h1 : |a * b| ≤ 2 ^ 53) (h2 : |a * b + c| ≤ 2 ^ 53) :
    RN p ((a : ℝ) * b + c) = a * b + c ∧ RN p (RN p ((a : ℝ) * b) + c) = a * b + c := by
  have e1 := ozRN_int p hp h1
  have e2 := ozRN_int p hp h2
  push_cast at e1 e2
  exact ⟨e2, by rw [e1, e2]⟩

/-- the code's chain `s ← a_i b_i + s`, `i = 0, …, n - 1`, from `s = 0`: fused (one rounding) or not (two) -/
noncomputable def ozFold (fused : Bool) (a b : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => if fused then RN p ((a n : ℝ) * b n + ozFold fused a b n)
      else RN p (RN p ((a n : ℝ) * b n) + ozFold fused a b n)

/-- the chain is exact while each product is at most `c` and `n c ≤ 2^{53}` -/
theorem ozFold_eq (hp : p = 53) (fused : Bool) {a b : ℕ → ℤ} {n : ℕ} {c : ℤ} (hc : ∀ i < n, |a i * b i| ≤ c)
    (hn : n * c ≤ 2 ^ 53) : ozFold p fused a b n = ((∑ i ∈ range n, a i * b i : ℤ) : ℝ) := by
  have key : ∀ k ≤ n, ozFold p fused a b k = ((∑ i ∈ range k, a i * b i : ℤ) : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp [ozFold]
    | succ k ih =>
      intro hk
      have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc k (by omega))
      have hck : |a k * b k| ≤ c := hc k (by omega)
      have hkc : ((k : ℤ) + 1) * c ≤ 2 ^ 53 := le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hc0) hn
      have hsum : |∑ i ∈ range (k + 1), a i * b i| ≤ ((k : ℤ) + 1) * c := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ range (k + 1), |a i * b i| ≤ ∑ _i ∈ range (k + 1), c :=
              sum_le_sum fun i hi => hc i (by rw [mem_range] at hi; omega)
          _ = ((k : ℤ) + 1) * c := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have h1 : |a k * b k| ≤ 2 ^ 53 := by
        have hk0 : (0 : ℤ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have h2 : |a k * b k + ∑ i ∈ range k, a i * b i| ≤ 2 ^ 53 := by
        rw [add_comm, ← sum_range_succ]; exact hsum.trans hkc
      have e := ozMadd_exact p hp h1 h2
      rw [ozFold, ih (by omega), sum_range_succ]
      push_cast at e ⊢
      split_ifs
      · rw [e.1]; ring
      · rw [e.2]; ring
  exact key n le_rfl

/-- a level of the digit loop at weight `2^w`, as `step_exact`: with `y = rem 2^{-w}`, `|y| < 2^{51}` and `q = rnd(y)`,
the code's `RN(rem 2^{-w})` is `y` and `RN(rem - RN(q 2^w))` is `rem - q 2^w` -/
theorem ozStep_exact (hp : p = 53) {rem : ℝ} (hrem : F p rem) (w : ℕ) (hy : |rem / 2 ^ w| < 2 ^ 51) :
    RN p (rem * 2 ^ (-(w : ℤ))) = rem / 2 ^ w ∧
      RN p (rem - RN p (RN p (RN p (rem / 2 ^ w + magicM) - magicM) * 2 ^ w)) =
        rem - rndC p (rem / 2 ^ w) * 2 ^ w := by
  have hS : (0 : ℝ) < 2 ^ w := by positivity
  set y := rem / 2 ^ w with hydef
  have hey : rem * 2 ^ (-(w : ℤ)) = y := by
    rw [hydef, zpow_neg, zpow_natCast, div_eq_mul_inv]
  have hFy : F p y := by
    rw [← hey, mul_comm]
    exact F_zpow_mul p _ hrem
  refine ⟨by rw [hey, RN_of_F p hFy], ?_⟩
  rw [← rndC_code p hp hy]
  set q := rndC p y
  have hq := rndC_err p hp y
  have hFq : F p (q : ℝ) := by
    have : F p (RN p (RN p (y + magicM) - magicM)) := F_RN p _
    rwa [← rndC_code p hp hy] at this
  have hFqS : F p ((q : ℝ) * 2 ^ w) := by
    rw [mul_comm, ← zpow_natCast]
    exact F_zpow_mul p _ hFq
  rw [RN_of_F p hFqS]
  have hFd : F p (y - q) := by
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0, Int.cast_zero, sub_zero]; exact hFy
    have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by
      have : (1 : ℤ) ≤ |q| := Int.one_le_abs h0
      exact_mod_cast this
    rcases le_or_gt 1 |y| with hy1 | hy1
    · exact F_sub_of_near p hFy hFq (by rw [abs_sub_comm]; linarith)
    · have hq1' : |(q : ℝ)| ≤ 1 := by
        have : |(q : ℝ)| < 2 := by
          have := abs_sub_abs_le_abs_sub (q : ℝ) y
          rw [abs_sub_comm] at this
          linarith
        have h2 : |q| < 2 := by exact_mod_cast this
        have : |q| ≤ 1 := by omega
        exact_mod_cast this
      have h := F_sub_of_near p hFq hFy (by linarith)
      have := F_neg p h
      rwa [neg_sub] at this
  have e : rem - (q : ℝ) * 2 ^ w = 2 ^ (w : ℤ) * (y - q) := by
    rw [zpow_natCast, hydef]; field_simp
  rw [e, RN_of_F p (F_zpow_mul p _ hFd)]

/-- the code's `reduce`: for an integer `|x| ≤ 2^{53} - 2^{25}` and an odd `m ∈ (2^{24}, 2^{25}]`,
`RN(x - RN(rnd(RN(x RN(1/m))) m))` is `x - q m` for an integer `q`, with `2|x - q m| ≤ m + 3` -/
theorem ozReduce_spec (hp : p = 53) {x m : ℤ} (hx : |x| ≤ 2 ^ 53 - 2 ^ 25) (hm1 : 2 ^ 24 < m) (hm2 : m ≤ 2 ^ 25)
    (hodd : m % 2 = 1) :
    ∃ q : ℤ, RN p ((x : ℝ) - RN p (RN p (RN p (RN p ((x : ℝ) * RN p (1 / (m : ℝ))) + magicM) - magicM) * m)) =
        ((x - q * m : ℤ) : ℝ) ∧ 2 * |x - q * m| ≤ m + 3 := by
  have hmR : (2 : ℝ) ^ 24 < m := by exact_mod_cast hm1
  have hmR2 : (m : ℝ) ≤ 2 ^ 25 := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith [(by positivity : (0 : ℝ) < 2 ^ 24)]
  have hxR : |(x : ℝ)| ≤ 2 ^ 53 - 2 ^ 25 := by exact_mod_cast hx
  -- `RN(1/m)` within `2^{-78}` of `1/m ≤ 2^{-24}`
  have h1m : 1 / (m : ℝ) ≤ 2 ^ (-24 : ℤ) := by
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    exact one_div_le_one_div_of_le (by positivity) hmR.le
  have h1m0 : 0 < 1 / (m : ℝ) := by positivity
  have hmw : (m : ℝ) * (1 / m) = 1 := by field_simp
  -- `w = 1/m` as an atom
  set w := 1 / (m : ℝ)
  clear_value w
  have hμ : |RN p w - w| ≤ 2 ^ (-78 : ℤ) := by
    have h := RN_err_grid_le p (E := -77) (z := w) (by
      rw [abs_of_pos h1m0]
      calc w ≤ 2 ^ (-24 : ℤ) := h1m
        _ = 2 ^ ((-77 : ℤ) + p) := by rw [hp]; norm_num)
    calc _ ≤ (2 : ℝ) ^ (-77 : ℤ) / 2 := h
      _ = 2 ^ (-78 : ℤ) := by norm_num
  set μ := RN p w
  clear_value μ
  have hμle : |μ| ≤ 2 ^ (-24 : ℤ) + 2 ^ (-78 : ℤ) := by
    have := abs_sub_abs_le_abs_sub μ w
    rw [abs_of_pos h1m0] at this
    linarith
  -- `|x μ| < 2^{29}`, so `RN(x μ)` within `2^{-25}` of it
  have h29 : (2 : ℝ) ^ ((-24 : ℤ) + p) = 2 ^ 29 := by rw [hp]; norm_num
  have hxμ : |(x : ℝ) * μ| ≤ 2 ^ ((-24 : ℤ) + p) := by
    rw [abs_mul, h29]
    calc |(x : ℝ)| * |μ| ≤ (2 ^ 53 - 2 ^ 25) * (2 ^ (-24 : ℤ) + 2 ^ (-78 : ℤ)) :=
          mul_le_mul hxR hμle (abs_nonneg _) (by norm_num)
      _ ≤ 2 ^ 29 := by norm_num
  have hz : |RN p ((x : ℝ) * μ) - x * μ| ≤ 2 ^ (-25 : ℤ) := by
    have h := RN_err_grid_le p (E := -24) (z := (x : ℝ) * μ) hxμ
    calc _ ≤ (2 : ℝ) ^ (-24 : ℤ) / 2 := h
      _ = 2 ^ (-25 : ℤ) := by norm_num
  set z := RN p ((x : ℝ) * μ)
  clear_value z
  -- `z` within `2^{-24}` of `x/m`
  have hzx : |z - x * w| ≤ 2 ^ (-24 : ℤ) := by
    have e : z - x * w = (z - x * μ) + x * (μ - w) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have : |(x : ℝ)| * |μ - w| ≤ 2 ^ 53 * 2 ^ (-78 : ℤ) :=
      mul_le_mul (by linarith) hμ (abs_nonneg _) (by norm_num)
    have e2 : (2 : ℝ) ^ 53 * 2 ^ (-78 : ℤ) = 2 ^ (-25 : ℤ) := by norm_num
    have e3 : (2 : ℝ) ^ (-25 : ℤ) + 2 ^ (-25 : ℤ) = 2 ^ (-24 : ℤ) := by norm_num
    linarith
  have hz51 : |z| < 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub z ((x : ℝ) * μ)
    have : (2 : ℝ) ^ (-25 : ℤ) ≤ 1 := by norm_num
    rw [h29] at hxμ
    linarith
  obtain ⟨q, hq, hqe⟩ := magic_rnd p hp hz51
  -- `|x - q m| ≤ m/2 + 2`
  have hbound : |(x : ℝ) - q * m| ≤ m / 2 + 2 := by
    have e : (x : ℝ) - q * m = m * ((x * w - z) + (z - q)) := by linear_combination (-(x : ℝ)) * hmw
    rw [e, abs_mul, abs_of_pos hm0]
    have h1 : |(x : ℝ) * w - z| ≤ 2 ^ (-24 : ℤ) := by rw [abs_sub_comm]; exact hzx
    have h2 := abs_add_le ((x : ℝ) * w - z) (z - q)
    have h3 : (m : ℝ) * 2 ^ (-24 : ℤ) ≤ 2 := by
      calc (m : ℝ) * 2 ^ (-24 : ℤ) ≤ 2 ^ 25 * 2 ^ (-24 : ℤ) := by gcongr
        _ = 2 := by norm_num
    calc (m : ℝ) * |(x : ℝ) * w - z + (z - q)| ≤ m * (2 ^ (-24 : ℤ) + 1 / 2) := by
          exact mul_le_mul_of_nonneg_left (h2.trans (add_le_add h1 hqe)) hm0.le
      _ = m * 2 ^ (-24 : ℤ) + m / 2 := by ring
      _ ≤ m / 2 + 2 := by linarith
  have hint : 2 * |x - q * m| ≤ m + 3 := by
    have h' : 2 * |x - q * m| ≤ m + 4 := by
      have hc : ((x - q * m : ℤ) : ℝ) = (x : ℝ) - q * m := by rw [Int.cast_sub, Int.cast_mul]
      have hr : ((2 * |x - q * m| : ℤ) : ℝ) ≤ ((m + 4 : ℤ) : ℝ) := by
        rw [Int.cast_mul, Int.cast_abs, hc, Int.cast_add]
        push_cast
        linarith
      exact_mod_cast hr
    have key : ∀ t : ℤ, 2 * |t| ≤ m + 4 → 2 * |t| ≤ m + 3 := by
      intro t ht
      rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at ht ⊢ <;> omega
    exact key _ h'
  refine ⟨q, ?_, hint⟩
  -- the product `q m` and the difference are integers below `2^{53}`
  have hqm : |q * m| ≤ 2 ^ 53 := by
    have : |q * m| ≤ |x| + |x - q * m| := by
      have := abs_sub_abs_le_abs_sub (q * m) x
      rw [abs_sub_comm] at this
      linarith
    linarith
  have hd : |x - q * m| ≤ 2 ^ 53 := by linarith
  have e1 := ozRN_int p hp hqm
  have e2 := ozRN_int p hp hd
  push_cast at e1 e2
  rw [hq, e1, e2]
  push_cast
  ring

end ExpansionBounds
