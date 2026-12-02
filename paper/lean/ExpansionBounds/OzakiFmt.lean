import ExpansionBounds.OzakiBound

/-!
# `ozaki`: the CRT sum of quad-double and octo-double, and their constants

For the code's moduli, the first `Q` of `ozModOD`, residues `y_k ≡ c_k X` with `2|y_k| ≤ m_k + 3` and
`16 |X| ≤ M` (`ozJoin_fmt`): the code's quotient is the exact one, `|q| ≤ 4Q`; its slots, carries and digits in
binary64 are exact and the model's; the digits from `d_0 + 2 N_C` up and the last carry are zero; and its `N_C` pairs
of digits sum to `(X - lost) 2^{2 - 2B}`, with
`(2^W - 1)|lost| ≤ (2^W - 1)(Q(2^{24} - 7) + 4Q)(2^{W s_0} - 1) + 2^{W s_0} 2^{W-1} (2^{W d_0} - 1)`. Quad-double
(`Q = 18`, `W = 24`, `s_0 = 7`, 12 slots, `d_0 = 2`, `N_C = 5`, `B = 218`) and octo-double (`Q = 36`, `W = 23`,
`s_0 = 17`, 23 slots, `d_0 = 2`, `N_C = 10`, `B = 439`) meet its conditions for `|X| ≤ 2^{2B+6}` (`ozJoin_qd`,
`ozJoin_od`), and lose at most `ozDQD ≤ 2^{215}(1 + 2^{-18})` and `ozDOD ≤ 2^{436}(1 + 1/57100)`.

With the entries' losses `(P - 1)/2` and `c = 2^{B-1}(1 - 2^{-51})`, the T form is
`(P - 1) 2^{-B} T + 2^{-B-2}(1 + 1/57100) T`, and under the guard the S form is `(P - 3/4)(1 + 2^{-20}) 2^{10-B} S`,
for `K ≤ 32` (`ozaki_final`, `ozaki_qd`, `ozaki_od`).
-/

namespace ExpansionBounds

open Finset

set_option exponentiation.threshold 1000

/-- `M/m_k` for the first `Q` moduli -/
def ozMk (Q k : ℕ) : ℕ := ∏ j ∈ (range Q).erase k, ozModOD.getD j 0

/-- `M`, the product of the first `Q` moduli -/
def ozMM (Q : ℕ) : ℕ := ∏ j ∈ range Q, ozModOD.getD j 0

/-- the slot `s_0 + n` of the CRT sum, for residues `y_k` and the quotient `q` -/
def ozSlot (Q W s0 : ℕ) (y : ℕ → ℤ) (q : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range Q, y k * (ozLimb W (ozMk Q k) (s0 + n) : ℤ) - q * (ozLimb W (ozMM Q) (s0 + n) : ℤ)

/-- pairs of digits: `∑_{v < N_C} (D_{d_0+2v+1} 2^W + D_{d_0+2v}) 2^{W(d_0+2v)}` is the digits `d_0` to
`d_0 + 2N_C - 1` -/
theorem ozPairs_sum (W d0 NC : ℕ) (D : ℕ → ℤ) :
    ∑ v ∈ range NC, (D (d0 + 2 * v + 1) * 2 ^ W + D (d0 + 2 * v)) * 2 ^ (W * (d0 + 2 * v)) =
      ∑ n ∈ Ico d0 (d0 + 2 * NC), D n * 2 ^ (W * n) := by
  induction NC with
  | zero => simp
  | succ NC ih =>
    rw [sum_range_succ, ih, show d0 + 2 * (NC + 1) = d0 + 2 * NC + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega),
      show W * (d0 + 2 * NC + 1) = W * (d0 + 2 * NC) + W by ring, pow_add]
    ring

theorem ozMk_le {Q k : ℕ} (hk : k < Q) (hQ : Q ≤ 36) : ozMk Q k ≤ ozMM Q := by
  have h := mul_prod_erase (range Q) (fun j => ozModOD.getD j 0) (mem_range.2 hk)
  have h1 : 1 ≤ ozModOD.getD k 0 := by have := (ozMod_range k (by omega)).1; omega
  rw [ozMM, ← h, ozMk]
  exact Nat.le_mul_of_pos_left _ h1

variable (p : ℤ) [Prec_gt_0 p]

/-- the code's slot sum `s_n`: the residues times the limbs of `M/m_k`, multiply-added -/
noncomputable def ozSlotC (fused : Bool) (Q W s0 : ℕ) (y : ℕ → ℤ) (n : ℕ) : ℝ :=
  ozFold p fused y (fun k => (ozLimb W (ozMk Q k) (s0 + n) : ℤ)) Q

/-- the code's quotient term `RN(q μ_n)` -/
noncomputable def ozQpC (Q W s0 : ℕ) (q : ℝ) (n : ℕ) : ℝ := RN p (q * (ozLimb W (ozMM Q) (s0 + n) : ℝ))

/-- the code's pair `v` of digits, scaled by `2^{W (s_0 + d_0 + 2v) - 2(B - 1)}` -/
noncomputable def ozPairC (W s0 d0 : ℕ) (B : ℤ) (dig : ℕ → ℝ) (v : ℕ) : ℝ :=
  RN p (RN p (RN p (dig (d0 + 2 * v + 1) * 2 ^ W) + dig (d0 + 2 * v)) *
    2 ^ (((W * (s0 + d0 + 2 * v) : ℕ) : ℤ) - 2 * (B - 1)))

/-- the code's CRT sum for the first `Q` moduli: the quotient is exact, the slots, carries and digits are the model's,
the top digits and the last carry are zero, and the pairs sum to `(X - lost) 2^{2 - 2B}` -/
theorem ozJoin_fmt (hp : p = 53) (fused : Bool) {Q W s0 N d0 NC : ℕ} {B : ℤ} (hQ : Q ≤ 36) (hW3 : 3 ≤ W)
    (hW26 : W ≤ 26) (hEN : d0 + 2 * NC ≤ N) (hMN : ozMM Q < 2 ^ (W * (s0 + N))) {A C Xb : ℤ}
    (hA : Q * (2 ^ 24 - 7) * (2 ^ W - 1) + 4 * Q * (2 ^ W - 1) ≤ A) (hAC : 2 * (A + C) + 2 ^ W ≤ 2 ^ (W + 1) * C)
    (hC : 0 ≤ C) (h53 : A + C ≤ 2 ^ 53) (hXb : 16 * Xb ≤ ozMM Q)
    (hsmall : (2 ^ W - 1) * (Xb + (Q * (2 ^ 24 - 7) + 4 * Q) * (2 ^ (W * s0) - 1)) +
      2 ^ (W * s0) * (2 ^ (W - 1) * (2 ^ (W * (d0 + 2 * NC)) - 1)) <
        2 ^ (W * s0) * ((2 ^ W - 1) * 2 ^ (W * (d0 + 2 * NC))))
    {c y : ℕ → ℤ} {X : ℤ} (hc : ∀ k < Q, c k * (ozMk Q k : ℤ) ≡ 1 [ZMOD ozMod k])
    (hy : ∀ k < Q, 2 * |y k| ≤ ozMod k + 3) (hcong : ∀ k < Q, y k ≡ c k * X [ZMOD ozMod k]) (hX : |X| ≤ Xb) :
    ∃ q : ℤ, RN p (RN p (ozQuot p y ozMod Q + magicM) - magicM) = q ∧ |q| ≤ 4 * Q ∧
      (∀ n < N, ozDigitC p W (ozSlotC p fused Q W s0 y) (ozQpC p Q W s0 q) n =
        ozDigit (rndC p) W (ozSlot Q W s0 y q) n) ∧
      ∑ n ∈ Ico (d0 + 2 * NC) N, ozDigit (rndC p) W (ozSlot Q W s0 y q) n * 2 ^ (W * n) +
        ozCarry (rndC p) W (ozSlot Q W s0 y q) N * 2 ^ (W * N) = 0 ∧
      ∃ lost : ℤ, (2 ^ W - 1) * |lost| ≤ (2 ^ W - 1) * (Q * (2 ^ 24 - 7) + 4 * Q) * (2 ^ (W * s0) - 1) +
          2 ^ (W * s0) * (2 ^ (W - 1) * (2 ^ (W * d0) - 1)) ∧
        ∑ v ∈ range NC, ozPairC p W s0 d0 B (ozDigitC p W (ozSlotC p fused Q W s0 y) (ozQpC p Q W s0 q)) v =
          ((X - lost : ℤ) : ℝ) * 2 ^ (-(2 * (B - 1))) := by
  obtain ⟨hcop, hrange, -⟩ := ozMod_facts hQ
  have hMcast : ((ozMM Q : ℕ) : ℤ) = ∏ j ∈ range Q, ozMod j := by simp only [ozMM, ozMod, Nat.cast_prod]
  have hMkcast : ∀ k, ((ozMk Q k : ℕ) : ℤ) = ∏ j ∈ (range Q).erase k, ozMod j := by
    intro k; simp only [ozMk, ozMod, Nat.cast_prod]
  have hm0 : ∀ k < Q, 0 < ozMod k := fun k hk => by
    have := (hrange k hk).1; have : (0 : ℤ) < 2 ^ 24 := by positivity
    linarith
  have hyY : ∀ k < Q, |y k| ≤ 2 ^ 24 - 7 := fun k hk => by
    have h1 := hy k hk
    have h2 := (hrange k hk).2.1
    have : (2 : ℤ) ^ 25 = 2 * 2 ^ 24 := by norm_num
    linarith
  have hym : ∀ k < Q, |y k| ≤ ozMod k := fun k hk => by
    have h1 := hy k hk
    have h2 := (hrange k hk).1
    have : (3 : ℤ) < 2 ^ 24 := by norm_num
    linarith
  -- the CRT and its quotient
  obtain ⟨qs, hqs⟩ := ozCrt_dvd hcop (fun k hk => by rw [← hMkcast]; exact hc k hk) hcong
  have hM16 : 16 * |X| ≤ ∏ j ∈ range Q, ozMod j := by rw [← hMcast]; linarith
  obtain ⟨-, -, hq, hq4⟩ := ozQuot_exact p hp (qs := qs) hm0 hym (by omega) hM16 (by rw [hqs]; ring)
  refine ⟨qs, hq, hq4, ?_⟩
  have hXeq : X = ∑ k ∈ range Q, y k * (ozMk Q k : ℤ) - qs * (ozMM Q : ℤ) := by
    simp only [hMkcast, hMcast]; linarith
  -- sizes
  have hW1 : (0 : ℤ) ≤ 2 ^ W - 1 := by have : (1 : ℤ) ≤ 2 ^ W := one_le_pow₀ (by norm_num); linarith
  have hlim : ∀ N' j : ℕ, (0 : ℤ) ≤ (ozLimb W N' j : ℤ) ∧ (ozLimb W N' j : ℤ) ≤ 2 ^ W - 1 := by
    intro N' j
    have := Nat.mod_lt (N' / 2 ^ (W * j)) (by positivity : 0 < 2 ^ W)
    refine ⟨by positivity, ?_⟩
    have h : ozLimb W N' j + 1 ≤ 2 ^ W := this
    have h' : ((ozLimb W N' j + 1 : ℕ) : ℤ) ≤ ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hQ0 : (0 : ℤ) ≤ Q := Nat.cast_nonneg Q
  have hprod : ∀ k < Q, ∀ j, |y k * (ozLimb W (ozMk Q k) j : ℤ)| ≤ (2 ^ 24 - 7) * (2 ^ W - 1) := by
    intro k hk j
    rw [abs_mul, abs_of_nonneg (hlim _ _).1]
    exact mul_le_mul (hyY k hk) (hlim _ _).2 (hlim _ _).1 (by norm_num)
  have h4Q : 0 ≤ 4 * (Q : ℤ) * (2 ^ W - 1) := by positivity
  have hfold : (Q : ℤ) * ((2 ^ 24 - 7) * (2 ^ W - 1)) ≤ 2 ^ 53 := by linarith
  have hqp : ∀ j, |qs * (ozLimb W (ozMM Q) j : ℤ)| ≤ 4 * Q * (2 ^ W - 1) := by
    intro j
    rw [abs_mul, abs_of_nonneg (hlim _ _).1]
    exact mul_le_mul hq4 (hlim _ _).2 (hlim _ _).1 (by positivity)
  have hslot : ∀ n, |ozSlot Q W s0 y qs n| ≤ A := by
    intro n
    have h1 : |∑ k ∈ range Q, y k * (ozLimb W (ozMk Q k) (s0 + n) : ℤ)| ≤ Q * (2 ^ 24 - 7) * (2 ^ W - 1) := by
      calc _ ≤ ∑ k ∈ range Q, |y k * (ozLimb W (ozMk Q k) (s0 + n) : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range Q, (2 ^ 24 - 7) * (2 ^ W - 1) :=
            sum_le_sum fun k hk => hprod k (mem_range.1 hk) _
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have := abs_sub (∑ k ∈ range Q, y k * (ozLimb W (ozMk Q k) (s0 + n) : ℤ))
      (qs * (ozLimb W (ozMM Q) (s0 + n) : ℤ))
    have := hqp (s0 + n)
    rw [ozSlot]
    linarith
  -- the code's slots and quotient terms are integers
  have hs : ∀ n < N, ozSlotC p fused Q W s0 y n =
      ((∑ k ∈ range Q, y k * (ozLimb W (ozMk Q k) (s0 + n) : ℤ) : ℤ) : ℝ) := fun n _ =>
    ozFold_eq p hp fused (fun k hk => hprod k hk _) hfold
  have hqpC : ∀ n < N, ozQpC p Q W s0 (qs : ℝ) n = ((qs * (ozLimb W (ozMM Q) (s0 + n) : ℤ) : ℤ) : ℝ) := by
    intro n _
    have hb : |qs * (ozLimb W (ozMM Q) (s0 + n) : ℤ)| ≤ 2 ^ 53 := by linarith [hqp (s0 + n)]
    have := ozRN_int p hp hb
    push_cast at this ⊢
    exact this
  obtain ⟨-, hdig⟩ := ozCarryC_eq p hp hW3 (N := N) hs hqpC (fun n _ => hslot n) hAC hC h53
  set D := ozDigit (rndC p) W (ozSlot Q W s0 y qs) with hDdef
  have hdig' : ∀ n < N, ozDigitC p W (ozSlotC p fused Q W s0 y) (ozQpC p Q W s0 qs) n = (D n : ℝ) :=
    fun n hn => hdig n hn
  refine ⟨hdig', ?_⟩
  -- the value, the top and the loss
  have hrnd := rndC_err p hp
  have hD : ∀ n, 2 * |D n| ≤ 2 ^ W := fun n => ozDigit_le hrnd W _ n
  have hMk : ∀ k < Q, ozMk Q k < 2 ^ (W * (s0 + N)) := fun k hk => (ozMk_le hk hQ).trans_lt hMN
  have hsl := ozSlots_sum (Q := Q) (W := W) (s0 := s0) (N := N) y (ozMk Q) (ozMM Q) qs hMk hMN
  have htele : ∑ n ∈ range N, (∑ k ∈ range Q, y k * (ozLimb W (ozMk Q k) (s0 + n) : ℤ) -
      qs * (ozLimb W (ozMM Q) (s0 + n) : ℤ)) * 2 ^ (W * n) =
      ∑ n ∈ range N, D n * 2 ^ (W * n) + ozCarry (rndC p) W (ozSlot Q W s0 y qs) N * 2 ^ (W * N) :=
    ozCarry_tele (rndC p) W (ozSlot Q W s0 y qs) N
  rw [htele, ← hXeq] at hsl
  obtain ⟨Xlo, hXlo⟩ : ∃ Xlo, ∑ k ∈ range Q, y k * ((ozMk Q k % 2 ^ (W * s0) : ℕ) : ℤ) -
      qs * ((ozMM Q % 2 ^ (W * s0) : ℕ) : ℤ) = Xlo := ⟨_, rfl⟩
  rw [hXlo] at hsl
  have hlow := ozLow_le (Q := Q) y (ozMk Q) (ozMM Q) qs (R := 2 ^ (W * s0)) (by positivity) hyY
  rw [hXlo, Nat.cast_pow, Nat.cast_ofNat] at hlow
  have hlow' : |Xlo| ≤ (Q * (2 ^ 24 - 7) + 4 * Q) * (2 ^ (W * s0) - 1) := by
    refine hlow.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    have : (1 : ℤ) ≤ 2 ^ (W * s0) := one_le_pow₀ (by norm_num)
    linarith
  have hsmall' : (2 ^ W - 1) * (|X| + |Xlo|) + 2 ^ (W * s0) * (2 ^ (W - 1) * (2 ^ (W * (d0 + 2 * NC)) - 1)) <
      2 ^ (W * s0) * ((2 ^ W - 1) * 2 ^ (W * (d0 + 2 * NC))) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hX hlow') hW1
    linarith
  obtain ⟨htop, hkeep⟩ := ozKeep (by omega) hEN (fun n _ => hD n) hsl.symm hsmall'
  refine ⟨htop, Xlo + 2 ^ (W * s0) * ∑ n ∈ range d0, D n * 2 ^ (W * n), ?_, ?_⟩
  · have hd := ozDigs_le (N := d0) (by omega : 1 ≤ W) (fun n _ => hD n)
    have hs0 : (0 : ℤ) < 2 ^ (W * s0) := by positivity
    calc (2 ^ W - 1) * |Xlo + 2 ^ (W * s0) * ∑ n ∈ range d0, D n * 2 ^ (W * n)|
        ≤ (2 ^ W - 1) * (|Xlo| + 2 ^ (W * s0) * |∑ n ∈ range d0, D n * 2 ^ (W * n)|) := by
          apply mul_le_mul_of_nonneg_left _ hW1
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hs0]
      _ = (2 ^ W - 1) * |Xlo| + 2 ^ (W * s0) * ((2 ^ W - 1) * |∑ n ∈ range d0, D n * 2 ^ (W * n)|) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hlow' hW1
          have := mul_le_mul_of_nonneg_left hd hs0.le
          linarith
  · -- the code's pairs
    have hpair : ∀ v < NC, ozPairC p W s0 d0 B (ozDigitC p W (ozSlotC p fused Q W s0 y) (ozQpC p Q W s0 qs)) v =
        (((D (d0 + 2 * v + 1) * 2 ^ W + D (d0 + 2 * v)) * 2 ^ (W * (d0 + 2 * v)) : ℤ) : ℝ) *
          (2 ^ (W * s0) * 2 ^ (-(2 * (B - 1)))) := by
      intro v hv
      rw [ozPairC, hdig' (d0 + 2 * v + 1) (by omega), hdig' (d0 + 2 * v) (by omega),
        ozPair_exact p hp hW26 (hD _) (hD _)]
      rw [show (((W * (s0 + d0 + 2 * v) : ℕ) : ℤ) - 2 * (B - 1)) =
          ((W * s0 : ℕ) : ℤ) + ((W * (d0 + 2 * v) : ℕ) : ℤ) + -(2 * (B - 1)) by push_cast; ring]
      rw [zpow_add₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
      push_cast
      ring
    rw [sum_congr rfl fun v hv => hpair v (mem_range.1 hv), ← sum_mul, ← Int.cast_sum, ozPairs_sum]
    have hsplit : ∑ n ∈ range d0, D n * 2 ^ (W * n) + ∑ n ∈ Ico d0 (d0 + 2 * NC), D n * 2 ^ (W * n) =
        ∑ n ∈ range (d0 + 2 * NC), D n * 2 ^ (W * n) := sum_range_add_sum_Ico _ (by omega)
    have hXv : X - (Xlo + 2 ^ (W * s0) * ∑ n ∈ range d0, D n * 2 ^ (W * n)) =
        2 ^ (W * s0) * ∑ n ∈ Ico d0 (d0 + 2 * NC), D n * 2 ^ (W * n) := by
      rw [hkeep, ← hsplit]; ring
    rw [hXv]
    push_cast
    ring

theorem ozMM_eq {Q : ℕ} (hQ : Q ≤ 36) : ozMM Q = (ozModOD.take Q).prod := by
  have h := ozProd_getD ozModOD Q (by simp [ozModOD]; omega)
  have h2 : ((ozMM Q : ℕ) : ℤ) = ∏ j ∈ range Q, (ozModOD.getD j 0 : ℤ) := by simp only [ozMM, Nat.cast_prod]
  exact_mod_cast h2.trans h

/-- what quad-double's join leaves out, at most `2^{215}(1 + 2^{-18})` -/
def ozDQD : ℤ := (18 * (2 ^ 24 - 7) + 72) * (2 ^ 168 - 1) + 2 ^ 191 * (2 ^ 24 + 1)

/-- what octo-double's join leaves out, at most `2^{436}(1 + 1/57100)` -/
def ozDOD : ℤ := (36 * (2 ^ 24 - 7) + 144) * (2 ^ 391 - 1) + 2 ^ 413 * (2 ^ 23 + 1)

theorem ozDQD_le : (ozDQD : ℝ) ≤ 2 ^ 215 * (1 + 2 ^ (-18 : ℤ)) := by norm_num [ozDQD]

theorem ozDOD_le : (ozDOD : ℝ) ≤ 2 ^ 436 * (1 + 1 / 57100) := by norm_num [ozDOD]

/-- quad-double's join: 18 moduli, 12 slots from `s_0 = 7` of 24 bits, 5 pairs from the digit 9 (`2^{216}`), for
`|X| ≤ 2^{442}` -/
theorem ozJoin_qd (hp : p = 53) (fused : Bool) {c y : ℕ → ℤ} {X : ℤ}
    (hc : ∀ k < 18, c k * (ozMk 18 k : ℤ) ≡ 1 [ZMOD ozMod k])
    (hy : ∀ k < 18, 2 * |y k| ≤ ozMod k + 3) (hcong : ∀ k < 18, y k ≡ c k * X [ZMOD ozMod k])
    (hX : |X| ≤ 2 ^ 442) :
    ∃ q : ℤ, RN p (RN p (ozQuot p y ozMod 18 + magicM) - magicM) = q ∧ |q| ≤ 72 ∧
      (∀ n < 12, ozDigitC p 24 (ozSlotC p fused 18 24 7 y) (ozQpC p 18 24 7 q) n =
        ozDigit (rndC p) 24 (ozSlot 18 24 7 y q) n) ∧
      ozCarry (rndC p) 24 (ozSlot 18 24 7 y q) 12 = 0 ∧
      ∃ lost : ℤ, |lost| ≤ ozDQD ∧
        ∑ v ∈ range 5, ozPairC p 24 7 2 218 (ozDigitC p 24 (ozSlotC p fused 18 24 7 y) (ozQpC p 18 24 7 q)) v =
          ((X - lost : ℤ) : ℝ) * 2 ^ (-(2 * ((218 : ℤ) - 1))) := by
  have hM := ozModQD_prod
  rw [← ozMM_eq (by norm_num)] at hM
  have hMZ : (2 : ℤ) ^ 449 < (ozMM 18 : ℤ) := by exact_mod_cast hM.1
  obtain ⟨q, hq, hq4, hdig, htop, lost, hlost, hsum⟩ :=
    ozJoin_fmt p hp fused (Q := 18) (W := 24) (s0 := 7) (N := 12) (d0 := 2) (NC := 5) (B := 218)
      (A := (18 * (2 ^ 24 - 7) + 72) * (2 ^ 24 - 1)) (C := 2 ^ 30) (Xb := 2 ^ 442)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hM.2.trans (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by norm_num) hc hy hcong hX
  refine ⟨q, hq, by push_cast at hq4; linarith, hdig, ?_, lost, ?_, hsum⟩
  · simpa using htop
  · have h : (2 ^ 24 - 1) * |lost| ≤ (2 ^ 24 - 1) * ozDQD := by
      refine hlost.trans (le_of_eq ?_)
      norm_num [ozDQD]
    exact le_of_mul_le_mul_left h (by norm_num)

/-- octo-double's join: 36 moduli, 23 slots from `s_0 = 17` of 23 bits, 10 pairs from the digit 19 (`2^{437}`), for
`|X| ≤ 2^{884}` -/
theorem ozJoin_od (hp : p = 53) (fused : Bool) {c y : ℕ → ℤ} {X : ℤ}
    (hc : ∀ k < 36, c k * (ozMk 36 k : ℤ) ≡ 1 [ZMOD ozMod k])
    (hy : ∀ k < 36, 2 * |y k| ≤ ozMod k + 3) (hcong : ∀ k < 36, y k ≡ c k * X [ZMOD ozMod k])
    (hX : |X| ≤ 2 ^ 884) :
    ∃ q : ℤ, RN p (RN p (ozQuot p y ozMod 36 + magicM) - magicM) = q ∧ |q| ≤ 144 ∧
      (∀ n < 23, ozDigitC p 23 (ozSlotC p fused 36 23 17 y) (ozQpC p 36 23 17 q) n =
        ozDigit (rndC p) 23 (ozSlot 36 23 17 y q) n) ∧
      ozDigit (rndC p) 23 (ozSlot 36 23 17 y q) 22 * 2 ^ (23 * 22) +
        ozCarry (rndC p) 23 (ozSlot 36 23 17 y q) 23 * 2 ^ (23 * 23) = 0 ∧
      ∃ lost : ℤ, |lost| ≤ ozDOD ∧
        ∑ v ∈ range 10, ozPairC p 23 17 2 439 (ozDigitC p 23 (ozSlotC p fused 36 23 17 y) (ozQpC p 36 23 17 q)) v =
          ((X - lost : ℤ) : ℝ) * 2 ^ (-(2 * ((439 : ℤ) - 1))) := by
  have hM := ozModOD_prod
  rw [← ozMM_eq (by norm_num)] at hM
  have hMZ : (2 : ℤ) ^ 899 < (ozMM 36 : ℤ) := by exact_mod_cast hM.1
  obtain ⟨q, hq, hq4, hdig, htop, lost, hlost, hsum⟩ :=
    ozJoin_fmt p hp fused (Q := 36) (W := 23) (s0 := 17) (N := 23) (d0 := 2) (NC := 10) (B := 439)
      (A := (36 * (2 ^ 24 - 7) + 144) * (2 ^ 23 - 1)) (C := 2 ^ 30) (Xb := 2 ^ 884)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (hM.2.trans (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by norm_num) hc hy hcong hX
  refine ⟨q, hq, by push_cast at hq4; linarith, hdig, ?_, lost, ?_, hsum⟩
  · simpa [Finset.sum_Ico_eq_sum_range] using htop
  · have h : (2 ^ 23 - 1) * |lost| ≤ (2 ^ 23 - 1) * ozDOD := by
      refine hlost.trans (le_of_eq ?_)
      norm_num [ozDOD]
    exact le_of_mul_le_mul_left h (by norm_num)

/-- the T form, and under the guard the S form, of an entry's error before the rounding to the format, for
`K ≤ 32`, entries within `η = 2^{-51}` of their leading parts, from per-format bounds `t_T` and `t_S` on the
constants; `hLm` and `hUm` force `Lm, Um > 0`, so a zero row of `L` or column of `U` is left out -/
theorem ozaki_final (hp : p = 53) {K : ℕ} (hK : K ≤ 32) {l u L U : ℕ → ℝ} {s s' Lm Um Xt α c Δ tT : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hc : 0 < c) (hα : 0 ≤ α) (hΔ : 0 ≤ Δ)
    (hL : ∀ h < K, |s * l h - L h| ≤ α) (hU : ∀ h < K, |s' * u h - U h| ≤ α)
    (hLm : c ≤ s * Lm) (hUm : c ≤ s' * Um) (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    (hX : |Xt - ∑ h ∈ range K, L h * U h| ≤ Δ) (hT : α / c + (Δ + 32 * α ^ 2) / (2 * c ^ 2) ≤ tT) :
    |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤
        tT * (Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) ∧
      ∀ {l0 u0 : ℕ → ℝ} {rmax cmax tS : ℝ},
        (∀ h < K, |l h| ≤ (1 + 2 ^ (-51 : ℤ)) * |l0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |l0 h| ≤ |l h|) →
        (∀ h < K, |u h| ≤ (1 + 2 ^ (-51 : ℤ)) * |u0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |u0 h| ≤ |u h|) →
        Lm ≤ (1 + 2 ^ (-51 : ℤ)) * rmax → Um ≤ (1 + 2 ^ (-51 : ℤ)) * cmax → 0 ≤ rmax → 0 ≤ cmax →
        RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
          2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K →
        (α / c + (Δ + 32 * α ^ 2) / (2 * c ^ 2)) * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) ≤
          tS * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2) →
        |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤ tS * ∑ h ∈ range K, |l h * u h| := by
  have hb := ozT_bound hs hs' hc hα hΔ hL hU hLm hUm hLs hUs hX
  have hLm0 : 0 ≤ Lm := (mul_nonneg_iff_of_pos_left hs).1 (hc.le.trans hLm)
  have hUm0 : 0 ≤ Um := (mul_nonneg_iff_of_pos_left hs').1 (hc.le.trans hUm)
  have hT0 : 0 ≤ Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h| :=
    add_nonneg (mul_nonneg hLm0 (sum_nonneg fun h _ => abs_nonneg _))
      (mul_nonneg hUm0 (sum_nonneg fun h _ => abs_nonneg _))
  have hK' : (K : ℝ) ≤ 32 := by exact_mod_cast hK
  have hF : α / c + (Δ + K * α ^ 2) / (2 * c ^ 2) ≤ α / c + (Δ + 32 * α ^ 2) / (2 * c ^ 2) := by
    have : (K : ℝ) * α ^ 2 ≤ 32 * α ^ 2 := mul_le_mul_of_nonneg_right hK' (by positivity)
    have : (Δ + K * α ^ 2) / (2 * c ^ 2) ≤ (Δ + 32 * α ^ 2) / (2 * c ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hb' := hb.trans (mul_le_mul_of_nonneg_right hF hT0)
  refine ⟨hb'.trans (mul_le_mul_of_nonneg_right hT hT0), ?_⟩
  intro l0 u0 rmax cmax tS hl hu hLm' hUm' hr hcm hguard hS
  have hu53 : ExpansionBounds.u p = 2 ^ (-53 : ℤ) := by rw [ExpansionBounds.u, hp]
  have hη : (0 : ℝ) ≤ 2 ^ (-51 : ℤ) := by positivity
  have hη1 : (2 : ℝ) ^ (-51 : ℤ) ≤ 1 := by norm_num
  have hg := ozGuard p (by rw [hu53]; norm_num) hη hη1 hl hu hLm' hUm' hr hcm hguard
  rw [hu53] at hg
  set F := α / c + (Δ + 32 * α ^ 2) / (2 * c ^ 2)
  set T := Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|
  set S := ∑ h ∈ range K, |l h * u h|
  have hF0 : 0 ≤ F := by positivity
  have hS0 : 0 ≤ S := sum_nonneg fun h _ => abs_nonneg _
  -- `(1 - u)^{34} ≤ (1 - u)^{K+2}` and `(1 + u)^{K+1} ≤ (1 + u)^{33}`
  have hz : (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34 ≤ (1 - 2 ^ (-53 : ℤ)) ^ (K + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hy : (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (K + 1) ≤ (1 + 2 ^ (-53 : ℤ)) ^ 33 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hZ0 : 0 < (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34 := pow_pos (by norm_num) _
  have hE0 : 0 < (1 - (2 : ℝ) ^ (-51 : ℤ)) ^ 2 := pow_pos (by norm_num) _
  have hE20 : 0 ≤ (1 + (2 : ℝ) ^ (-51 : ℤ)) ^ 2 := by positivity
  set ZK := (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ (K + 2)
  set YK := (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ (K + 1)
  set Z := (1 - (2 : ℝ) ^ (-53 : ℤ)) ^ 34
  set Y := (1 + (2 : ℝ) ^ (-53 : ℤ)) ^ 33
  set E1 := (1 - (2 : ℝ) ^ (-51 : ℤ)) ^ 2
  set E2 := (1 + (2 : ℝ) ^ (-51 : ℤ)) ^ 2
  clear_value ZK YK Z Y E1 E2 F T S
  have a1 : Z * E1 * T ≤ ZK * E1 * T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hE0.le) hT0
  have a2 : 2 ^ 10 * E2 * YK * S ≤ 2 ^ 10 * E2 * Y * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) hS0
  have h1 : Z * E1 * T ≤ 2 ^ 10 * E2 * Y * S := a1.trans (hg.trans a2)
  have h2 : F * T * (Z * E1) ≤ tS * S * (Z * E1) :=
    calc F * T * (Z * E1) = F * (Z * E1 * T) := by ring
      _ ≤ F * (2 ^ 10 * E2 * Y * S) := mul_le_mul_of_nonneg_left h1 hF0
      _ = F * (2 ^ 10 * E2 * Y) * S := by ring
      _ ≤ tS * (Z * E1) * S := mul_le_mul_of_nonneg_right hS hS0
      _ = tS * S * (Z * E1) := by ring
  exact hb'.trans (le_of_mul_le_mul_right h2 (mul_pos hZ0 hE0))

/-- quad-double: an entry errs, before the rounding to the format, by at most `3 · 2^{-218} T + 2^{-220}(1 +
1/57100) T`, and under the guard by at most `(13/4)(1 + 2^{-20}) 2^{-208} S`, for a row of `L` and a column of `U`
that are not zero; at a zero one `hLm` or `hUm` fails, `X = 0`, and the code returns an exact zero -/
theorem ozaki_qd (hp : p = 53) {K : ℕ} (hK : K ≤ 32) {l u L U : ℕ → ℝ} {s s' Lm Um Xt : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hL : ∀ h < K, |s * l h - L h| ≤ 3 / 2) (hU : ∀ h < K, |s' * u h - U h| ≤ 3 / 2)
    (hLm : 2 ^ 217 * (1 - 2 ^ (-51 : ℤ)) ≤ s * Lm) (hUm : 2 ^ 217 * (1 - 2 ^ (-51 : ℤ)) ≤ s' * Um)
    (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    (hX : |Xt - ∑ h ∈ range K, L h * U h| ≤ ozDQD) :
    |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤
        (3 * 2 ^ (-218 : ℤ) + 2 ^ (-220 : ℤ) * (1 + 1 / 57100)) *
          (Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) ∧
      ∀ {l0 u0 : ℕ → ℝ} {rmax cmax : ℝ},
        (∀ h < K, |l h| ≤ (1 + 2 ^ (-51 : ℤ)) * |l0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |l0 h| ≤ |l h|) →
        (∀ h < K, |u h| ≤ (1 + 2 ^ (-51 : ℤ)) * |u0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |u0 h| ≤ |u h|) →
        Lm ≤ (1 + 2 ^ (-51 : ℤ)) * rmax → Um ≤ (1 + 2 ^ (-51 : ℤ)) * cmax → 0 ≤ rmax → 0 ≤ cmax →
        RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
          2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K →
        |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤
          13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) * ∑ h ∈ range K, |l h * u h| := by
  have hD : (0 : ℝ) ≤ ozDQD := by norm_num [ozDQD]
  obtain ⟨hT, hS⟩ := ozaki_final p hp hK (α := 3 / 2) (c := 2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) (Δ := ozDQD)
    (tT := 3 * 2 ^ (-218 : ℤ) + 2 ^ (-220 : ℤ) * (1 + 1 / 57100)) hs hs' (by positivity) (by norm_num) hD hL hU
    hLm hUm hLs hUs hX (by norm_num [ozDQD])
  exact ⟨hT, fun hl hu hLm' hUm' hr hcm hg =>
    hS (tS := 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ)) hl hu hLm' hUm' hr hcm hg (by norm_num [ozDQD])⟩

/-- octo-double: an entry errs, before the rounding to the format, by at most `7 · 2^{-439} T + 2^{-441}(1 +
1/57100) T`, and under the guard by at most `(29/4)(1 + 2^{-20}) 2^{-429} S`, for a row of `L` and a column of `U`
that are not zero; at a zero one `hLm` or `hUm` fails, `X = 0`, and the code returns an exact zero -/
theorem ozaki_od (hp : p = 53) {K : ℕ} (hK : K ≤ 32) {l u L U : ℕ → ℝ} {s s' Lm Um Xt : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hL : ∀ h < K, |s * l h - L h| ≤ 7 / 2) (hU : ∀ h < K, |s' * u h - U h| ≤ 7 / 2)
    (hLm : 2 ^ 438 * (1 - 2 ^ (-51 : ℤ)) ≤ s * Lm) (hUm : 2 ^ 438 * (1 - 2 ^ (-51 : ℤ)) ≤ s' * Um)
    (hLs : Lm ≤ ∑ h ∈ range K, |l h|) (hUs : Um ≤ ∑ h ∈ range K, |u h|)
    (hX : |Xt - ∑ h ∈ range K, L h * U h| ≤ ozDOD) :
    |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤
        (7 * 2 ^ (-439 : ℤ) + 2 ^ (-441 : ℤ) * (1 + 1 / 57100)) *
          (Lm * ∑ h ∈ range K, |u h| + Um * ∑ h ∈ range K, |l h|) ∧
      ∀ {l0 u0 : ℕ → ℝ} {rmax cmax : ℝ},
        (∀ h < K, |l h| ≤ (1 + 2 ^ (-51 : ℤ)) * |l0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |l0 h| ≤ |l h|) →
        (∀ h < K, |u h| ≤ (1 + 2 ^ (-51 : ℤ)) * |u0 h| ∧ (1 - 2 ^ (-51 : ℤ)) * |u0 h| ≤ |u h|) →
        Lm ≤ (1 + 2 ^ (-51 : ℤ)) * rmax → Um ≤ (1 + 2 ^ (-51 : ℤ)) * cmax → 0 ≤ rmax → 0 ≤ cmax →
        RN p (RN p (rmax * ozFsum p (fun h => |u0 h|) K) + RN p (ozFsum p (fun h => |l0 h|) K * cmax)) ≤
          2 ^ 10 * ozFsum p (fun h => RN p (|l0 h| * |u0 h|)) K →
        |Xt / (s * s') - ∑ h ∈ range K, l h * u h| ≤
          29 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-429 : ℤ) * ∑ h ∈ range K, |l h * u h| := by
  have hD : (0 : ℝ) ≤ ozDOD := by norm_num [ozDOD]
  obtain ⟨hT, hS⟩ := ozaki_final p hp hK (α := 7 / 2) (c := 2 ^ 438 * (1 - 2 ^ (-51 : ℤ))) (Δ := ozDOD)
    (tT := 7 * 2 ^ (-439 : ℤ) + 2 ^ (-441 : ℤ) * (1 + 1 / 57100)) hs hs' (by positivity) (by norm_num) hD hL hU
    hLm hUm hLs hUs hX (by norm_num [ozDOD])
  exact ⟨hT, fun hl hu hLm' hUm' hr hcm hg =>
    hS (tS := 29 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-429 : ℤ)) hl hu hLm' hUm' hr hcm hg (by norm_num [ozDOD])⟩

end ExpansionBounds
