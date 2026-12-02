import ExpansionBounds.OzakiFloat

/-!
# `ozaki`: a part's digits, and an entry's loss on the ladder

`Fmt::residues` takes each part `y` of a scaled entry into `W`-bit digits, from the level `t` down to 0: the digit
`rnd(rem/2^{W j})` and `rem ← rem - digit 2^{W j}` (`ozRem`, `ozDig`). The digits sum to the part less what is left
(`ozRem_tele`); what is left is at most `1/2`, at most the part, and nothing for an integer (`OzLoss`, `ozRem_loss`);
each digit is at most `2^{W-1}` where the part is below `2^{W t + W - 1}` (`ozDig_le`). The code's loop in binary64
is this model with `rnd = rndC` (`ozRemC_eq`), and the digit sums over the parts are exact (`ozSum_eq`).

On the ladder, each part at most `2^{-52 q}` times the first, only `P - 1` parts can lose `1/2`: a first part of at
least `2^{52}` is an integer, and below it the parts from the third on are below `2^{-52}`. So an entry of `P ≥ 4`
parts loses at most `(P - 1)/2` (`ozLadder_loss`).
-/

namespace ExpansionBounds

open Finset

/-- what is left of the part `y` after `n` levels, from the level `t` down, the level `j` of weight `2^{W j}` -/
noncomputable def ozRem (rnd : ℝ → ℤ) (W t : ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => ozRem rnd W t y n - rnd (ozRem rnd W t y n / 2 ^ (W * (t - n))) * 2 ^ (W * (t - n))

/-- the digit of the `n`-th level, of weight `2^{W (t - n)}` -/
noncomputable def ozDig (rnd : ℝ → ℤ) (W t : ℕ) (y : ℝ) (n : ℕ) : ℤ :=
  rnd (ozRem rnd W t y n / 2 ^ (W * (t - n)))

theorem ozRem_succ (rnd : ℝ → ℤ) (W t : ℕ) (y : ℝ) (n : ℕ) :
    ozRem rnd W t y (n + 1) = ozRem rnd W t y n - ozDig rnd W t y n * 2 ^ (W * (t - n)) := rfl

/-- the digits of the first `n` levels: the part less what is left -/
theorem ozRem_tele (rnd : ℝ → ℤ) (W t : ℕ) (y : ℝ) (n : ℕ) :
    y - ozRem rnd W t y n = ∑ i ∈ range n, (ozDig rnd W t y i : ℝ) * 2 ^ (W * (t - i)) := by
  induction n with
  | zero => simp [ozRem]
  | succ n ih => rw [sum_range_succ, ← ih, ozRem_succ]; ring

/-- what an extraction to integers may lose: at most `1/2`, at most the part itself, and nothing from an integer -/
def OzLoss (y e : ℝ) : Prop := |e| ≤ 1 / 2 ∧ |e| ≤ |y| ∧ ((∃ z : ℤ, y = z) → e = 0)

section Model

variable {rnd : ℝ → ℤ} (hrnd : ∀ x, |x - rnd x| ≤ 1 / 2)
include hrnd

/-- after the level of weight `2^{W(t - n)}`, at most half that weight is left -/
theorem ozRem_le (W t : ℕ) (y : ℝ) (n : ℕ) : |ozRem rnd W t y (n + 1)| ≤ 2 ^ (W * (t - n)) / 2 := by
  rw [ozRem_succ, ozDig]
  exact rnd_rem hrnd _ (by positivity)

/-- an integer part leaves nothing after the last level -/
theorem ozRem_int (W t : ℕ) (z : ℤ) : ozRem rnd W t (z : ℝ) (t + 1) = 0 := by
  have hint : ∀ n, ∃ k : ℤ, ozRem rnd W t (z : ℝ) n = k := by
    intro n
    induction n with
    | zero => exact ⟨z, rfl⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k - ozDig rnd W t z n * 2 ^ (W * (t - n)), ?_⟩
      simp only [ozRem_succ, hk, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  obtain ⟨k, hk⟩ := hint (t + 1)
  have hle := ozRem_le hrnd W t (z : ℝ) t
  rw [Nat.sub_self, mul_zero, pow_zero, hk] at hle
  have hk1 : |k| < 1 := by
    have : |(k : ℝ)| < 1 := by linarith
    exact_mod_cast this
  rw [hk, Int.abs_lt_one_iff.mp hk1, Int.cast_zero]

/-- a part below 1 loses at most itself, whatever the levels -/
theorem ozRem_small {W : ℕ} (hW : 1 ≤ W) (t : ℕ) {y : ℝ} (hy : |y| < 1) : ∀ n, |ozRem rnd W t y n| ≤ |y| := by
  intro n
  induction n with
  | zero => simp [ozRem]
  | succ n ih =>
    rw [ozRem_succ, ozDig]
    set x := ozRem rnd W t y n
    have hx1 : |x| < 1 := lt_of_le_of_lt ih hy
    rcases Nat.eq_zero_or_pos (t - n) with h0 | hpos
    · rw [h0, mul_zero, pow_zero, div_one, mul_one]
      by_cases hh : |x| < 1 / 2
      · rw [rnd_small hrnd hh]
        simpa using ih
      · have := hrnd x
        push Not at hh
        linarith
    · have hS : (2 : ℝ) ^ 1 ≤ 2 ^ (W * (t - n)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_pos (by omega) hpos)
      have hsmall : |x / 2 ^ (W * (t - n))| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (W * (t - n))), div_lt_iff₀ (by positivity)]
        nlinarith
      rw [rnd_small hrnd hsmall]
      simpa using ih

/-- the extraction's loss after the last level -/
theorem ozRem_loss {W : ℕ} (hW : 1 ≤ W) (t : ℕ) (y : ℝ) : OzLoss y (ozRem rnd W t y (t + 1)) := by
  have hhalf : |ozRem rnd W t y (t + 1)| ≤ 1 / 2 := by
    have := ozRem_le hrnd W t y t
    rwa [Nat.sub_self, mul_zero, pow_zero] at this
  refine ⟨hhalf, ?_, fun ⟨z, hz⟩ => by rw [hz]; exact ozRem_int hrnd W t z⟩
  rcases lt_or_ge |y| 1 with h | h
  · exact ozRem_small hrnd hW t h _
  · linarith

/-- the argument of the level `n ≤ t`'s rounding is at most `2^{W-1}` where the part is below `2^{W t + W - 1}` -/
theorem ozLvl_le {W t : ℕ} (hW : 1 ≤ W) {y : ℝ} (hy : |y| < 2 ^ (W * t + (W - 1))) {n : ℕ} (hn : n ≤ t) :
    |ozRem rnd W t y n / 2 ^ (W * (t - n))| ≤ 2 ^ (W - 1) := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (W * (t - n))), div_le_iff₀ (by positivity), ← pow_add]
  rcases n with _ | k
  · simp only [ozRem, Nat.sub_zero]
    rw [show W - 1 + W * t = W * t + (W - 1) by ring]
    exact hy.le
  · have h := ozRem_le hrnd W t y k
    have e : (2 : ℝ) ^ (W * (t - k)) / 2 = 2 ^ (W - 1 + W * (t - (k + 1))) := by
      rw [show W * (t - k) = (W - 1 + W * (t - (k + 1))) + 1 by
        rw [show t - k = (t - (k + 1)) + 1 by omega, mul_add, mul_one]
        generalize W * (t - (k + 1)) = a
        omega, pow_succ]
      field_simp
    linarith

/-- each digit of a part below `2^{W t + W - 1}` is at most `2^{W-1}` -/
theorem ozDig_le {W t : ℕ} (hW : 1 ≤ W) {y : ℝ} (hy : |y| < 2 ^ (W * t + (W - 1))) {n : ℕ} (hn : n ≤ t) :
    |ozDig rnd W t y n| ≤ 2 ^ (W - 1) := by
  have hx := ozLvl_le hrnd hW hy hn
  have h2 := hrnd (ozRem rnd W t y n / 2 ^ (W * (t - n)))
  have h3 : |(ozDig rnd W t y n : ℝ)| < 2 ^ (W - 1) + 1 := by
    rw [ozDig]
    have := abs_sub_abs_le_abs_sub (rnd (ozRem rnd W t y n / 2 ^ (W * (t - n))) : ℝ)
      (ozRem rnd W t y n / 2 ^ (W * (t - n)))
    rw [abs_sub_comm] at this
    linarith
  have h4 : |ozDig rnd W t y n| < 2 ^ (W - 1) + 1 := by exact_mod_cast h3
  exact Int.lt_add_one_iff.mp h4

end Model

/-- the loss of an entry of `P ≥ 4` parts on the ladder, each part at most `2^{-52 q}` times the first and the first
an integer from `2^{52}`: at most `(P - 1)/2` -/
theorem ozLadder_loss {P : ℕ} (hP : 4 ≤ P) {y e : ℕ → ℝ} (hlad : ∀ q < P, |y q| ≤ (2 ^ 52 : ℝ)⁻¹ ^ q * |y 0|)
    (hint : 2 ^ 52 ≤ |y 0| → ∃ z : ℤ, y 0 = z) (he : ∀ q < P, OzLoss (y q) (e q)) :
    |∑ q ∈ range P, e q| ≤ ((P : ℝ) - 1) / 2 := by
  have hsplit : ∑ q ∈ range P, e q = e 0 + ∑ q ∈ Ico 1 P, e q := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have hP4 : (4 : ℝ) ≤ P := by exact_mod_cast hP
  rcases le_or_gt (2 ^ 52) |y 0| with h52 | h52
  · -- the first part is an integer and loses nothing; the others at most `1/2` each
    have h0 : e 0 = 0 := (he 0 (by omega)).2.2 (hint h52)
    rw [hsplit, h0, zero_add]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q ∈ Ico 1 P, |e q| ≤ ∑ _q ∈ Ico 1 P, (1 / 2 : ℝ) :=
          sum_le_sum fun q hq => (he q (by rw [mem_Ico] at hq; omega)).1
      _ = ((P : ℝ) - 1) / 2 := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one]; ring
  · -- `|y_0| < 2^{52}`: the parts from the third on are below `2^{-52}`
    have hsplit2 : ∑ q ∈ Ico 1 P, e q = e 1 + ∑ q ∈ Ico 2 P, e q := sum_eq_sum_Ico_succ_bot (by omega) _
    have htail : ∀ q ∈ Ico 2 P, |e q| ≤ (2 ^ 52 : ℝ)⁻¹ := by
      intro q hq
      rw [mem_Ico] at hq
      have h1 := (he q hq.2).2.1
      have h2 := hlad q hq.2
      have h3 : ((2 ^ 52 : ℝ)⁻¹) ^ q ≤ ((2 ^ 52 : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hq.1
      calc |e q| ≤ (2 ^ 52 : ℝ)⁻¹ ^ q * |y 0| := h1.trans h2
        _ ≤ (2 ^ 52 : ℝ)⁻¹ ^ 2 * 2 ^ 52 := mul_le_mul h3 h52.le (abs_nonneg _) (by positivity)
        _ = (2 ^ 52 : ℝ)⁻¹ := by norm_num
    have hsum : |∑ q ∈ Ico 2 P, e q| ≤ ((P : ℝ) - 2) * (2 ^ 52 : ℝ)⁻¹ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ q ∈ Ico 2 P, |e q| ≤ ∑ _q ∈ Ico 2 P, (2 ^ 52 : ℝ)⁻¹ := sum_le_sum htail
        _ = ((P : ℝ) - 2) * (2 ^ 52 : ℝ)⁻¹ := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ P), Nat.cast_ofNat]
    have he0 := (he 0 (by omega)).1
    have he1 := (he 1 (by omega)).1
    rw [hsplit, hsplit2]
    have ha := abs_add_le (e 0) (e 1 + ∑ q ∈ Ico 2 P, e q)
    have hb := abs_add_le (e 1) (∑ q ∈ Ico 2 P, e q)
    have hc : ((P : ℝ) - 2) * (2 ^ 52 : ℝ)⁻¹ ≤ ((P : ℝ) - 3) / 2 := by
      have : (0 : ℝ) < (2 ^ 52 : ℝ)⁻¹ := by positivity
      have : (2 ^ 52 : ℝ)⁻¹ ≤ 1 / 4 := by norm_num
      nlinarith
    linarith

variable (p : ℤ) [Prec_gt_0 p]

/-- the code's level loop on one part in binary64: `rem ← RN(rem - RN(rnd(RN(rem 2^{-w})) 2^w))`, `w = W (t - n)` -/
noncomputable def ozRemC (W t : ℕ) (y : ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => RN p (ozRemC W t y n - RN p (RN p (RN p (RN p (ozRemC W t y n * 2 ^ (-((W * (t - n) : ℕ) : ℤ))) +
      magicM) - magicM) * 2 ^ (W * (t - n))))

/-- the code's digit at the level `n`: `rnd(RN(rem 2^{-w}))` -/
noncomputable def ozDigC (W t : ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  RN p (RN p (RN p (ozRemC p W t y n * 2 ^ (-((W * (t - n) : ℕ) : ℤ))) + magicM) - magicM)

/-- the code's remainders and digits are the model's with `rnd = rndC`, for a float part below `2^{W t + W - 1}`,
`W ≤ 51` -/
theorem ozRemC_eq (hp : p = 53) {W t : ℕ} (hW : 1 ≤ W) (hW51 : W ≤ 51) {y : ℝ} (hF : F p y)
    (hy : |y| < 2 ^ (W * t + (W - 1))) :
    ∀ n ≤ t + 1, ozRemC p W t y n = ozRem (rndC p) W t y n ∧
      (n ≤ t → ozDigC p W t y n = ozDig (rndC p) W t y n) := by
  have hlv : ∀ n ≤ t, |ozRem (rndC p) W t y n / 2 ^ (W * (t - n))| < 2 ^ 51 := fun n hn => by
    have h := ozLvl_le (rndC_err p hp) hW hy hn
    have : (2 : ℝ) ^ (W - 1) < 2 ^ 51 := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  have hFr : ∀ n, ozRemC p W t y n = ozRem (rndC p) W t y n → F p (ozRem (rndC p) W t y n) := fun n h => by
    rcases n with _ | m
    · simpa [ozRem] using hF
    · rw [← h, ozRemC]; exact F_RN p _
  have hq : ∀ n ≤ t, ozRemC p W t y n = ozRem (rndC p) W t y n →
      ozDigC p W t y n = ozDig (rndC p) W t y n := fun n hn h => by
    rw [ozDigC, ozDig, h, (ozStep_exact p hp (hFr n h) (W * (t - n)) (hlv n hn)).1, ← rndC_code p hp (hlv n hn)]
  intro n
  induction n with
  | zero => exact fun _ => ⟨rfl, fun hn => hq 0 hn rfl⟩
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hst := ozStep_exact p hp (hFr n ih'.1) (W * (t - n)) (hlv n (by omega))
    have e : ozRemC p W t y (n + 1) = ozRem (rndC p) W t y (n + 1) := by
      rw [ozRemC, ih'.1, hst.1, hst.2, ozRem_succ, ozDig]
    exact ⟨e, fun hn' => hq (n + 1) hn' e⟩

/-- the code's sums `d ← RN(d + a_i)`, `i = 0, …, n - 1`, from `d = 0` -/
noncomputable def ozSum (a : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => RN p (ozSum a n + a n)

/-- the sums are exact while each term is at most `c` and `n c ≤ 2^{53}` -/
theorem ozSum_eq (hp : p = 53) {a : ℕ → ℤ} {n : ℕ} {c : ℤ} (hc : ∀ i < n, |a i| ≤ c) (hn : n * c ≤ 2 ^ 53) :
    ozSum p a n = ((∑ i ∈ range n, a i : ℤ) : ℝ) := by
  have key : ∀ k ≤ n, ozSum p a k = ((∑ i ∈ range k, a i : ℤ) : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp [ozSum]
    | succ k ih =>
      intro hk
      have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc k (by omega))
      have hkc : ((k : ℤ) + 1) * c ≤ 2 ^ 53 :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hc0) hn
      have hsum : |∑ i ∈ range (k + 1), a i| ≤ ((k : ℤ) + 1) * c := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i ∈ range (k + 1), |a i| ≤ ∑ _i ∈ range (k + 1), c :=
              sum_le_sum fun i hi => hc i (by rw [mem_range] at hi; omega)
          _ = ((k : ℤ) + 1) * c := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have e := ozRN_int p hp (hsum.trans hkc)
      rw [ozSum, ih (by omega), sum_range_succ]
      rw [sum_range_succ] at e
      push_cast at e ⊢
      exact e
  exact key n le_rfl

/-- a float times two powers of two is exact: the code's scaling `RN(RN(x f_1) f_2)` -/
theorem ozScale_exact {x : ℝ} (hx : F p x) (a b : ℤ) :
    RN p (RN p (x * 2 ^ a) * 2 ^ b) = x * 2 ^ (a + b) := by
  have h1 : F p (x * 2 ^ a) := by rw [mul_comm]; exact F_zpow_mul p a hx
  rw [RN_of_F p h1]
  have h2 : F p (x * 2 ^ a * 2 ^ b) := by rw [mul_comm]; exact F_zpow_mul p b h1
  rw [RN_of_F p h2, mul_assoc, ← zpow_add₀ (by norm_num)]

end ExpansionBounds
