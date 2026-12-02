import ExpansionBounds.OzakiCRT

/-!
# `ozaki`: the CRT sum's slots, carries and digits

`join` forms the slots `σ_j = ∑_k y_k λ_{kj} - q μ_j` from the `W`-bit limbs `λ_{kj}` of `M/m_k` and `μ_j` of `M`, for
`j ≥ s_0`, and carries them into balanced `W`-bit digits: `t = σ_j + c_j`, `c_{j+1} = rnd(t/2^W)`, digit
`t - c_{j+1} 2^W` (`ozCarry`, `ozDigit`). The slots from `s_0` up are `X` less its low part `X_lo`
(`ozSlots_sum`), and are the digits and the last carry (`ozCarry_tele`). A digit is at most `2^{W-1}` (`ozDigit_le`),
and a carry at most `C` where `2(A + C) + 2^W ≤ 2^{W+1} C` for slots at most `A` (`ozCarry_le`). The code's chain in
binary64 is this model (`ozCarryC_eq`), and so is a pair of digits scaled by `2^e` (`ozPair_exact`). Where `X` is
small, the digits from the `E`-th up and the last carry are zero, and `X` is `X_lo` plus the first `E` digits
(`ozKeep`); the digits below the kept ones are at most `2^{W-1}(2^{W d} - 1)/(2^W - 1)` (`ozDigs_le`), and `X_lo` at
most `(∑|y_k| + |q|)(2^{W s_0} - 1)` (`ozLow_le`).
-/

namespace ExpansionBounds

open Finset

/-- the carries of the slots `σ n` into balanced `W`-bit digits: `c_{n+1} = rnd((σ_n + c_n)/2^W)` -/
noncomputable def ozCarry (rnd : ℝ → ℤ) (W : ℕ) (σ : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => rnd (((σ n + ozCarry rnd W σ n : ℤ) : ℝ) / 2 ^ W)

/-- the `n`-th digit: the slot and the carry in, less the carry out -/
noncomputable def ozDigit (rnd : ℝ → ℤ) (W : ℕ) (σ : ℕ → ℤ) (n : ℕ) : ℤ :=
  σ n + ozCarry rnd W σ n - ozCarry rnd W σ (n + 1) * 2 ^ W

/-- the slots are the digits and the last carry -/
theorem ozCarry_tele (rnd : ℝ → ℤ) (W : ℕ) (σ : ℕ → ℤ) (N : ℕ) :
    ∑ n ∈ range N, σ n * 2 ^ (W * n) =
      ∑ n ∈ range N, ozDigit rnd W σ n * 2 ^ (W * n) + ozCarry rnd W σ N * 2 ^ (W * N) := by
  induction N with
  | zero => simp [ozCarry]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih, ozDigit, show W * (N + 1) = W * N + W by ring, pow_add]
    ring

section Model

variable {rnd : ℝ → ℤ} (hrnd : ∀ x, |x - rnd x| ≤ 1 / 2)
include hrnd

/-- a digit is at most `2^{W-1}` -/
theorem ozDigit_le (W : ℕ) (σ : ℕ → ℤ) (n : ℕ) : 2 * |ozDigit rnd W σ n| ≤ 2 ^ W := by
  set t := σ n + ozCarry rnd W σ n with ht
  have hc : ozCarry rnd W σ (n + 1) = rnd ((t : ℝ) / 2 ^ W) := rfl
  have e : ozDigit rnd W σ n = t - rnd ((t : ℝ) / 2 ^ W) * 2 ^ W := by rw [ozDigit, ← hc]
  have h := rnd_rem hrnd (t : ℝ) (S := 2 ^ W) (by positivity)
  have h2 : (2 : ℝ) * |((t - rnd ((t : ℝ) / 2 ^ W) * 2 ^ W : ℤ) : ℝ)| ≤ 2 ^ W := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    linarith
  rw [e]
  exact_mod_cast h2

/-- for slots at most `A`, with `2(A + C) + 2^W ≤ 2^{W+1} C`, every carry is at most `C` -/
theorem ozCarry_le (W : ℕ) (σ : ℕ → ℤ) {N : ℕ} {A C : ℤ} (hσ : ∀ n < N, |σ n| ≤ A)
    (hAC : 2 * (A + C) + 2 ^ W ≤ 2 ^ (W + 1) * C) (hC : 0 ≤ C) : ∀ n ≤ N, |ozCarry rnd W σ n| ≤ C := by
  have hW : (0 : ℝ) < 2 ^ W := by positivity
  intro n
  induction n with
  | zero => intro _; simp [ozCarry, hC]
  | succ n ih =>
    intro hn
    have hcn := ih (by omega)
    have hs := hσ n (by omega)
    set t := σ n + ozCarry rnd W σ n
    have ht : |t| ≤ A + C := (abs_add_le _ _).trans (add_le_add hs hcn)
    have hc : ozCarry rnd W σ (n + 1) = rnd ((t : ℝ) / 2 ^ W) := rfl
    rw [hc]
    have h := hrnd ((t : ℝ) / 2 ^ W)
    have htR : |(t : ℝ)| ≤ A + C := by exact_mod_cast ht
    have hACR : 2 * ((A : ℝ) + C) + 2 ^ W ≤ 2 ^ (W + 1) * C := by exact_mod_cast hAC
    rw [pow_succ] at hACR
    have h1 : |(rnd ((t : ℝ) / 2 ^ W) : ℝ)| ≤ |(t : ℝ)| / 2 ^ W + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (rnd ((t : ℝ) / 2 ^ W) : ℝ) ((t : ℝ) / 2 ^ W)
      rw [abs_sub_comm] at this
      rw [abs_div, abs_of_pos hW] at this
      linarith
    have h2 : |(t : ℝ)| / 2 ^ W + 1 / 2 ≤ C := by
      have e : |(t : ℝ)| / 2 ^ W ≤ C - 1 / 2 := by
        rw [div_le_iff₀ hW]
        have : ((C : ℝ) - 1 / 2) * 2 ^ W = 2 ^ W * C - 2 ^ W / 2 := by ring
        rw [this]
        linarith
      linarith
    exact_mod_cast h1.trans h2

end Model

/-- balanced digits: `(2^W - 1) |∑_{n<N} d_n 2^{W n}| ≤ 2^{W-1} (2^{W N} - 1)` -/
theorem ozDigs_le {W N : ℕ} (hW : 1 ≤ W) {d : ℕ → ℤ} (hd : ∀ n < N, 2 * |d n| ≤ 2 ^ W) :
    (2 ^ W - 1) * |∑ n ∈ range N, d n * 2 ^ (W * n)| ≤ 2 ^ (W - 1) * (2 ^ (W * N) - 1) := by
  have hW2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) ≤ 2 ^ W - 1 := by
    have : (1 : ℤ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
    linarith
  have hgeom : (∑ n ∈ range N, (2 : ℤ) ^ (W * n)) * (2 ^ W - 1) = 2 ^ (W * N) - 1 := by
    have := geom_sum_mul ((2 : ℤ) ^ W) N
    simp only [← pow_mul] at this
    exact this
  have h1 : |∑ n ∈ range N, d n * 2 ^ (W * n)| ≤ ∑ n ∈ range N, 2 ^ (W - 1) * (2 : ℤ) ^ (W * n) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (W * n))]
    have := hd n (mem_range.1 hn)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  rw [← mul_sum] at h1
  calc (2 ^ W - 1) * |∑ n ∈ range N, d n * 2 ^ (W * n)|
      ≤ (2 ^ W - 1) * (2 ^ (W - 1) * ∑ n ∈ range N, (2 : ℤ) ^ (W * n)) := mul_le_mul_of_nonneg_left h1 hpos
    _ = 2 ^ (W - 1) * ((∑ n ∈ range N, (2 : ℤ) ^ (W * n)) * (2 ^ W - 1)) := by ring
    _ = _ := by rw [hgeom]

/-- the slots of residues `y_k` against the `W`-bit limbs of `M_k` and `M`, from `s_0` up: `X` less its low part -/
theorem ozSlots_sum {Q W s0 N : ℕ} (y : ℕ → ℤ) (Mk : ℕ → ℕ) (M : ℕ) (q : ℤ)
    (hMk : ∀ k < Q, Mk k < 2 ^ (W * (s0 + N))) (hM : M < 2 ^ (W * (s0 + N))) :
    2 ^ (W * s0) * ∑ n ∈ range N, (∑ k ∈ range Q, y k * (ozLimb W (Mk k) (s0 + n) : ℤ) -
        q * (ozLimb W M (s0 + n) : ℤ)) * 2 ^ (W * n) =
      (∑ k ∈ range Q, y k * (Mk k : ℤ) - q * (M : ℤ)) -
        (∑ k ∈ range Q, y k * ((Mk k % 2 ^ (W * s0) : ℕ) : ℤ) - q * ((M % 2 ^ (W * s0) : ℕ) : ℤ)) := by
  have hle : s0 ≤ s0 + N := Nat.le_add_right s0 N
  have hk : ∀ k ∈ range Q, ∑ j ∈ Ico s0 (s0 + N), y k * (ozLimb W (Mk k) j : ℤ) * 2 ^ (W * j) =
      y k * ((Mk k : ℤ) - ((Mk k % 2 ^ (W * s0) : ℕ) : ℤ)) := by
    intro k hk'
    rw [← ozLimb_hi W (Mk k) s0 (s0 + N) hle (hMk k (mem_range.1 hk')), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hq : ∑ j ∈ Ico s0 (s0 + N), q * (ozLimb W M j : ℤ) * 2 ^ (W * j) =
      q * ((M : ℤ) - ((M % 2 ^ (W * s0) : ℕ) : ℤ)) := by
    rw [← ozLimb_hi W M s0 (s0 + N) hle hM, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have e : 2 ^ (W * s0) * ∑ n ∈ range N, (∑ k ∈ range Q, y k * (ozLimb W (Mk k) (s0 + n) : ℤ) -
        q * (ozLimb W M (s0 + n) : ℤ)) * 2 ^ (W * n) =
      ∑ j ∈ Ico s0 (s0 + N), (∑ k ∈ range Q, y k * (ozLimb W (Mk k) j : ℤ) * 2 ^ (W * j) -
        q * (ozLimb W M j : ℤ) * 2 ^ (W * j)) := by
    rw [sum_Ico_eq_sum_range, show s0 + N - s0 = N by omega, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show W * (s0 + n) = W * s0 + W * n by ring, pow_add, sub_mul, sum_mul, mul_sub, mul_sum]
    congr 1
    · exact sum_congr rfl fun k _ => by ring
    · ring
  rw [e, sum_sub_distrib, sum_comm, sum_congr rfl hk, hq]
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- `X_lo`, the residues against the low limbs, is at most `(∑|y_k| + |q|)(2^{W s_0} - 1)` -/
theorem ozLow_le {Q : ℕ} (y : ℕ → ℤ) (Mk : ℕ → ℕ) (M : ℕ) (q : ℤ) {R : ℕ} (hR : 0 < R) {Y : ℤ}
    (hy : ∀ k < Q, |y k| ≤ Y) :
    |∑ k ∈ range Q, y k * ((Mk k % R : ℕ) : ℤ) - q * ((M % R : ℕ) : ℤ)| ≤ (Q * Y + |q|) * (R - 1) := by
  have hm : ∀ N : ℕ, (0 : ℤ) ≤ ((N % R : ℕ) : ℤ) ∧ ((N % R : ℕ) : ℤ) ≤ R - 1 := by
    intro N
    have := Nat.mod_lt N hR
    constructor
    · positivity
    · have : N % R ≤ R - 1 := by omega
      have h' : ((N % R : ℕ) : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h'
      simpa using h'
  have h1 : |∑ k ∈ range Q, y k * ((Mk k % R : ℕ) : ℤ)| ≤ Q * Y * (R - 1) := by
    calc _ ≤ ∑ k ∈ range Q, |y k * ((Mk k % R : ℕ) : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range Q, Y * ((R : ℤ) - 1) := by
          refine sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_of_nonneg (hm _).1]
          exact mul_le_mul (hy k (mem_range.1 hk)) (hm _).2 (hm _).1 ((abs_nonneg _).trans (hy k (mem_range.1 hk)))
      _ = Q * Y * (R - 1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have h2 : |q * ((M % R : ℕ) : ℤ)| ≤ |q| * (R - 1) := by
    rw [abs_mul, abs_of_nonneg (hm _).1]
    exact mul_le_mul_of_nonneg_left (hm _).2 (abs_nonneg _)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Q * Y * (R - 1) + |q| * (R - 1) := add_le_add h1 h2
    _ = _ := by ring

/-- the kept digits: where `X` is small, the digits from the `E`-th up and the last carry are zero, and `X` is `X_lo`
plus the first `E` digits -/
theorem ozKeep {W s0 N E : ℕ} (hW : 1 ≤ W) (hE : E ≤ N) {D : ℕ → ℤ} {cN Xlo X : ℤ}
    (hD : ∀ n < N, 2 * |D n| ≤ 2 ^ W)
    (hval : X - Xlo = 2 ^ (W * s0) * (∑ n ∈ range N, D n * 2 ^ (W * n) + cN * 2 ^ (W * N)))
    (hsmall : (2 ^ W - 1) * (|X| + |Xlo|) + 2 ^ (W * s0) * (2 ^ (W - 1) * (2 ^ (W * E) - 1)) <
      2 ^ (W * s0) * ((2 ^ W - 1) * 2 ^ (W * E))) :
    ∑ n ∈ Ico E N, D n * 2 ^ (W * n) + cN * 2 ^ (W * N) = 0 ∧
      X = Xlo + 2 ^ (W * s0) * ∑ n ∈ range E, D n * 2 ^ (W * n) := by
  obtain ⟨H, hHdef⟩ : ∃ H, ∑ n ∈ Ico E N, D n * 2 ^ (W * n) + cN * 2 ^ (W * N) = H := ⟨_, rfl⟩
  obtain ⟨LK, hLKdef⟩ : ∃ LK, ∑ n ∈ range E, D n * 2 ^ (W * n) = LK := ⟨_, rfl⟩
  have hsplit : ∑ n ∈ range N, D n * 2 ^ (W * n) + cN * 2 ^ (W * N) = LK + H := by
    rw [← hHdef, ← hLKdef, ← sum_range_add_sum_Ico _ hE]
    ring
  rw [hsplit] at hval
  rw [hHdef, hLKdef]
  have hdvd : (2 : ℤ) ^ (W * E) ∣ H := by
    rw [← hHdef]
    apply dvd_add
    · apply dvd_sum
      intro n hn
      apply Dvd.dvd.mul_left
      exact pow_dvd_pow 2 (Nat.mul_le_mul_left W (mem_Ico.1 hn).1)
    · exact Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.mul_le_mul_left W hE)) _
  have hLK := ozDigs_le (N := E) hW (fun n hn => hD n (by omega))
  rw [hLKdef] at hLK
  have hs0 : (0 : ℤ) < 2 ^ (W * s0) := by positivity
  have hW1 : (0 : ℤ) < 2 ^ W - 1 := by
    have : (2 : ℤ) ≤ 2 ^ W := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
    linarith
  have hH : |H| < 2 ^ (W * E) := by
    have e : 2 ^ (W * s0) * H = (X - Xlo) - 2 ^ (W * s0) * LK := by rw [hval]; ring
    have h1 : 2 ^ (W * s0) * |H| ≤ |X| + |Xlo| + 2 ^ (W * s0) * |LK| := by
      have e' : 2 ^ (W * s0) * |H| = |X - Xlo - 2 ^ (W * s0) * LK| := by rw [← e, abs_mul, abs_of_pos hs0]
      rw [e']
      calc |X - Xlo - 2 ^ (W * s0) * LK| ≤ |X - Xlo| + |2 ^ (W * s0) * LK| := abs_sub _ _
        _ ≤ |X| + |Xlo| + |2 ^ (W * s0) * LK| := by gcongr; exact abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_pos hs0]
    have h2 : (2 ^ W - 1) * (2 ^ (W * s0) * |H|) < (2 ^ W - 1) * (2 ^ (W * s0) * 2 ^ (W * E)) := by
      calc (2 ^ W - 1) * (2 ^ (W * s0) * |H|) ≤ (2 ^ W - 1) * (|X| + |Xlo| + 2 ^ (W * s0) * |LK|) :=
            mul_le_mul_of_nonneg_left h1 hW1.le
        _ = (2 ^ W - 1) * (|X| + |Xlo|) + 2 ^ (W * s0) * ((2 ^ W - 1) * |LK|) := by ring
        _ ≤ (2 ^ W - 1) * (|X| + |Xlo|) + 2 ^ (W * s0) * (2 ^ (W - 1) * (2 ^ (W * E) - 1)) := by gcongr
        _ < 2 ^ (W * s0) * ((2 ^ W - 1) * 2 ^ (W * E)) := hsmall
        _ = _ := by ring
    have h3 := lt_of_mul_lt_mul_left h2 hW1.le
    exact lt_of_mul_lt_mul_left h3 hs0.le
  have hH0 : H = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hH
  refine ⟨hH0, ?_⟩
  rw [hH0, add_zero] at hval
  linarith

variable (p : ℤ) [Prec_gt_0 p]

/-- the code's carries: `t = RN(RN(s_n - qp_n) + c_n)`, `c_{n+1} = round(RN(t 2^{-W}))` -/
noncomputable def ozCarryC (W : ℕ) (s qp : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => RN p (RN p (RN p (RN p (RN p (s n - qp n) + ozCarryC W s qp n) * 2 ^ (-(W : ℤ))) + magicM) - magicM)

/-- the code's `t` of slot `n` -/
noncomputable def ozTC (W : ℕ) (s qp : ℕ → ℝ) (n : ℕ) : ℝ := RN p (RN p (s n - qp n) + ozCarryC p W s qp n)

/-- the code's digit of slot `n` -/
noncomputable def ozDigitC (W : ℕ) (s qp : ℕ → ℝ) (n : ℕ) : ℝ :=
  RN p (ozTC p W s qp n - RN p (ozCarryC p W s qp (n + 1) * 2 ^ W))

omit [Prec_gt_0 p] in
theorem ozCarryC_succ (W : ℕ) (s qp : ℕ → ℝ) (n : ℕ) :
    ozCarryC p W s qp (n + 1) = RN p (RN p (RN p (ozTC p W s qp n * 2 ^ (-(W : ℤ))) + magicM) - magicM) := rfl

/-- the code's carries and digits are the model's, for slot sums `s_n = a_n` and quotient terms `qp_n = b_n`, integers
with `|a_n - b_n| ≤ A`, `A + C ≤ 2^{53}` and `2(A + C) + 2^W ≤ 2^{W+1} C` -/
theorem ozCarryC_eq (hp : p = 53) {W N : ℕ} (hW : 3 ≤ W) {s qp : ℕ → ℝ} {a b : ℕ → ℤ} {A C : ℤ}
    (hs : ∀ n < N, s n = a n) (hq : ∀ n < N, qp n = b n) (hA : ∀ n < N, |a n - b n| ≤ A)
    (hAC : 2 * (A + C) + 2 ^ W ≤ 2 ^ (W + 1) * C) (hC : 0 ≤ C) (h53 : A + C ≤ 2 ^ 53) :
    (∀ n ≤ N, ozCarryC p W s qp n = ozCarry (rndC p) W (fun n => a n - b n) n) ∧
      ∀ n < N, ozDigitC p W s qp n = ozDigit (rndC p) W (fun n => a n - b n) n := by
  have hrnd := rndC_err p hp
  have hcl := ozCarry_le hrnd W (fun n => a n - b n) hA hAC hC
  have step : ∀ n < N, ozCarryC p W s qp n = ozCarry (rndC p) W (fun n => a n - b n) n →
      ozCarryC p W s qp (n + 1) = ozCarry (rndC p) W (fun n => a n - b n) (n + 1) ∧
        ozDigitC p W s qp n = ozDigit (rndC p) W (fun n => a n - b n) n := by
    intro n hn hc
    have hcC : |ozCarry (rndC p) W (fun n => a n - b n) n| ≤ C := hcl n hn.le
    have hab := hA n hn
    have hA53 : |a n - b n| ≤ 2 ^ 53 := by linarith
    have e1 : RN p (s n - qp n) = ((a n - b n : ℤ) : ℝ) := by
      rw [hs n hn, hq n hn, ← Int.cast_sub]
      exact ozRN_int p hp hA53
    set t := a n - b n + ozCarry (rndC p) W (fun n => a n - b n) n with htdef
    have ht : |t| ≤ 2 ^ 53 := ((abs_add_le _ _).trans (add_le_add hab hcC)).trans h53
    have e2 : ozTC p W s qp n = (t : ℝ) := by
      rw [ozTC, e1, hc, ← Int.cast_add]
      exact ozRN_int p hp ht
    have hF : F p (t : ℝ) := F_int_le p (by rw [hp, two_zpow53]; exact_mod_cast ht)
    have hWpos : (0 : ℝ) < 2 ^ W := by positivity
    have h51 : |(t : ℝ) / 2 ^ W| < 2 ^ 51 := by
      rw [abs_div, abs_of_pos hWpos, div_lt_iff₀ hWpos]
      have h1 : (2 : ℝ) ^ 53 < 2 ^ 51 * 2 ^ W := by
        calc (2 : ℝ) ^ 53 < 2 ^ 51 * 2 ^ 3 := by norm_num
          _ ≤ 2 ^ 51 * 2 ^ W := by gcongr; norm_num
      have h2 : |(t : ℝ)| ≤ 2 ^ 53 := by exact_mod_cast ht
      linarith
    obtain ⟨hs1, hs2⟩ := ozStep_exact p hp hF W h51
    have hcar : ozCarryC p W s qp (n + 1) = (rndC p ((t : ℝ) / 2 ^ W) : ℝ) := by
      rw [ozCarryC_succ, e2, hs1, rndC_code p hp h51]
    have hcarI : ozCarry (rndC p) W (fun n => a n - b n) (n + 1) = rndC p ((t : ℝ) / 2 ^ W) := rfl
    refine ⟨by rw [hcar, hcarI], ?_⟩
    rw [ozDigitC, e2, hcar, rndC_code p hp h51, hs2]
    have hd : ozDigit (rndC p) W (fun n => a n - b n) n = t - rndC p ((t : ℝ) / 2 ^ W) * 2 ^ W := by
      rw [ozDigit, hcarI]
    rw [hd]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have main : ∀ n ≤ N, ozCarryC p W s qp n = ozCarry (rndC p) W (fun n => a n - b n) n := by
    intro n
    induction n with
    | zero => intro _; simp [ozCarryC, ozCarry]
    | succ n ih => intro hn; exact (step n (by omega) (ih (by omega))).1
  exact ⟨main, fun n hn => (step n hn (main n hn.le)).2⟩

/-- a pair of digits, `RN(RN(RN(d_1 2^W) + d_0) 2^e)`, is exact: `(d_1 2^W + d_0) 2^e` -/
theorem ozPair_exact (hp : p = 53) {W : ℕ} (hW : W ≤ 26) {d0 d1 : ℤ} (h0 : 2 * |d0| ≤ 2 ^ W)
    (h1 : 2 * |d1| ≤ 2 ^ W) (e : ℤ) :
    RN p (RN p (RN p ((d1 : ℝ) * 2 ^ W) + d0) * 2 ^ e) = ((d1 * 2 ^ W + d0 : ℤ) : ℝ) * 2 ^ e := by
  have hW2 : (2 : ℤ) ^ W * 2 ^ W ≤ 2 ^ 52 := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hWp : (0 : ℤ) < 2 ^ W := by positivity
  have ha : |d1 * 2 ^ W| ≤ 2 ^ 53 := by
    rw [abs_mul, abs_of_pos hWp]
    nlinarith
  have hb : |d1 * 2 ^ W + d0| ≤ 2 ^ 53 := by
    have := abs_add_le (d1 * 2 ^ W) d0
    rw [abs_mul, abs_of_pos hWp] at this
    nlinarith
  have e1 := ozRN_int p hp ha
  have e2 := ozRN_int p hp hb
  have hF := F_int_le p (z := d1 * 2 ^ W + d0) (by rw [hp, two_zpow53]; exact_mod_cast hb)
  push_cast at e1 e2 hF ⊢
  rw [e1, e2, show ((d1 : ℝ) * 2 ^ W + d0) * 2 ^ e = 2 ^ e * ((d1 : ℝ) * 2 ^ W + d0) from mul_comm _ _,
    RN_of_F p (F_zpow_mul p e hF)]

end ExpansionBounds
