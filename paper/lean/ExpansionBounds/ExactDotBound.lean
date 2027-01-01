import ExpansionBounds.ExactDotSum
import ExpansionBounds.NearestDDSpec

/-!
# The bound of the default double-double dot product

`dd_dot` without `fast` is `nearest_dd` of the total of `ExactDot` (`exactDot`), and an entry of `dd_matvec` or of a
smaller `dd_matmul` is `nearest_dd` of one lane (`exactRow`, `ExactRows`). Before the rounding the sums are within
`2^{-143} ∑|x_i y_i|` of `∑ x_i y_i` at `p = 53` (`exLane_53`, `exDotTotal_53`), so the result is within
`2^{-106}|∑ x_i y_i| + 2^{-143} ∑|x_i y_i|` (`exactDot_53` for up to `2^{24}` pairs, `exactRow_53` for up to
`2^{21}`).
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ)

/-- `dd_dot` without `fast` on two vectors of `n` pairs -/
noncomputable def exactDot (even : ℝ → Prop) (n : ℕ) (x y : ℕ → ℝ × ℝ) : ℝ × ℝ := nearestDD p even (exDotTotal p n x y)

/-- an entry of `ExactRows`: the `m` products in one lane -/
noncomputable def exactRow (even : ℝ → Prop) (m : ℕ) (x y : ℕ → ℝ × ℝ) : ℝ × ℝ := nearestDD p even (exLane p x y m)

variable [Prec_gt_0 p]

/-- the bound of the loss of a lane of `K` runs, over `u³` -/
noncomputable def exLoss (K : ℝ) : ℝ := 37864 + u p * (K * ((3 * K + 11) * exB2 35 2499 K))

/-- the growth of a lane's bounds over `K` runs -/
noncomputable def exGrow (K : ℕ) : ℝ := (1 + u p) ^ (7 * K + 256)

/-- a run of `l ≤ 32` steps as a total whose last float is zero, with one bound for every length -/
theorem exRunV_bounds (hp : 1 < p) (x y : ℕ → ℝ × ℝ) (i l : ℕ) (hl : l ≤ 32) (hx : ∀ k < l, FPair p (x (i + k)))
    (hy : ∀ k < l, FPair p (y (i + k))) :
    let a := runFrom (fun k a => exStep p a (x k) (y k)) 0 i l
    let B := (1 + u p) ^ 256 * ∑ k ∈ range l, |(x (i + k)).1 * (y (i + k)).1|
    (F p a.1 ∧ F p a.2.1 ∧ F p a.2.2) ∧ |a.1| ≤ B ∧ |a.2.1| ≤ u p * (35 * B) ∧ |a.2.2| ≤ u p ^ 2 * (2499 * B) ∧
      |sum3 a - ∑ k ∈ range l, dwVal (x (i + k)) * dwVal (y (i + k))| ≤ u p ^ 3 * (37864 * B) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ := exRun_bounds p hp x y i l hx hy
  have hQ0 : 0 ≤ ∑ k ∈ range l, |(x (i + k)).1 * (y (i + k)).1| := sum_nonneg fun _ _ => abs_nonneg _
  have g0 : 0 < (1 + u p) ^ (8 * l) := by positivity
  have g1 : (1 + u p) ^ (8 * l) ≤ (1 + u p) ^ 256 := pow_le_pow_right₀ hg (by omega)
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl1 : (l : ℝ) ≤ 32 := by exact_mod_cast hl
  simp only
  generalize runFrom (fun k a => exStep p a (x k) (y k)) 0 i l = a at *
  generalize ∑ k ∈ range l, |(x (i + k)).1 * (y (i + k)).1| = Q at *
  generalize ∑ k ∈ range l, dwVal (x (i + k)) * dwVal (y (i + k)) = X at *
  generalize (1 + u p) ^ (8 * l) = G at *
  generalize (1 + u p) ^ 256 = g at *
  generalize (l : ℝ) = k at *
  have hk2 : k ^ 2 ≤ 32 ^ 2 := by gcongr
  have hk3 : k ^ 3 ≤ 32 ^ 3 := by gcongr
  have hGQ : G * Q ≤ g * Q := mul_le_mul_of_nonneg_right g1 hQ0
  have hGQ0 : 0 ≤ G * Q := mul_nonneg g0.le hQ0
  refine ⟨h1, h2.trans hGQ, h3.trans ?_, h4.trans ?_, h5.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hu.le
    calc G * ((k + 3) * Q) = (k + 3) * (G * Q) := by ring
      _ ≤ 35 * (g * Q) := mul_le_mul (by linarith) hGQ hGQ0 (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc G * ((2 * k ^ 2 + 14 * k + 3) * Q) = (2 * k ^ 2 + 14 * k + 3) * (G * Q) := by ring
      _ ≤ 2499 * (g * Q) := mul_le_mul (by linarith) hGQ hGQ0 (by norm_num)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc G * ((2 * k ^ 3 + 42 * k ^ 2 + 157 * k + 24) / 3 * Q) =
          (2 * k ^ 3 + 42 * k ^ 2 + 157 * k + 24) / 3 * (G * Q) := by ring
      _ ≤ 37864 * (g * Q) := mul_le_mul (by linarith) hGQ hGQ0 (by norm_num)

/-- a lane of `32r + j` steps, `1 ≤ j ≤ 32`: `r + 1` runs added as totals, the last of `j` steps -/
theorem exLane_eq (x y : ℕ → ℝ × ℝ) (r j : ℕ) (h1 : 1 ≤ j) (h32 : j ≤ 32) : exLane p x y (32 * r + j) =
    exLanes p (fun i => let a := runFrom (fun k a => exStep p a (x k) (y k)) 0 (32 * i) (if i < r then 32 else j)
      (a.1, a.2.1, a.2.2, 0)) (r + 1) := by
  have h : ∀ (a : ℕ → ℝ × ℝ × ℝ) k, foldRuns (exFold p) 0 a k =
      exLanes p (fun i => ((a i).1, (a i).2.1, (a i).2.2, 0)) k := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih => rw [foldRuns, exLanes, ih, exFold_eq]
  have hl := runLoop_last 32 (exFold p) (fun k a => exStep p a (x k) (y k)) 0 0 r j h1 h32
  rw [h] at hl
  exact hl

/-- a lane of `m ≥ 1` steps, in `K = ⌈m/32⌉` runs: its four levels, and its loss -/
theorem exLane_bounds (hp : 1 < p) (x y : ℕ → ℝ × ℝ) (m : ℕ) (hm : 1 ≤ m) (hx : ∀ k < m, FPair p (x k))
    (hy : ∀ k < m, FPair p (y k)) :
    let t := exLane p x y m
    let K := (m + 31) / 32
    let B := exGrow p K * ∑ k ∈ range m, |(x k).1 * (y k).1|
    (F p t.1 ∧ F p t.2.1 ∧ F p t.2.2.1 ∧ F p t.2.2.2) ∧ |t.1| ≤ B ∧ |t.2.1| ≤ u p * ((K + 35) * B) ∧
      |t.2.2.1| ≤ u p ^ 2 * (exB2 35 2499 K * B) ∧ |t.2.2.2| ≤ u p ^ 3 * (3 * K * exB2 35 2499 K * B) ∧
      |sum4 t - ∑ k ∈ range m, dwVal (x k) * dwVal (y k)| ≤ u p ^ 3 * (exLoss p K * B) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨r, j, hj1, hj8, rfl⟩ : ∃ r j, 1 ≤ j ∧ j ≤ 32 ∧ m = 32 * r + j :=
    ⟨(m - 1) / 32, (m - 1) % 32 + 1, by omega, by omega, by omega⟩
  have hK : (32 * r + j + 31) / 32 = r + 1 := by omega
  simp only [hK]
  have hpow : exGrow p (r + 1) = (1 + u p) ^ (7 * (r + 1)) * (1 + u p) ^ 256 := pow_add _ _ _
  rw [exLane_eq p x y r j hj1 hj8, sum_runs, sum_runs, hpow]
  have hrun : ∀ i < r + 1, _ := fun i hi => exRunV_bounds p hp x y (32 * i) (if i < r then 32 else j)
    (by split_ifs <;> omega) (fun k hk => hx _ (by split_ifs at hk <;> omega))
    fun k hk => hy _ (by split_ifs at hk <;> omega)
  simp only at hrun ⊢
  have g256 : (0 : ℝ) < (1 + u p) ^ 256 := by positivity
  generalize (1 + u p) ^ 256 = g at *
  set a : ℕ → ℝ × ℝ × ℝ := fun i => runFrom (fun k a => exStep p a (x k) (y k)) 0 (32 * i) (if i < r then 32 else j)
  set Q : ℕ → ℝ := fun i => ∑ l ∈ range (if i < r then 32 else j), |(x (32 * i + l)).1 * (y (32 * i + l)).1| with hQ
  set X : ℕ → ℝ := fun i => ∑ l ∈ range (if i < r then 32 else j), dwVal (x (32 * i + l)) * dwVal (y (32 * i + l))
  have hQ0 : ∀ i, 0 ≤ Q i := fun i => sum_nonneg fun _ _ => abs_nonneg _
  set v : ℕ → ℝ × ℝ × ℝ × ℝ := fun i => ((a i).1, (a i).2.1, (a i).2.2, 0)
  have hS : ∀ i, sum4 (v i) = sum3 (a i) := fun i => by simp [sum4, sum3, v]
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := exLanes_bounds p hp v (fun i => g * Q i) (M := 35) (Λ := 2499)
    (Γ := 0) (by norm_num) (by norm_num) le_rfl (r + 1) (fun i hi => (hrun i hi).1) fun i hi =>
      ⟨(hrun i hi).2.1, (hrun i hi).2.2.1, (hrun i hi).2.2.2.1, by simp [v]⟩
  have hruns : |∑ i ∈ range (r + 1), sum4 (v i) - ∑ i ∈ range (r + 1), X i| ≤
      u p ^ 3 * (37864 * (g * ∑ i ∈ range (r + 1), Q i)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_le_sum fun i hi => by
      rw [hS]
      exact (hrun i (mem_range.mp hi)).2.2.2.2
  rw [← mul_sum] at t2 t3 t4 t5 t6
  have hS0 : 0 ≤ ∑ i ∈ range (r + 1), Q i := sum_nonneg fun i _ => hQ0 i
  clear_value a v X Q
  clear hrun
  generalize ∑ i ∈ range (r + 1), Q i = S at *
  generalize ∑ i ∈ range (r + 1), sum4 (v i) = V at *
  generalize ∑ i ∈ range (r + 1), X i = W at *
  generalize exLanes p v (r + 1) = t at *
  have g7 : (1 : ℝ) ≤ (1 + u p) ^ (7 * (r + 1)) := one_le_pow₀ hg
  generalize (1 + u p) ^ (7 * (r + 1)) = G at *
  generalize ((r + 1 : ℕ) : ℝ) = K at *
  refine ⟨t1, t2.trans (le_of_eq (by ring)), t3.trans (le_of_eq (by ring)), t4.trans (le_of_eq (by ring)),
    t5.trans (le_of_eq (by ring)), ?_⟩
  have h1 : g * S ≤ G * (g * S) := le_mul_of_one_le_left (by positivity) g7
  have h2 : u p ^ 3 * (37864 * (g * S)) ≤ u p ^ 3 * (37864 * (G * (g * S))) := by gcongr
  calc _ = |(sum4 t - V) + (V - W)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add t6 (hruns.trans h2)
    _ = _ := by unfold exLoss; ring

/-! ### At `p = 53` -/

/-- `exB2` for up to `2^{16}` runs -/
theorem exB2_le {K : ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 2 ^ 16) : 0 ≤ exB2 35 2499 K ∧ exB2 35 2499 K ≤ 2 ^ 32 + 2 ^ 23 := by
  unfold exB2
  have : K ^ 2 ≤ (2 ^ 16) ^ 2 := by gcongr
  constructor
  · positivity
  · norm_num at this h1 ⊢
    linarith

theorem exLoss_53 {K : ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 2 ^ 16) : 0 ≤ exLoss 53 K ∧ exLoss 53 K ≤ 44100 := by
  obtain ⟨b0, b1⟩ := exB2_le h0 h1
  unfold exLoss
  rw [u_at_53]
  have h2 : K * ((3 * K + 11) * exB2 35 2499 K) ≤ 2 ^ 16 * ((3 * 2 ^ 16 + 11) * (2 ^ 32 + 2 ^ 23)) := by gcongr
  constructor
  · positivity
  · norm_num at h2 ⊢
    linarith

/-- what the addition of 8 lanes of up to `2^{16}` runs loses, over `u³` -/
theorem exLanes8_le {K : ℝ} (h0 : 0 ≤ K) (h1 : K ≤ 2 ^ 16) :
    u 53 * (8 * ((3 * 8 + 11) * exB2 (K + 35) (exB2 35 2499 K) 8 + 3 * (3 * K * exB2 35 2499 K))) ≤ 3 := by
  obtain ⟨b0, b1⟩ := exB2_le h0 h1
  have h2 : K * exB2 35 2499 K ≤ 2 ^ 16 * (2 ^ 32 + 2 ^ 23) := by gcongr
  have h3 : exB2 (K + 35) (exB2 35 2499 K) 8 = 64 + (2 * (K + 35) + 1) * 8 + exB2 35 2499 K := by
    unfold exB2
    ring
  rw [h3, u_at_53]
  norm_num at h1 h2 b1 ⊢
  linarith

/-- the growth at `p = 53` for up to `2^{16}` runs, with that of 8 lanes and of the products -/
theorem exGrow_53 {K : ℕ} (hK : K ≤ 2 ^ 16) :
    0 < exGrow 53 K ∧ (1 + u 53) ^ (7 * 8) * (exGrow 53 K * (1 + u 53) ^ 3) ≤ 1 + 1 / 2 ^ 32 := by
  have hu := u_pos 53
  refine ⟨by unfold exGrow; positivity, ?_⟩
  unfold exGrow
  rw [← pow_add, ← pow_add]
  have h1 : (1 + u 53) ^ (7 * 8 + (7 * K + 256 + 3)) ≤ (1 + u 53) ^ (2 ^ 19) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  refine h1.trans ((one_add_u_pow_le 53 _ ?_ ?_).trans ?_) <;> rw [u_at_53] <;> norm_num

/-- the leading parts' products at `p = 53` -/
theorem sum_hi_le (x y : ℕ → ℝ × ℝ) (m : ℕ) (hx : ∀ k < m, FPair 53 (x k)) (hy : ∀ k < m, FPair 53 (y k)) :
    ∑ k ∈ range m, |(x k).1 * (y k).1| ≤ (1 + u 53) ^ 3 * ∑ k ∈ range m, |dwVal (x k) * dwVal (y k)| := by
  rw [mul_sum]
  exact sum_le_sum fun k hk =>
    fpair_hi_mul_le 53 (by norm_num) (hx k (mem_range.mp hk)) (hy k (mem_range.mp hk))

theorem exLane_zero (x y : ℕ → ℝ × ℝ) : exLane p x y 0 = 0 := by
  have h0 := twoSum_zero p (F_zero p)
  simp [exLane, runLoop, exFold, h0, RN_zero]

/-- a lane of up to `2^{21}` steps: its loss is below `2^{-143}` of its `∑|x_i y_i|` -/
theorem exLane_53 (x y : ℕ → ℝ × ℝ) (m : ℕ) (hm : m ≤ 2 ^ 21) (hx : ∀ k < m, FPair 53 (x k))
    (hy : ∀ k < m, FPair 53 (y k)) :
    let t := exLane 53 x y m
    (F 53 t.1 ∧ F 53 t.2.1 ∧ F 53 t.2.2.1 ∧ F 53 t.2.2.2) ∧
      |sum4 t - ∑ k ∈ range m, dwVal (x k) * dwVal (y k)| ≤
        3 / 4 / 2 ^ 143 * ∑ k ∈ range m, |dwVal (x k) * dwVal (y k)| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [exLane_zero, sum4, F_zero]
  obtain ⟨h1, -, -, -, -, h2⟩ := exLane_bounds 53 (by norm_num) x y m hm1 hx hy
  refine ⟨h1, h2.trans ?_⟩
  have hK : (m + 31) / 32 ≤ 2 ^ 16 := by omega
  obtain ⟨l0, l1⟩ := exLoss_53 (Nat.cast_nonneg ((m + 31) / 32)) (by exact_mod_cast hK)
  obtain ⟨g0, g1⟩ := exGrow_53 hK
  have hQ := sum_hi_le x y m hx hy
  have hS : 0 ≤ ∑ k ∈ range m, |dwVal (x k) * dwVal (y k)| := sum_nonneg fun _ _ => abs_nonneg _
  have hQ0 : 0 ≤ ∑ k ∈ range m, |(x k).1 * (y k).1| := sum_nonneg fun _ _ => abs_nonneg _
  have hu := u_pos 53
  have g3 : 0 < (1 + u 53) ^ 3 := by positivity
  have g56 : (1 : ℝ) ≤ (1 + u 53) ^ (7 * 8) := one_le_pow₀ (by linarith)
  generalize (1 + u 53) ^ (7 * 8) = D at *
  generalize (1 + u 53) ^ 3 = g at *
  generalize exGrow 53 ((m + 31) / 32) = G at *
  generalize exLoss 53 ((m + 31) / 32 : ℕ) = E at *
  generalize ∑ k ∈ range m, |dwVal (x k) * dwVal (y k)| = S at *
  generalize ∑ k ∈ range m, |(x k).1 * (y k).1| = Q at *
  have hGg : G * g ≤ 1 + 1 / 2 ^ 32 := (le_mul_of_one_le_left (by positivity) g56).trans g1
  calc u 53 ^ 3 * (E * (G * Q)) ≤ u 53 ^ 3 * (44100 * (G * (g * S))) := by gcongr
    _ = u 53 ^ 3 * 44100 * (G * g) * S := by ring
    _ ≤ u 53 ^ 3 * 44100 * (1 + 1 / 2 ^ 32) * S := by gcongr
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        rw [u_at_53]
        norm_num

/-- the total of `ExactDot` for up to `2^{24}` pairs: its loss is below `2^{-143} ∑|x_i y_i|` -/
theorem exDotTotal_53 (n : ℕ) (hn : n ≤ 2 ^ 24) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < n, FPair 53 (x i))
    (hy : ∀ i < n, FPair 53 (y i)) :
    let t := exDotTotal 53 n x y
    (F 53 t.1 ∧ F 53 t.2.1 ∧ F 53 t.2.2.1 ∧ F 53 t.2.2.2) ∧
      |sum4 t - ∑ i ∈ range n, dwVal (x i) * dwVal (y i)| ≤
        3 / 4 / 2 ^ 143 * ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := by
  have hu := u_pos 53
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have h0 := twoSum_zero 53 (F_zero 53)
    have h1 : ∀ k, exLanes 53 (fun _ => 0) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [exLanes, ih]; simp [exAdd, h0, RN_zero]
    have e : exDotTotal 53 0 x y = 0 := by
      unfold exDotTotal
      simp only [Nat.zero_add, show 7 / 8 = 0 from rfl, exLane_zero, h1]
    rw [e]
    simp [sum4, F_zero]
  -- the padded vectors
  have hpad : ∀ (x : ℕ → ℝ × ℝ), (∀ i < n, FPair 53 (x i)) → ∀ i, FPair 53 (dotPad n x i) := by
    intro x hx i
    unfold dotPad
    split_ifs with h
    · exact hx i h
    · exact (DW.of_F 53 (F_zero 53)).fpair
  simp only [exDotTotal]
  set m := (n + 7) / 8 with hm
  have hm1 : 1 ≤ m := by omega
  have hnm : n ≤ 8 * m := by omega
  have hX := hpad x hx
  have hY := hpad y hy
  set X := dotPad n x with hXd
  set Y := dotPad n y with hYd
  set f : ℕ → ℝ := fun i => dwVal (X i) * dwVal (Y i) with hf
  have hf0 : ∀ i, n ≤ i → f i = 0 := fun i hi => by simp [hf, hXd, dotPad, not_lt.mpr hi, dwVal]
  have hfn : ∀ i ∈ range n, f i = dwVal (x i) * dwVal (y i) := fun i hi => by
    simp [hf, hXd, hYd, dotPad, mem_range.mp hi]
  have e1 : ∑ i ∈ range n, dwVal (x i) * dwVal (y i) = ∑ j ∈ range 8, ∑ k ∈ range m, f (8 * k + j) := by
    rw [← sum_lanes, sum_pad f n _ hnm hf0]
    exact (sum_congr rfl hfn).symm
  have e2 : ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| = ∑ j ∈ range 8, ∑ k ∈ range m, |f (8 * k + j)| := by
    rw [← sum_lanes (fun i => |f i|), sum_pad (fun i => |f i|) n _ hnm fun i hi => by simp [hf0 i hi]]
    exact (sum_congr rfl fun i hi => by rw [hfn i hi]).symm
  rw [e1, e2]
  -- the lanes
  set K := (m + 31) / 32 with hKd
  have hK : K ≤ 2 ^ 16 := by omega
  have hKr : (K : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hK
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  obtain ⟨b0, b1⟩ := exB2_le hK0 hKr
  obtain ⟨l0, l1⟩ := exLoss_53 hK0 hKr
  have hsmall := exLanes8_le hK0 hKr
  obtain ⟨g0, g1⟩ := exGrow_53 hK
  have g3 : 0 < (1 + u 53) ^ 3 := by positivity
  set z : ℕ → ℝ × ℝ × ℝ × ℝ := fun j => exLane 53 (fun k => X (8 * k + j)) (fun k => Y (8 * k + j)) m with hz
  set V : ℕ → ℝ := fun j => ∑ k ∈ range m, f (8 * k + j)
  set S : ℕ → ℝ := fun j => ∑ k ∈ range m, |f (8 * k + j)|
  have hS0 : ∀ j, 0 ≤ S j := fun j => sum_nonneg fun _ _ => abs_nonneg _
  have hlane : ∀ j, _ := fun j => exLane_bounds 53 (by norm_num) (fun k => X (8 * k + j))
    (fun k => Y (8 * k + j)) m hm1 (fun k _ => hX _) fun k _ => hY _
  have hQ : ∀ j, _ := fun j => sum_hi_le (fun k => X (8 * k + j)) (fun k => Y (8 * k + j)) m (fun k _ => hX _)
    fun k _ => hY _
  simp only [← hKd] at hlane
  generalize (1 + u 53) ^ 3 = g at *
  generalize exGrow 53 K = G at *
  have hB : ∀ j, G * ∑ k ∈ range m, |(X (8 * k + j)).1 * (Y (8 * k + j)).1| ≤ G * g * S j := fun j => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ j) g0.le
  have hGg : 0 < G * g := mul_pos g0 g3
  obtain ⟨t1, -, -, -, -, t6⟩ := exLanes_bounds 53 (by norm_num) z (fun j => G * g * S j) (M := K + 35)
    (Λ := exB2 35 2499 K) (Γ := 3 * K * exB2 35 2499 K) (by positivity) b0 (by positivity) 8
    (fun j _ => ⟨(hlane j).1.1, (hlane j).1.2.1, (hlane j).1.2.2.1⟩)
    fun j _ => ⟨(hlane j).2.1.trans (hB j),
      (hlane j).2.2.1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB j) (by positivity)) hu.le),
      (hlane j).2.2.2.1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB j) b0) (by positivity)),
      (hlane j).2.2.2.2.1.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB j) (by positivity)) (by positivity))⟩
  refine ⟨t1, ?_⟩
  rw [← mul_sum] at t6
  simp only [Nat.cast_ofNat] at t6
  have hT0 : 0 ≤ ∑ j ∈ range 8, S j := sum_nonneg fun j _ => hS0 j
  have hlanes : |∑ j ∈ range 8, sum4 (z j) - ∑ j ∈ range 8, V j| ≤
      u 53 ^ 3 * (44100 * (G * g * ∑ j ∈ range 8, S j)) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun j _ => (hlane j).2.2.2.2.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul l1 (hB j) (mul_nonneg g0.le (sum_nonneg fun _ _ => abs_nonneg _)) (by norm_num)
  change |sum4 (exLanes 53 z 8) - ∑ j ∈ range 8, V j| ≤ 3 / 4 / 2 ^ 143 * ∑ j ∈ range 8, S j
  have g56 : (1 : ℝ) ≤ (1 + u 53) ^ (7 * 8) := one_le_pow₀ (by linarith)
  generalize (1 + u 53) ^ (7 * 8) = D at *
  generalize ∑ j ∈ range 8, S j = T at *
  generalize ∑ j ∈ range 8, sum4 (z j) = Z at *
  generalize ∑ j ∈ range 8, V j = W at *
  generalize sum4 (exLanes 53 z 8) = t at *
  generalize (8 * ((3 * 8 + 11) * exB2 (K + 35) (exB2 35 2499 K) 8 + 3 * (3 * K * exB2 35 2499 K)) : ℝ) = E at *
  have h1 : G * g * T ≤ D * (G * g * T) := le_mul_of_one_le_left (by positivity) g56
  calc |t - W| = |(t - Z) + (Z - W)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ u 53 ^ 4 * (D * (E * (G * g * T))) + u 53 ^ 3 * (44100 * (D * (G * g * T))) :=
        add_le_add t6 (hlanes.trans (by gcongr))
    _ = u 53 ^ 3 * (u 53 * E) * (D * (G * g) * T) + u 53 ^ 3 * 44100 * (D * (G * g) * T) := by ring
    _ ≤ u 53 ^ 3 * 3 * (D * (G * g) * T) + u 53 ^ 3 * 44100 * (D * (G * g) * T) := by gcongr
    _ = u 53 ^ 3 * 44103 * (D * (G * g)) * T := by ring
    _ ≤ u 53 ^ 3 * 44103 * (1 + 1 / 2 ^ 32) * T := by gcongr
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        rw [u_at_53]
        norm_num

/-- the rounding of a total within `2^{-143}S` of `X` -/
theorem nearestDD_total (even : ℝ → Prop) {t : ℝ × ℝ × ℝ × ℝ} (ht : F 53 t.1 ∧ F 53 t.2.1 ∧ F 53 t.2.2.1 ∧ F 53 t.2.2.2)
    {X S : ℝ} (hS : 0 ≤ S) (h : |sum4 t - X| ≤ 3 / 4 / 2 ^ 143 * S) :
    FPair 53 (nearestDD 53 even t) ∧
      |dwVal (nearestDD 53 even t) - X| ≤ 1 / 2 ^ 106 * |X| + 1 / 2 ^ 143 * S := by
  obtain ⟨h1, h2⟩ := nearestDD_err 53 le_rfl even t ht
  refine ⟨h1, ?_⟩
  rw [show t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = sum4 t from rfl, u_at_53] at h2
  have h3 : |sum4 t| ≤ |X| + 3 / 4 / 2 ^ 143 * S := by
    calc |sum4 t| = |X + (sum4 t - X)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  calc _ = |(dwVal (nearestDD 53 even t) - sum4 t) + (sum4 t - X)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (1 / 2 ^ 53) ^ 2 * (|X| + 3 / 4 / 2 ^ 143 * S) + 3 / 4 / 2 ^ 143 * S := by
        refine add_le_add (h2.trans ?_) h
        gcongr
    _ = 1 / 2 ^ 106 * |X| + (3 / 4 / 2 ^ 249 + 3 / 4 / 2 ^ 143) * S := by ring
    _ ≤ _ := by
        have : (3 / 4 / 2 ^ 249 + 3 / 4 / 2 ^ 143 : ℝ) ≤ 1 / 2 ^ 143 := by norm_num
        gcongr

/-- `dd_dot` without `fast` on up to `2^{24}` pairs with `|x_ℓ| ≤ u|x_h|`, as every double word has: two floats with
`|ℓ| ≤ u|h|`, within `2^{-106}|∑ x_i y_i| + 2^{-143} ∑|x_i y_i|` of `∑ x_i y_i` -/
theorem exactDot_53 (even : ℝ → Prop) (n : ℕ) (hn : n ≤ 2 ^ 24) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < n, FPair 53 (x i))
    (hy : ∀ i < n, FPair 53 (y i)) : FPair 53 (exactDot 53 even n x y) ∧
      |dwVal (exactDot 53 even n x y) - ∑ i ∈ range n, dwVal (x i) * dwVal (y i)| ≤
        1 / 2 ^ 106 * |∑ i ∈ range n, dwVal (x i) * dwVal (y i)| +
          1 / 2 ^ 143 * ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := by
  obtain ⟨h1, h2⟩ := exDotTotal_53 n hn x y hx hy
  exact nearestDD_total even h1 (sum_nonneg fun _ _ => abs_nonneg _) h2

/-- an entry of `dd_matvec` without `fast`, or of a `dd_matmul` with a dimension below `OZAKI_MIN`, for an inner
dimension up to `2^{21}` -/
theorem exactRow_53 (even : ℝ → Prop) (m : ℕ) (hm : m ≤ 2 ^ 21) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < m, FPair 53 (x i))
    (hy : ∀ i < m, FPair 53 (y i)) : FPair 53 (exactRow 53 even m x y) ∧
      |dwVal (exactRow 53 even m x y) - ∑ i ∈ range m, dwVal (x i) * dwVal (y i)| ≤
        1 / 2 ^ 106 * |∑ i ∈ range m, dwVal (x i) * dwVal (y i)| +
          1 / 2 ^ 143 * ∑ i ∈ range m, |dwVal (x i) * dwVal (y i)| := by
  obtain ⟨h1, h2⟩ := exLane_53 x y m hm hx hy
  exact nearestDD_total even h1 (sum_nonneg fun _ _ => abs_nonneg _) h2

end ExpansionBounds
