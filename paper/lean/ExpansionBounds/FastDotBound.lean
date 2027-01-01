import ExpansionBounds.FastDotSum

/-!
# The bound of the fast double-double dot product

For `n ≥ 1` pairs in runs of `R = min(8, ⌈n/8⌉)` steps, `K = ⌈n/64⌉` runs and `L = min(8, n)` lanes, `dd_dot` with
`fast` returns a double word within `(1 + u)^{3K+25} (C_R + C_K + 3(L - 1)) u² ∑|x_i y_i|` of `∑ x_i y_i`
(`fastDot_bounds`), with `C_1 = 6`, `C_R = (R + 2)(R + 5)/2` for `R ≥ 2`, `C_K = 0` for one run and
`C_K = 1 + u(K + 4)³/3` for more. At `p = 53` that is at most `88u²` for `n ≤ 2^{24}` (`fastDot_53`), and for
`n ≤ 64` at most `86u²` and a little more (`fastDot_53_short`).
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) [Prec_gt_0 p]

omit [Prec_gt_0 p] in
theorem u_le_64 (hp : 6 ≤ p) : u p ≤ 1 / 64 := by
  unfold u
  calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 / 64 := by norm_num

omit [Prec_gt_0 p] in
/-- the leading parts' product against the exact one: `|x_h y_h| ≤ (1 + u)³|xy|` -/
theorem fpair_hi_mul_le (hp : 6 ≤ p) {x y : ℝ × ℝ} (hx : FPair p x) (hy : FPair p y) :
    |x.1 * y.1| ≤ (1 + u p) ^ 3 * |dwVal x * dwVal y| := by
  have hu := u_pos p
  have hu6 := u_le_64 p hp
  have hi : ∀ {z : ℝ × ℝ}, FPair p z → (1 - u p) * |z.1| ≤ |dwVal z| := by
    intro z hz
    have h1 := hz.2.2
    have h2 : |z.1| ≤ |dwVal z| + |z.2| := by
      calc |z.1| = |dwVal z + -z.2| := by unfold dwVal; ring_nf
        _ ≤ |dwVal z| + |-z.2| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    linarith
  have h1 : 1 ≤ (1 + u p) ^ 3 * (1 - u p) ^ 2 := by nlinarith [pow_pos hu 2, pow_pos hu 3, pow_pos hu 4]
  rw [abs_mul, abs_mul]
  calc |x.1| * |y.1| = 1 * (|x.1| * |y.1|) := (one_mul _).symm
    _ ≤ (1 + u p) ^ 3 * (1 - u p) ^ 2 * (|x.1| * |y.1|) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + u p) ^ 3 * (((1 - u p) * |x.1|) * ((1 - u p) * |y.1|)) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (hi hx) (hi hy) (mul_nonneg (by linarith) (abs_nonneg _)) (abs_nonneg _)

omit [Prec_gt_0 p] in
/-- `e_A = 3u²/(1 - 4u)` against powers of `1 + u` -/
theorem eA_le (hp : 6 ≤ p) : 0 ≤ eA p ∧ eA p ≤ 3 * u p ^ 2 * (1 + u p) ^ 5 ∧ eA p ≤ u p := by
  have hu := u_pos p
  have hu6 := u_le_64 p hp
  have h4 : 0 < 1 - 4 * u p := by linarith
  have h1 : 1 ≤ (1 + u p) ^ 5 * (1 - 4 * u p) := by
    have h2 : (1 + u p) ^ 5 * (1 - 4 * u p) =
        1 + u p * (1 - 10 * u p - 30 * u p ^ 2 - 35 * u p ^ 3 - 19 * u p ^ 4 - 4 * u p ^ 5) := by ring
    have h3 : ∀ k : ℕ, u p ^ (k + 1) ≤ 1 / 64 * (1 : ℝ) := fun k => by
      calc u p ^ (k + 1) = u p * u p ^ k := by ring
        _ ≤ 1 / 64 * 1 := mul_le_mul hu6 (pow_le_one₀ hu.le (by linarith)) (by positivity) (by norm_num)
    have h5 : u p ^ 2 ≤ 1 / 64 * (1 / 64) := by nlinarith
    have h6 : u p ^ 3 ≤ 1 / 64 * (1 / 64) := by nlinarith [pow_pos hu 2]
    have h7 : u p ^ 4 ≤ 1 / 64 * (1 / 64) := by nlinarith [pow_pos hu 2, pow_pos hu 3]
    have h8 : u p ^ 5 ≤ 1 / 64 * (1 / 64) := by nlinarith [pow_pos hu 2, pow_pos hu 3, pow_pos hu 4]
    rw [h2]
    nlinarith
  refine ⟨by unfold eA; positivity, ?_, ?_⟩
  · unfold eA
    rw [div_le_iff₀ h4]
    calc 3 * u p ^ 2 = 3 * u p ^ 2 * 1 := (mul_one _).symm
      _ ≤ 3 * u p ^ 2 * ((1 + u p) ^ 5 * (1 - 4 * u p)) := by gcongr
      _ = _ := by ring
  · unfold eA
    rw [div_le_iff₀ h4]
    nlinarith

/-- `dd_dot` with `fast` on `n ≥ 1` pairs each: a double word, and its error -/
theorem fastDot_bounds (hp : 6 ≤ p) (n : ℕ) (hn : 1 ≤ n) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < n, FPair p (x i))
    (hy : ∀ i < n, FPair p (y i)) (hK : u p * ((1 + u p) ^ (3 * ((n + 63) / 64) + 25) *
      (dotRunC (min 8 ((n + 7) / 8)) + dotFoldC p ((n + 63) / 64))) ≤ 1) :
    DW p (fastDot p n x y) ∧
      |dwVal (fastDot p n x y) - ∑ i ∈ range n, dwVal (x i) * dwVal (y i)| ≤
        u p ^ 2 * (1 + u p) ^ (3 * ((n + 63) / 64) + 25) *
          ((dotRunC (min 8 ((n + 7) / 8)) + dotFoldC p ((n + 63) / 64) + 3 * (((min 8 n : ℕ) : ℝ) - 1)) *
            ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)|) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  have hp1 : 1 < p := by omega
  obtain ⟨he0, he1, he2⟩ := eA_le p hp
  have hKm : ((n + 7) / 8 + 7) / 8 = (n + 63) / 64 := by omega
  set m := (n + 7) / 8 with hm
  set K := (n + 63) / 64
  set C := dotRunC (min 8 m) + dotFoldC p K with hC
  have hC0 : 0 ≤ C := add_nonneg (dotRunC_pos _).le (dotFoldC_nonneg p _)
  -- the padded vectors
  have hpad : ∀ (x : ℕ → ℝ × ℝ), (∀ i < n, FPair p (x i)) → ∀ i, FPair p (dotPad n x i) := by
    intro x hx i
    unfold dotPad
    split_ifs with h
    · exact hx i h
    · exact (DW.of_F p (F_zero p)).fpair
  set X := dotPad n x
  set Y := dotPad n y
  have hX := hpad x hx
  have hY := hpad y hy
  set f : ℕ → ℝ := fun i => dwVal (X i) * dwVal (Y i) with hf
  have hf0 : ∀ i, n ≤ i → f i = 0 := fun i hi => by simp [hf, X, dotPad, not_lt.mpr hi, dwVal]
  have hfn : ∀ i ∈ range n, f i = dwVal (x i) * dwVal (y i) := fun i hi => by
    simp [hf, X, Y, dotPad, mem_range.mp hi]
  have hnm : n ≤ 8 * m := by omega
  have e1 : ∑ i ∈ range n, dwVal (x i) * dwVal (y i) = ∑ j ∈ range 8, ∑ k ∈ range m, f (8 * k + j) := by
    rw [← sum_lanes, sum_pad f n _ hnm hf0]
    exact (sum_congr rfl hfn).symm
  have e2 : ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| = ∑ j ∈ range 8, ∑ k ∈ range m, |f (8 * k + j)| := by
    rw [← sum_lanes (fun i => |f i|), sum_pad (fun i => |f i|) n _ hnm fun i hi => by simp [hf0 i hi]]
    exact (sum_congr rfl fun i hi => by rw [hfn i hi]).symm
  rw [e1, e2]
  set z : ℕ → ℝ × ℝ := fun j => dotLane p (fun k => X (8 * k + j)) (fun k => Y (8 * k + j)) m with hz
  set V : ℕ → ℝ := fun j => ∑ k ∈ range m, f (8 * k + j)
  set S : ℕ → ℝ := fun j => ∑ k ∈ range m, |f (8 * k + j)|
  have hS0 : ∀ j, 0 ≤ S j := fun j => sum_nonneg fun _ _ => abs_nonneg _
  set G := (1 + u p) ^ (3 * K + 25) with hG
  have hG0 : 0 < G := by positivity
  -- a lane against its own products
  have hlane : ∀ j, DW p (z j) ∧ |dwVal (z j) - V j| ≤ u p ^ 2 * G * (C * S j) := by
    intro j
    obtain ⟨h1, h2⟩ := dotLane_bounds p hp1 (fun k => X (8 * k + j)) (fun k => Y (8 * k + j)) m (by omega)
      (fun k _ => hX _) fun k _ => hY _
    rw [hKm] at h2
    refine ⟨h1, h2.trans ?_⟩
    have hq : ∑ k ∈ range m, |(X (8 * k + j)).1 * (Y (8 * k + j)).1| ≤ (1 + u p) ^ 3 * S j := by
      rw [mul_sum]
      exact sum_le_sum fun k _ => fpair_hi_mul_le p hp (hX _) (hY _)
    calc _ ≤ u p ^ 2 * (1 + u p) ^ (3 * K + 22) * (C * ((1 + u p) ^ 3 * S j)) := by gcongr
      _ = _ := by rw [hG, pow_add, pow_add]; ring
  have hW : ∀ j, |dwVal (z j)| ≤ (1 + u p) * S j := by
    intro j
    have h1 : |V j| ≤ S j := abs_sum_le_sum_abs _ _
    have h2 := (hlane j).2
    have h3 : u p ^ 2 * G * (C * S j) ≤ u p * S j := by
      calc _ = u p * (u p * (G * C)) * S j := by ring
        _ ≤ u p * 1 * S j := by
            have := hS0 j
            gcongr
        _ = _ := by ring
    calc |dwVal (z j)| = |(dwVal (z j) - V j) + V j| := by ring_nf
      _ ≤ |dwVal (z j) - V j| + |V j| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- lanes past the vector's end are zero
  set L := min 8 n with hL
  have hzero : ∀ j, L ≤ j → j < 8 → z j = 0 := by
    intro j hj hj8
    have hS : S j = 0 := sum_eq_zero fun k _ => by simp [hf0 (8 * k + j) (by omega)]
    have h1 := hW j
    rw [hS, mul_zero] at h1
    have h2 : dwVal (z j) = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have h3 : (z j).1 = 0 := by
      have := (hlane j).1.2.2
      rw [show (z j).1 + (z j).2 = 0 from h2, RN_zero] at this
      exact this.symm
    have h4 : (z j).2 = 0 := by
      have : (z j).1 + (z j).2 = 0 := h2
      linarith
    exact Prod.ext h3 h4
  set z' : ℕ → ℝ × ℝ := fun j => if j < 8 then z j else 0 with hz'
  have hcong : ∀ k ≤ 8, dotSum p z k = dotSum p z' k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun h => by rw [dotSum, dotSum, ih (by omega)]; simp [hz', show k < 8 by omega]
  have hz0 : ∀ j, L ≤ j → z' j = 0 := fun j hj => by
    simp only [hz']
    split_ifs with h
    · exact hzero j hj h
    · rfl
  have hzz : ∀ j < 8, z' j = z j := fun j hj => by simp [hz', hj]
  obtain ⟨s1, -, s3⟩ := dotSum_bounds p (by omega) he0 z' (fun j => (1 + u p) * S j) L (by omega)
    (fun j hj => by rw [hzz j (by omega)]; exact (hlane j).1) fun j hj => by
      rw [hzz j (by omega)]
      exact hW j
  have hres : fastDot p n x y = dotSum p z' L := by
    show dotSum p z 8 = _
    rw [hcong 8 le_rfl, show 8 = L + (8 - L) by omega]
    exact dotSum_zeros p z' L s1 hz0 _
  have hsz : ∑ j ∈ range L, dwVal (z' j) = ∑ j ∈ range 8, dwVal (z j) := by
    rw [← sum_pad (fun j => dwVal (z' j)) L 8 (by omega) fun j hj => by simp [hz0 j hj, dwVal]]
    exact sum_congr rfl fun j hj => by rw [hzz j (mem_range.mp hj)]
  rw [hres]
  refine ⟨s1, ?_⟩
  rw [hsz] at s3
  have hL1 : (0 : ℝ) ≤ ((L : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (L : ℕ) := by exact_mod_cast (by omega : 1 ≤ L)
    linarith
  have hT : 0 ≤ ∑ j ∈ range 8, S j := sum_nonneg fun j _ => hS0 j
  have hSL : ∑ j ∈ range L, (1 + u p) * S j ≤ (1 + u p) * ∑ j ∈ range 8, S j := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => hS0 j
  have hA : eA p * (1 + eA p) ^ L * (1 + u p) ≤ 3 * (u p ^ 2 * G) := by
    have h1 : (1 + eA p) ^ L ≤ (1 + u p) ^ 8 := by
      calc (1 + eA p) ^ L ≤ (1 + u p) ^ L := by gcongr
        _ ≤ _ := pow_le_pow_right₀ hg (by omega)
    calc _ ≤ 3 * u p ^ 2 * (1 + u p) ^ 5 * (1 + u p) ^ 8 * (1 + u p) := by gcongr
      _ = 3 * (u p ^ 2 * (1 + u p) ^ 14) := by ring
      _ ≤ _ := by
          have : (1 + u p) ^ 14 ≤ G := pow_le_pow_right₀ hg (by omega)
          gcongr
  have hsum : |∑ j ∈ range 8, dwVal (z j) - ∑ j ∈ range 8, V j| ≤ u p ^ 2 * G * (C * ∑ j ∈ range 8, S j) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (hlane j).2)
  calc _ = |(dwVal (dotSum p z' L) - ∑ j ∈ range 8, dwVal (z j)) +
          (∑ j ∈ range 8, dwVal (z j) - ∑ j ∈ range 8, V j)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ eA p * (1 + eA p) ^ L * ((L - 1) * ((1 + u p) * ∑ j ∈ range 8, S j)) +
          u p ^ 2 * G * (C * ∑ j ∈ range 8, S j) := by
        refine add_le_add (s3.trans ?_) hsum
        gcongr
    _ = (eA p * (1 + eA p) ^ L * (1 + u p)) * ((L - 1) * ∑ j ∈ range 8, S j) +
          u p ^ 2 * G * (C * ∑ j ∈ range 8, S j) := by ring
    _ ≤ 3 * (u p ^ 2 * G) * ((L - 1) * ∑ j ∈ range 8, S j) + u p ^ 2 * G * (C * ∑ j ∈ range 8, S j) := by
        gcongr
    _ = _ := by ring

/-! ### At `p = 53` -/

omit [Prec_gt_0 p] in
/-- `(1 + u)^N ≤ 1/(1 - Nu)` -/
theorem one_add_u_pow_le (N : ℕ) (hu1 : u p ≤ 1) (hN : N * u p < 1) : (1 + u p) ^ N ≤ 1 / (1 - N * u p) := by
  have hu := u_pos p
  have h1 : 1 - N * u p ≤ (1 - u p) ^ N := by
    have := one_add_mul_le_pow (a := -u p) (by linarith) N
    calc 1 - N * u p = 1 + N * -u p := by ring
      _ ≤ (1 + -u p) ^ N := this
      _ = _ := by ring_nf
  have h2 : (1 + u p) ^ N * (1 - u p) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [le_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2

theorem u_at_53 : u 53 = 1 / 2 ^ 53 := by
  unfold u
  norm_num

instance : Prec_gt_0 53 := ⟨by norm_num⟩

theorem dotRunC_le_65 (n : ℕ) : dotRunC (min 8 n) ≤ 65 := by
  refine (dotRunC_mono (min_le_left 8 n)).trans ?_
  norm_num [dotRunC]

/-- the constants at `p = 53` for `1 ≤ n ≤ 2^{24}` -/
theorem fastDot_53_gen (n : ℕ) (hn : 1 ≤ n) (hn24 : n ≤ 2 ^ 24) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < n, FPair 53 (x i))
    (hy : ∀ i < n, FPair 53 (y i)) : DW 53 (fastDot 53 n x y) ∧
      |dwVal (fastDot 53 n x y) - ∑ i ∈ range n, dwVal (x i) * dwVal (y i)| ≤
        (1 + 1 / 2 ^ 32) * (dotRunC (min 8 ((n + 7) / 8)) + dotFoldC 53 ((n + 63) / 64) +
          3 * (((min 8 n : ℕ) : ℝ) - 1)) / 2 ^ 106 * ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := by
  have hK : (n + 63) / 64 ≤ 2 ^ 18 := by omega
  have hKr : (((n + 63) / 64 : ℕ) : ℝ) ≤ 2 ^ 18 := by exact_mod_cast hK
  have hG : (1 + u 53) ^ (3 * ((n + 63) / 64) + 25) ≤ 1 + 1 / 2 ^ 32 := by
    have h1 : (1 + u 53) ^ (3 * ((n + 63) / 64) + 25) ≤ (1 + u 53) ^ (3 * 2 ^ 18 + 25) :=
      pow_le_pow_right₀ (by linarith [u_pos 53]) (by omega)
    refine h1.trans ((one_add_u_pow_le 53 _ ?_ ?_).trans ?_) <;> rw [u_at_53] <;> norm_num
  have hR0 := dotRunC_pos (min 8 ((n + 7) / 8))
  have hR := dotRunC_le_65 ((n + 7) / 8)
  have hF0 := dotFoldC_nonneg 53 ((n + 63) / 64)
  have hF : dotFoldC 53 ((n + 63) / 64) ≤ 2 := by
    unfold dotFoldC
    split_ifs
    · norm_num
    · rw [u_at_53]
      have h0 : (0 : ℝ) ≤ (((n + 63) / 64 : ℕ) : ℝ) := Nat.cast_nonneg _
      have : ((((n + 63) / 64 : ℕ) : ℝ) + 4) ^ 3 ≤ (2 ^ 18 + 4) ^ 3 := by gcongr
      nlinarith
  obtain ⟨h1, h2⟩ := fastDot_bounds 53 (by norm_num) n hn x y hx hy (by
    have := u_pos 53
    calc _ ≤ u 53 * ((1 + 1 / 2 ^ 32) * (65 + 2)) := by gcongr
      _ ≤ 1 := by rw [u_at_53]; norm_num)
  refine ⟨h1, h2.trans ?_⟩
  have hL : (0 : ℝ) ≤ ((min 8 n : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ ((min 8 n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ min 8 n)
    linarith
  have hS : 0 ≤ ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := sum_nonneg fun _ _ => abs_nonneg _
  calc _ ≤ u 53 ^ 2 * (1 + 1 / 2 ^ 32) * ((dotRunC (min 8 ((n + 7) / 8)) + dotFoldC 53 ((n + 63) / 64) +
          3 * (((min 8 n : ℕ) : ℝ) - 1)) * ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)|) := by gcongr
    _ = _ := by rw [u_at_53]; ring

theorem min8_le (n : ℕ) : ((min 8 n : ℕ) : ℝ) ≤ 8 := by exact_mod_cast min_le_left 8 n

/-- for `1 ≤ n ≤ 64`, one run: `C_R + 3(L - 1)`, at most 86, for `R = ⌈n/8⌉` steps and `L = min(8, n)` lanes -/
theorem fastDot_53_short (n : ℕ) (hn : 1 ≤ n) (hn64 : n ≤ 64) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < n, FPair 53 (x i))
    (hy : ∀ i < n, FPair 53 (y i)) :
    |dwVal (fastDot 53 n x y) - ∑ i ∈ range n, dwVal (x i) * dwVal (y i)| ≤
      (1 + 1 / 2 ^ 32) * (dotRunC ((n + 7) / 8) + 3 * (((min 8 n : ℕ) : ℝ) - 1)) / 2 ^ 106 *
        ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := by
  have h := (fastDot_53_gen n hn (by omega) x y hx hy).2
  rwa [show min 8 ((n + 7) / 8) = (n + 7) / 8 by omega, show (n + 63) / 64 = 1 by omega,
    show dotFoldC 53 1 = 0 by simp [dotFoldC], add_zero] at h

/-- `dd_dot` with `fast` at `p = 53` for `n ≤ 2^{24}`, on pairs with `|x_ℓ| ≤ u|x_h|` as every double word has: a
double word within `88u² ∑|x_i y_i|` of `∑ x_i y_i`, `u² = 2^{-106}` -/
theorem fastDot_53 (n : ℕ) (hn : n ≤ 2 ^ 24) (x y : ℕ → ℝ × ℝ) (hx : ∀ i < n, FPair 53 (x i))
    (hy : ∀ i < n, FPair 53 (y i)) : DW 53 (fastDot 53 n x y) ∧
      |dwVal (fastDot 53 n x y) - ∑ i ∈ range n, dwVal (x i) * dwVal (y i)| ≤
        88 / 2 ^ 106 * ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have h0 := twoSum_zero_left 53 (by norm_num) (F_zero 53)
    have hl : dotLane 53 (fun _ => 0) (fun _ => 0) 0 = 0 := by
      simp [dotLane, runLoop, dotFold, dotFinish, h0, RN_zero]
    have hz : ∀ k, dotSum 53 (fun _ => 0) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [dotSum, ih]
        exact accDWPlusDW_zero 53 (DW.of_F 53 (F_zero 53))
    have e : fastDot 53 0 x y = 0 := by
      simp only [fastDot, dotPad, Nat.not_lt_zero, ite_false]
      simpa [hl] using hz 8
    rw [e]
    exact ⟨DW.of_F 53 (F_zero 53), by simp [dwVal]⟩
  · obtain ⟨h1, h2⟩ := fastDot_53_gen n hn1 hn x y hx hy
    refine ⟨h1, h2.trans ?_⟩
    have hS : 0 ≤ ∑ i ∈ range n, |dwVal (x i) * dwVal (y i)| := sum_nonneg fun _ _ => abs_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hS
    have hR := dotRunC_le_65 ((n + 7) / 8)
    have hL := min8_le n
    have hF : dotFoldC 53 ((n + 63) / 64) ≤ 1 + 7 / 10 := by
      unfold dotFoldC
      split_ifs
      · norm_num
      · rw [u_at_53]
        have h0 : (0 : ℝ) ≤ (((n + 63) / 64 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hKr : (((n + 63) / 64 : ℕ) : ℝ) ≤ 2 ^ 18 := by exact_mod_cast (by omega : (n + 63) / 64 ≤ 2 ^ 18)
        have : ((((n + 63) / 64 : ℕ) : ℝ) + 4) ^ 3 ≤ (2 ^ 18 + 4) ^ 3 := by gcongr
        nlinarith
    gcongr
    nlinarith

end ExpansionBounds
