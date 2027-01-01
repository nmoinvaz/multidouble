import ExpansionBounds.FastDot

/-!
# The error of the fast double-double dot product

The runs of a lane folded into its total (`dotFolds_bounds`) and rounded (`dotFinish_bounds`), a lane
(`dotLane_bounds`), and the 8 lanes added (`dotSum_bounds`).
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) [Prec_gt_0 p]

/-! ### The runs folded into a total -/

/-- one addition to a total with `|s| ≤ A_0`, `|e_h| ≤ u A_1` and `|e_ℓ| ≤ u² A_2` of two floats with `|v_h| ≤ B_0`
and `|v_ℓ| ≤ u B_1`: the new total's parts, with `C_1 = A_1 + A_0 + B_0 + B_1`, and the loss of its roundings -/
theorem dotFold_bounds (hp : 1 < p) {t : ℝ × ℝ × ℝ} {v : ℝ × ℝ} (ht : F p t.1 ∧ F p t.2.1 ∧ F p t.2.2)
    (hv : F p v.1 ∧ F p v.2) {A0 A1 A2 B0 B1 : ℝ} (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hB0 : 0 ≤ B0)
    (hB1 : 0 ≤ B1) (a0 : |t.1| ≤ A0) (a1 : |t.2.1| ≤ u p * A1) (a2 : |t.2.2| ≤ u p ^ 2 * A2) (b0 : |v.1| ≤ B0)
    (b1 : |v.2| ≤ u p * B1) :
    (F p (dotFold p t v).1 ∧ F p (dotFold p t v).2.1 ∧ F p (dotFold p t v).2.2) ∧
      |(dotFold p t v).1| ≤ (1 + u p) ^ 3 * (A0 + B0) ∧
      |(dotFold p t v).2.1| ≤ u p * ((1 + u p) ^ 3 * (A1 + A0 + B0 + B1)) ∧
      |(dotFold p t v).2.2| ≤ u p ^ 2 * ((1 + u p) ^ 3 * (A2 + 2 * (A1 + A0 + B0 + B1))) ∧
      |(dotFold p t v).1 + (dotFold p t v).2.1 + (dotFold p t v).2.2 - (t.1 + t.2.1 + t.2.2 + dwVal v)| ≤
        u p ^ 3 * ((1 + u p) ^ 3 * (A2 + 4 * (A1 + A0 + B0 + B1))) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨hF0, hF1, hF2⟩ := ht
  simp only [dotFold, dwVal]
  set g := 1 + u p with hgd
  have pz : ∀ {j k : ℕ} {z : ℝ}, j ≤ k → 0 ≤ z → g ^ j * z ≤ g ^ k * z := fun h hz =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg h) hz
  have pw : ∀ {j : ℕ} {z : ℝ}, 0 ≤ z → z ≤ g ^ j * z := fun hz => le_mul_of_one_le_left hz (one_le_pow₀ hg)
  set C1 := A1 + A0 + B0 + B1 with hC1
  have hC1' : 0 ≤ C1 := by positivity
  -- the leading parts
  obtain ⟨s1, s2, s3⟩ := twoSum_le_of_le p hp hF0 hv.1 ((abs_add_le _ _).trans (add_le_add a0 b0))
  have hFs := F_twoSum_fst p t.1 v.1
  have hFc := F_twoSum_snd p t.1 v.1
  generalize (twoSum p t.1 v.1).1 = s at *
  generalize (twoSum p t.1 v.1).2 = c at *
  -- their error into the second level
  have d1 : |t.2.1 + c| ≤ u p * (A1 + A0 + B0) := (abs_add_le _ _).trans (by linarith)
  obtain ⟨t1, t2, t3⟩ := twoSum_le_of_le p hp hF1 hFc d1
  have hFh := F_twoSum_fst p t.2.1 c
  generalize (twoSum p t.2.1 c).1 = h1 at *
  generalize (twoSum p t.2.1 c).2 = α at *
  -- the low part into the second level
  have d2 : |h1 + v.2| ≤ u p * (g ^ 1 * C1) := by
    calc _ ≤ |h1| + |v.2| := abs_add_le _ _
      _ ≤ g * (u p * (A1 + A0 + B0)) + u p * (g ^ 1 * B1) :=
          add_le_add t2 (b1.trans (mul_le_mul_of_nonneg_left (pw hB1) hu.le))
      _ = _ := by rw [hC1]; ring
  obtain ⟨r1, r2, r3⟩ := twoSum_le_of_le p hp hFh hv.2 d2
  have hFh2 := F_twoSum_fst p h1 v.2
  generalize (twoSum p h1 v.2).1 = h2 at *
  generalize (twoSum p h1 v.2).2 = β at *
  -- the two errors, and their sum into the third level
  have hα : |α| ≤ u p ^ 2 * (g ^ 1 * C1) := by
    calc |α| ≤ _ := t3
      _ = u p ^ 2 * (A1 + A0 + B0) := by ring
      _ ≤ u p ^ 2 * C1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw hC1') (by positivity)
  have hβ : |β| ≤ u p ^ 2 * (g ^ 1 * C1) := r3.trans (le_of_eq (by ring))
  obtain ⟨x1, x2⟩ := RN_le_of_le p ((abs_add_le _ _).trans (add_le_add hα hβ))
  generalize RN p (α + β) = δ at *
  have d3 : |t.2.2 + δ| ≤ u p ^ 2 * (g ^ 2 * (A2 + 2 * C1)) := by
    calc _ ≤ |t.2.2| + |δ| := abs_add_le _ _
      _ ≤ u p ^ 2 * (g ^ 2 * A2) + g * (u p ^ 2 * (g ^ 1 * C1) + u p ^ 2 * (g ^ 1 * C1)) :=
          add_le_add (a2.trans (mul_le_mul_of_nonneg_left (pw hA2) (by positivity))) x2
      _ = _ := by ring
  obtain ⟨x3, x4⟩ := RN_le_of_le p d3
  have hFe : F p (RN p (t.2.2 + δ)) := F_RN p _
  generalize RN p (t.2.2 + δ) = ε at *
  refine ⟨⟨hFs, hFh2, hFe⟩, ?_, ?_, ?_, ?_⟩
  · calc |s| ≤ _ := s2
      _ = g ^ 1 * (A0 + B0) := by ring
      _ ≤ _ := pz (by norm_num) (by positivity)
  · calc |h2| ≤ _ := r2
      _ = u p * (g ^ 2 * C1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) hC1') hu.le
  · calc |ε| ≤ _ := x4
      _ = _ := by ring
  · have ee : s + h2 + ε - (t.1 + t.2.1 + t.2.2 + (v.1 + v.2)) = (ε - (t.2.2 + δ)) + (δ - (α + β)) := by
      linear_combination s1 + t1 + r1
    have y1 : |ε - (t.2.2 + δ)| ≤ u p ^ 3 * (g ^ 3 * (A2 + 2 * C1)) := by
      calc _ ≤ _ := x3
        _ = u p ^ 3 * (g ^ 2 * (A2 + 2 * C1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) (by positivity)) (by positivity)
    have y2 : |δ - (α + β)| ≤ u p ^ 3 * (g ^ 3 * (2 * C1)) := by
      calc _ ≤ _ := x1
        _ = u p ^ 3 * (g ^ 1 * (2 * C1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) (by positivity)) (by positivity)
    rw [ee]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add y1 y2
      _ = _ := by ring

/-- `r` double words `v i`, `|(v i)_h| ≤ B i`, folded into a total: its parts on three levels, and their sum within
`O(r³u³)` of the exact one -/
theorem dotFolds_bounds (hp : 1 < p) (v : ℕ → ℝ × ℝ) (B : ℕ → ℝ) (r : ℕ) (hv : ∀ i < r, DW p (v i))
    (hB : ∀ i < r, |(v i).1| ≤ B i) :
    (F p (dotFolds p v r).1 ∧ F p (dotFolds p v r).2.1 ∧ F p (dotFolds p v r).2.2) ∧
      |(dotFolds p v r).1| ≤ (1 + u p) ^ (3 * r) * ∑ i ∈ range r, B i ∧
      |(dotFolds p v r).2.1| ≤ u p * ((1 + u p) ^ (3 * r) * ((r + 1) * ∑ i ∈ range r, B i)) ∧
      |(dotFolds p v r).2.2| ≤ u p ^ 2 * ((1 + u p) ^ (3 * r) * (r * (r + 3) * ∑ i ∈ range r, B i)) ∧
      |(dotFolds p v r).1 + (dotFolds p v r).2.1 + (dotFolds p v r).2.2 - ∑ i ∈ range r, dwVal (v i)| ≤
        u p ^ 3 * ((1 + u p) ^ (3 * r) * (r * (r + 2) * (r + 7) / 3 * ∑ i ∈ range r, B i)) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  induction r with
  | zero => simp [dotFolds, F_zero]
  | succ r ih =>
    obtain ⟨hF, h0, h1, h2, h3⟩ := ih (fun i hi => hv i (by omega)) fun i hi => hB i (by omega)
    have hvr := hv r (by omega)
    have hv1 := hB r (by omega)
    have hv2 : |(v r).2| ≤ u p * B r := (dw_lo_le_u p hvr.2.2).trans (mul_le_mul_of_nonneg_left hv1 hu.le)
    have hH0 : 0 ≤ ∑ i ∈ range r, B i := sum_nonneg fun i hi => (abs_nonneg _).trans (hB i (by
      have := mem_range.mp hi
      omega))
    have hb0 : 0 ≤ B r := (abs_nonneg _).trans hv1
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have g1 : (1 : ℝ) ≤ (1 + u p) ^ (3 * r) := one_le_pow₀ hg
    have hG0 : 0 ≤ (1 + u p) ^ (3 * r) := by linarith
    have e1 : (1 + u p) ^ (3 * (r + 1)) = (1 + u p) ^ 3 * (1 + u p) ^ (3 * r) := by ring
    obtain ⟨hF', b0, b1, b2, b3⟩ := dotFold_bounds p hp hF ⟨hvr.1, hvr.2.1⟩ (mul_nonneg hG0 hH0)
      (mul_nonneg hG0 (mul_nonneg (by positivity) hH0)) (mul_nonneg hG0 (mul_nonneg (by positivity) hH0)) hb0 hb0
      h0 h1 h2 hv1 hv2
    simp only [dotFolds, sum_range_succ, e1]
    push_cast
    generalize dotFolds p v r = t at *
    generalize ∑ i ∈ range r, B i = H at *
    generalize ∑ i ∈ range r, dwVal (v i) = X at *
    generalize dwVal (v r) = x at *
    generalize dotFold p t (v r) = t' at *
    generalize B r = b at *
    generalize (1 + u p) ^ (3 * r) = G at *
    have g3 : (1 : ℝ) ≤ (1 + u p) ^ 3 := one_le_pow₀ hg
    generalize (1 + u p) ^ 3 = g at *
    generalize (r : ℝ) = ρ at *
    have hbG : b ≤ G * b := le_mul_of_one_le_left hb0 g1
    have hρb : 0 ≤ ρ * b := mul_nonneg hr0 hb0
    have hρρb : 0 ≤ ρ * (ρ * b) := mul_nonneg hr0 hρb
    have hC1 : G * ((ρ + 1) * H) + G * H + b + b ≤ G * ((ρ + 2) * (H + b)) := by
      calc _ ≤ G * ((ρ + 1) * H) + G * H + G * b + G * b := by linarith
        _ = G * ((ρ + 2) * H + 2 * b) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hG0
    refine ⟨hF', b0.trans ?_, b1.trans ?_, b2.trans ?_, ?_⟩
    · calc g * (G * H + b) ≤ g * (G * H + G * b) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p * (g * (G * ((ρ + 2) * (H + b)))) := by gcongr
        _ = _ := by ring
    · calc _ ≤ u p ^ 2 * (g * (G * (ρ * (ρ + 3) * H) + 2 * (G * ((ρ + 2) * (H + b))))) := by gcongr
        _ = u p ^ 2 * (g * G * (ρ * (ρ + 3) * H + 2 * ((ρ + 2) * (H + b)))) := by ring
        _ ≤ _ := by
            have : ρ * (ρ + 3) * H + 2 * ((ρ + 2) * (H + b)) ≤ (ρ + 1) * (ρ + 1 + 3) * (H + b) := by linarith
            gcongr
    · calc _ = |(t'.1 + t'.2.1 + t'.2.2 - (t.1 + t.2.1 + t.2.2 + x)) + (t.1 + t.2.1 + t.2.2 - X)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ u p ^ 3 * (g * (G * (ρ * (ρ + 3) * H) + 4 * (G * ((ρ + 2) * (H + b))))) +
              u p ^ 3 * (g * G * (ρ * (ρ + 2) * (ρ + 7) / 3 * H)) := by
            refine add_le_add (b3.trans ?_) (h3.trans ?_)
            · gcongr
            · have : G ≤ g * G := le_mul_of_one_le_left hG0 g3
              gcongr
        _ = u p ^ 3 * (g * G * (ρ * (ρ + 3) * H + 4 * ((ρ + 2) * (H + b)) + ρ * (ρ + 2) * (ρ + 7) / 3 * H)) := by
            ring
        _ ≤ _ := by
            have h4 : 0 ≤ ρ * (ρ * (ρ * b)) := mul_nonneg hr0 hρρb
            have : ρ * (ρ + 3) * H + 4 * ((ρ + 2) * (H + b)) + ρ * (ρ + 2) * (ρ + 7) / 3 * H ≤
                (ρ + 1) * (ρ + 1 + 2) * (ρ + 1 + 7) / 3 * (H + b) := by linarith
            gcongr

/-- a double word is its own TwoSum -/
theorem twoSum_of_dw (hp : 1 < p) {z : ℝ × ℝ} (hz : DW p z) : twoSum p z.1 z.2 = z := by
  have h1 : (twoSum p z.1 z.2).1 = z.1 := hz.2.2
  have h2 := twoSum_add p hp hz.1 hz.2.1
  exact Prod.ext h1 (by linarith)

/-- one run goes through its total unchanged -/
theorem dotFinish_one (hp : 1 < p) (v : ℕ → ℝ × ℝ) (hv : DW p (v 0)) : dotFinish p (dotFolds p v 1) = v 0 := by
  have h1 := twoSum_zero_left p hp hv.1
  have h2 := twoSum_zero_left p hp hv.2.1
  have h0 := twoSum_zero_left p hp (F_zero p)
  have h3 := twoSum_of_dw p hp hv
  simp [dotFolds, dotFold, dotFinish, h0, h1, h2, h3, RN_zero, RN_of_F p hv.2.1]

/-- the total of `K` runs rounded to a double word -/
theorem dotFinish_bounds (hp : 1 < p) (v : ℕ → ℝ × ℝ) (B : ℕ → ℝ) (K : ℕ) (hv : ∀ i < K, DW p (v i))
    (hB : ∀ i < K, |(v i).1| ≤ B i) :
    DW p (dotFinish p (dotFolds p v K)) ∧
      |dwVal (dotFinish p (dotFolds p v K)) - ∑ i ∈ range K, dwVal (v i)| ≤
        u p ^ 2 * (1 + u p) ^ (3 * K) * ((1 + u p * (K + 4) ^ 3 / 3) * ∑ i ∈ range K, B i) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨⟨hF1, hF2, hF3⟩, hs, heh, hel, hD⟩ := dotFolds_bounds p hp v B K hv hB
  have hH0 : 0 ≤ ∑ i ∈ range K, B i := sum_nonneg fun i hi => (abs_nonneg _).trans (hB i (mem_range.mp hi))
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have g3 : (1 : ℝ) ≤ (1 + u p) ^ (3 * K) := one_le_pow₀ hg
  simp only [dotFinish]
  generalize dotFolds p v K = t at *
  generalize ∑ i ∈ range K, B i = H at *
  generalize ∑ i ∈ range K, dwVal (v i) = X at *
  generalize (K : ℝ) = k at *
  generalize (1 + u p) ^ (3 * K) = G at *
  have b1 : |t.1 + t.2.1| ≤ G * ((1 + u p * (k + 1)) * H) := by
    calc _ ≤ |t.1| + |t.2.1| := abs_add_le _ _
      _ ≤ G * H + u p * (G * ((k + 1) * H)) := add_le_add hs heh
      _ = _ := by ring
  obtain ⟨s1, s2, s3⟩ := twoSum_le_of_le p hp hF1 hF2 b1
  have hFh := F_twoSum_fst p t.1 t.2.1
  generalize (twoSum p t.1 t.2.1).1 = h at *
  generalize (twoSum p t.1 t.2.1).2 = l at *
  have b2 : |l + t.2.2| ≤ u p * (G * ((1 + u p * (k ^ 2 + 4 * k + 1)) * H)) := by
    calc _ ≤ |l| + |t.2.2| := abs_add_le _ _
      _ ≤ u p * (G * ((1 + u p * (k + 1)) * H)) + u p ^ 2 * (G * (k * (k + 3) * H)) := add_le_add s3 hel
      _ = _ := by ring
  have r1 := (RN_le_of_le p b2).1
  have hFd : F p (RN p (l + t.2.2)) := F_RN p _
  generalize RN p (l + t.2.2) = d at *
  obtain ⟨z1, z2⟩ := twoSum_dw p hp hFh hFd
  refine ⟨z1, ?_⟩
  have ee : dwVal (twoSum p h d) - X = (t.1 + t.2.1 + t.2.2 - X) + (d - (l + t.2.2)) := by
    unfold dwVal
    linear_combination z2 + s1
  rw [ee]
  calc _ ≤ |t.1 + t.2.1 + t.2.2 - X| + |d - (l + t.2.2)| := abs_add_le _ _
    _ ≤ u p ^ 3 * (G * (k * (k + 2) * (k + 7) / 3 * H)) +
          u p * (u p * (G * ((1 + u p * (k ^ 2 + 4 * k + 1)) * H))) := add_le_add hD r1
    _ = u p ^ 2 * G * ((1 + u p * ((k ^ 3 + 12 * k ^ 2 + 26 * k + 3) / 3)) * H) := by ring
    _ ≤ u p ^ 2 * G * ((1 + u p * ((k + 4) ^ 3 / 3)) * H) := by
        have : (k ^ 3 + 12 * k ^ 2 + 26 * k + 3) / 3 ≤ (k + 4) ^ 3 / 3 := by nlinarith
        gcongr
    _ = _ := by ring

/-! ### A lane -/

omit [Prec_gt_0 p] in
/-- the constant of a lane's `K` runs: 0 for one run, which its total returns unchanged -/
noncomputable def dotFoldC (K : ℕ) : ℝ := if K ≤ 1 then 0 else 1 + u p * (K + 4) ^ 3 / 3

omit [Prec_gt_0 p] in
theorem dotFoldC_nonneg (K : ℕ) : 0 ≤ dotFoldC p K := by
  have := u_pos p
  unfold dotFoldC
  split_ifs
  · exact le_rfl
  · positivity

theorem dotRunC_mono {a b : ℕ} (hab : a ≤ b) : dotRunC a ≤ dotRunC b := by
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  unfold dotRunC
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
    nlinarith
  · omega
  · nlinarith

theorem dotRunC_pos (R : ℕ) : 0 < dotRunC R := by
  unfold dotRunC
  split_ifs <;> positivity

/-- run `i` as the pair that goes to the total: a double word within the run's bound, its high part at most
`(1 + u)^{22} Q` -/
theorem dotRunV_bounds (hp : 1 < p) (x y : ℕ → ℝ × ℝ) (i R : ℕ) (hR : 1 ≤ R) (hR8 : R ≤ 8)
    (hx : ∀ l < R, FPair p (x (8 * i + l))) (hy : ∀ l < R, FPair p (y (8 * i + l))) :
    DW p (dotRunV p x y R i) ∧
      |(dotRunV p x y R i).1| ≤ (1 + u p) ^ 22 * ∑ l ∈ range R, |(x (8 * i + l)).1 * (y (8 * i + l)).1| ∧
      |dwVal (dotRunV p x y R i) - ∑ l ∈ range R, dwVal (x (8 * i + l)) * dwVal (y (8 * i + l))| ≤
        u p ^ 2 * (1 + u p) ^ 11 * (dotRunC R * ∑ l ∈ range R, |(x (8 * i + l)).1 * (y (8 * i + l)).1|) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨hF1, hF2, hs, he, hD⟩ := dotRun_bounds p hp (fun l => x (8 * i + l)) (fun l => y (8 * i + l)) R hR hx hy
  have hQ0 : 0 ≤ ∑ l ∈ range R, |(x (8 * i + l)).1 * (y (8 * i + l)).1| := sum_nonneg fun _ _ => abs_nonneg _
  have hC := dotRunC_pos R
  have hRr : (R : ℝ) ≤ 8 := by exact_mod_cast hR8
  simp only [dotRunV]
  set a := dotRun p (fun l => x (8 * i + l)) (fun l => y (8 * i + l)) R
  set Q := ∑ l ∈ range R, |(x (8 * i + l)).1 * (y (8 * i + l)).1|
  have g11 : (1 + u p) ^ (R + 3) ≤ (1 + u p) ^ 11 := pow_le_pow_right₀ hg (by omega)
  have g11' : (1 + u p) ^ R ≤ (1 + u p) ^ 11 := pow_le_pow_right₀ hg (by omega)
  have g10 : 1 + u p * 10 ≤ (1 + u p) ^ 10 := by
    have := one_add_mul_le_pow (a := u p) (by linarith) 10
    push_cast at this
    linarith
  obtain ⟨d1, d2⟩ := twoSum_dw p hp hF1 hF2
  refine ⟨d1, ?_, ?_⟩
  · have b1 : |a.1 + a.2| ≤ (1 + u p) ^ 11 * ((1 + u p) ^ 10 * Q) := by
      calc _ ≤ |a.1| + |a.2| := abs_add_le _ _
        _ ≤ (1 + u p) ^ 11 * Q + u p * (1 + u p) ^ 11 * ((8 + 2) * Q) := by
            refine add_le_add (hs.trans ?_) (he.trans ?_) <;> gcongr
        _ = (1 + u p) ^ 11 * ((1 + u p * 10) * Q) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ _ := (RN_le_of_le p b1).2
      _ = _ := by ring
  · rw [show dwVal (twoSum p a.1 a.2) = dwVal a from d2]
    exact hD.trans (by gcongr)

/-- a lane of `m ≥ 1` steps: a double word, its error from its runs and its total -/
theorem dotLane_bounds (hp : 1 < p) (x y : ℕ → ℝ × ℝ) (m : ℕ) (hm : 1 ≤ m) (hx : ∀ k < m, FPair p (x k))
    (hy : ∀ k < m, FPair p (y k)) :
    DW p (dotLane p x y m) ∧
      |dwVal (dotLane p x y m) - ∑ k ∈ range m, dwVal (x k) * dwVal (y k)| ≤
        u p ^ 2 * (1 + u p) ^ (3 * ((m + 7) / 8) + 22) *
          ((dotRunC (min 8 m) + dotFoldC p ((m + 7) / 8)) * ∑ k ∈ range m, |(x k).1 * (y k).1|) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨r, j, hj1, hj8, rfl⟩ : ∃ r j, 1 ≤ j ∧ j ≤ 8 ∧ m = 8 * r + j :=
    ⟨(m - 1) / 8, (m - 1) % 8 + 1, by omega, by omega, by omega⟩
  have hK : (8 * r + j + 7) / 8 = r + 1 := by omega
  rw [dotLane_eq p x y r j hj1 hj8, hK, sum_runs, sum_runs]
  set len : ℕ → ℕ := fun i => if i < r then 8 else j with hlen
  set v : ℕ → ℝ × ℝ := fun i => dotRunV p x y (len i) i with hv
  set Q : ℕ → ℝ := fun i => ∑ l ∈ range (len i), |(x (8 * i + l)).1 * (y (8 * i + l)).1| with hQ
  set X : ℕ → ℝ := fun i => ∑ l ∈ range (len i), dwVal (x (8 * i + l)) * dwVal (y (8 * i + l)) with hX
  set C := dotRunC (min 8 (8 * r + j)) with hCd
  have hC0 : 0 < C := dotRunC_pos _
  have hQ0 : ∀ i, 0 ≤ Q i := fun i => sum_nonneg fun _ _ => abs_nonneg _
  have hT0 := dotFoldC_nonneg p (r + 1)
  have hrun : ∀ i < r + 1, DW p (v i) ∧ |(v i).1| ≤ (1 + u p) ^ 22 * Q i ∧
      |dwVal (v i) - X i| ≤ u p ^ 2 * (1 + u p) ^ 11 * (C * Q i) := by
    intro i hi
    have hl : 1 ≤ len i ∧ len i ≤ 8 ∧ len i ≤ min 8 (8 * r + j) ∧ 8 * i + len i ≤ 8 * r + j := by
      simp only [hlen]
      split_ifs <;> omega
    obtain ⟨h1, h2, h3⟩ := dotRunV_bounds p hp x y i (len i) hl.1 hl.2.1 (fun l h => hx _ (by omega))
      fun l h => hy _ (by omega)
    refine ⟨h1, h2, h3.trans ?_⟩
    have := dotRunC_mono hl.2.2.1
    have hq := hQ0 i
    simp only [hQ] at hq
    gcongr
  have hSQ0 : 0 ≤ ∑ i ∈ range (r + 1), Q i := sum_nonneg fun i _ => hQ0 i
  have hruns : |∑ i ∈ range (r + 1), dwVal (v i) - ∑ i ∈ range (r + 1), X i| ≤
      u p ^ 2 * (1 + u p) ^ 11 * (C * ∑ i ∈ range (r + 1), Q i) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun i hi => (hrun i (mem_range.mp hi)).2.2
  have g1 : (1 + u p) ^ 11 ≤ (1 + u p) ^ (3 * (r + 1) + 22) := pow_le_pow_right₀ hg (by omega)
  have hfold : DW p (dotFinish p (dotFolds p v (r + 1))) ∧
      |dwVal (dotFinish p (dotFolds p v (r + 1))) - ∑ i ∈ range (r + 1), dwVal (v i)| ≤
        u p ^ 2 * (1 + u p) ^ (3 * (r + 1) + 22) * (dotFoldC p (r + 1) * ∑ i ∈ range (r + 1), Q i) := by
    by_cases hr : r = 0
    · subst hr
      rw [dotFinish_one p hp v (hrun 0 (by norm_num)).1]
      refine ⟨(hrun 0 (by norm_num)).1, ?_⟩
      simp [dotFoldC]
    · obtain ⟨h1, h2⟩ := dotFinish_bounds p hp v (fun i => (1 + u p) ^ 22 * Q i) (r + 1) (fun i hi => (hrun i hi).1)
        fun i hi => (hrun i hi).2.1
      refine ⟨h1, h2.trans (le_of_eq ?_)⟩
      unfold dotFoldC
      rw [ite_eq_right (by omega), ← mul_sum, pow_add]
      ring
  refine ⟨hfold.1, ?_⟩
  calc _ = |(dwVal (dotFinish p (dotFolds p v (r + 1))) - ∑ i ∈ range (r + 1), dwVal (v i)) +
          (∑ i ∈ range (r + 1), dwVal (v i) - ∑ i ∈ range (r + 1), X i)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ u p ^ 2 * (1 + u p) ^ (3 * (r + 1) + 22) * (dotFoldC p (r + 1) * ∑ i ∈ range (r + 1), Q i) +
          u p ^ 2 * (1 + u p) ^ (3 * (r + 1) + 22) * (C * ∑ i ∈ range (r + 1), Q i) :=
        add_le_add hfold.2 (hruns.trans (by gcongr))
    _ = _ := by ring

/-! ### The lanes added -/

/-- AccurateDWPlusDW of a double word and zero is the double word -/
theorem accDWPlusDW_zero {z : ℝ × ℝ} (hz : DW p z) : accDWPlusDW p z 0 = z := by
  obtain ⟨zh, zl⟩ := z
  obtain ⟨h1, h2, h3⟩ := hz
  simp only at h1 h2 h3
  simp [accDWPlusDW, dwAddW, dwAddV, dwAddC, fastTwoSum, twoSum_zero p h1, twoSum_zero p h2, RN_of_F p h2, h3, RN_zero]

theorem accDWPlusDW_zero_left (hp : 1 < p) {z : ℝ × ℝ} (hz : DW p z) : accDWPlusDW p 0 z = z := by
  rw [accDWPlusDW_swap p hp (F_zero p) (F_zero p) hz.1 hz.2.1]
  exact accDWPlusDW_zero p hz

/-- `L ≥ 1` double words, `|z j| ≤ W j`, added in order: `L - 1` sums, each within `e_A` -/
theorem dotSum_bounds (hp : 3 ≤ p) (he : 0 ≤ eA p) (z : ℕ → ℝ × ℝ) (W : ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hz : ∀ j < L, DW p (z j)) (hW : ∀ j < L, |dwVal (z j)| ≤ W j) :
    DW p (dotSum p z L) ∧ |dwVal (dotSum p z L)| ≤ (1 + eA p) ^ L * ∑ j ∈ range L, W j ∧
      |dwVal (dotSum p z L) - ∑ j ∈ range L, dwVal (z j)| ≤
        eA p * (1 + eA p) ^ L * ((L - 1) * ∑ j ∈ range L, W j) := by
  have hp1 : 1 < p := by omega
  have hg : 1 ≤ 1 + eA p := by linarith
  induction L, hL using Nat.le_induction with
  | base =>
    have h0 := hz 0 (by norm_num)
    have hW0 := hW 0 (by norm_num)
    have e : dotSum p z 1 = z 0 := accDWPlusDW_zero_left p hp1 h0
    rw [e]
    refine ⟨h0, ?_, by simp⟩
    simp only [pow_one, sum_range_one]
    nlinarith [abs_nonneg (dwVal (z 0))]
  | succ L hL ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hz j (by omega)) fun j hj => hW j (by omega)
    have hzL := hz L (by omega)
    have hWL := hW L (by omega)
    obtain ⟨d1, d2⟩ := accDWPlusDW_good p hp h1 hzL
    rw [show 3 * u p ^ 2 / (1 - 4 * u p) = eA p from rfl] at d2
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hS0 : 0 ≤ ∑ j ∈ range L, W j := sum_nonneg fun j hj => (abs_nonneg _).trans (hW j (by
      have := mem_range.mp hj
      omega))
    have hw0 : 0 ≤ W L := (abs_nonneg _).trans hWL
    have gL : 1 ≤ (1 + eA p) ^ L := one_le_pow₀ hg
    rw [sum_range_succ, sum_range_succ, pow_succ]
    push_cast
    simp only [dotSum]
    set S := ∑ j ∈ range L, W j
    set X := ∑ j ∈ range L, dwVal (z j)
    set a := dotSum p z L
    generalize (1 + eA p) ^ L = G at *
    have b1 : |dwVal a + dwVal (z L)| ≤ G * (S + W L) := by
      calc _ ≤ |dwVal a| + |dwVal (z L)| := abs_add_le _ _
        _ ≤ G * S + G * W L := by nlinarith
        _ = _ := by ring
    have b2 := d2.trans (mul_le_mul_of_nonneg_left b1 he)
    refine ⟨d1, ?_, ?_⟩
    · calc _ = |(dwVal (accDWPlusDW p a (z L)) - (dwVal a + dwVal (z L))) + (dwVal a + dwVal (z L))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ eA p * (G * (S + W L)) + G * (S + W L) := add_le_add b2 b1
        _ = _ := by ring
    · calc _ = |(dwVal (accDWPlusDW p a (z L)) - (dwVal a + dwVal (z L))) + (dwVal a - X)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ eA p * (G * (S + W L)) + eA p * G * ((L - 1) * (S + W L)) := by
            refine add_le_add b2 (h3.trans ?_)
            have : (0 : ℝ) ≤ L - 1 := by linarith
            gcongr
            linarith
        _ = eA p * G * (L * (S + W L)) := by ring
        _ ≤ eA p * (G * (1 + eA p)) * (L * (S + W L)) := by
            have : G ≤ G * (1 + eA p) := le_mul_of_one_le_right (by linarith) hg
            gcongr
        _ = _ := by ring

/-- zeros after the first `L` double words add nothing -/
theorem dotSum_zeros (z : ℕ → ℝ × ℝ) (L : ℕ) (hL : DW p (dotSum p z L)) (hz : ∀ j, L ≤ j → z j = 0) :
    ∀ i, dotSum p z (L + i) = dotSum p z L := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [← add_assoc, dotSum, ih, hz _ (by omega), accDWPlusDW_zero p hL]

end ExpansionBounds
