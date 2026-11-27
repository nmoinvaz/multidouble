import ExpansionBounds.MulOpsB

/-!
# MUL in binary64 is within `G_MUL` up to `η_M`

Lemma 11's `D_m` is linear in the `A_m`, so binary64's `A_m + κ_A` raises each level bound by `κ_A` times the `D_m`
of ones, at most `c = κ_A 2^{n+1}` where every `T_m u ≤ 1/2` (`mulXB_le`), and the levels' error by at most
`f = c + κ_Y`. Lemma 13's bounds then move by at most `2f + 4nc` on the error and `2f + 8nc` on each part
(`gErr_shift`, `gParts_shift`): MUL in binary64 is within `G_MUL` up to `η_M = 2f + 8nc` (`mulOpB_within`), for
`(n² + n)u ≤ 1/2` and `(1 + u)^n ≤ 2`.
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) (E : ℤ) (n : ℕ)

/-- `D_m` of `A_m + K` is `D_m` of `A_m` plus `K` times `D_m` of ones -/
theorem levD_add_const (A : ℕ → ℝ) (K : ℝ) (T : ℕ → ℕ) (uu : ℝ) :
    ∀ m, levD (fun k => A k + K) T uu m = levD A T uu m + K * levD (fun _ => 1) T uu m
  | 0 => by simp [levD]
  | m + 1 => by
    simp only [levD]
    rw [levD_add_const A K T uu m]
    ring

/-- `D_m` of ones lies in `[0, 2^m]` where every `T_k u ≤ 1/2` -/
theorem levD_one_le {T : ℕ → ℕ} {uu : ℝ} (hu : 0 ≤ uu) (hT : ∀ k < n, (T k : ℝ) * uu ≤ 1 / 2) :
    ∀ m ≤ n, 0 ≤ levD (fun _ => 1) T uu m ∧ levD (fun _ => 1) T uu m ≤ 2 ^ m
  | 0, _ => by simp [levD]
  | m + 1, hm => by
    obtain ⟨ih0, ih⟩ := levD_one_le hu hT m (by omega)
    have h1 := hT m (by omega)
    have h0 : 0 ≤ (T m : ℝ) * uu := mul_nonneg (Nat.cast_nonneg _) hu
    have hq : 0 ≤ (T m : ℝ) * uu * levD (fun _ => 1) T uu m / (1 - T m * uu) :=
      div_nonneg (mul_nonneg h0 ih0) (by linarith)
    have hc : (T m : ℝ) * uu * levD (fun _ => 1) T uu m / (1 - T m * uu) ≤ levD (fun _ => 1) T uu m := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    simp only [levD]
    rw [pow_succ]
    constructor <;> linarith

/-- `T_m u ≤ 1/2` for MUL's `T_m = m(m + 1)` and `Q = n² + n - 1` where `(n² + n)u ≤ 1/2` -/
theorem mulTQ_half (hA : ((n : ℝ) ^ 2 + n) * u p ≤ 1 / 2) :
    (∀ k < n, (mulT k : ℝ) * u p ≤ 1 / 2) ∧ ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p ≤ 1 / 2 := by
  have hu := u_pos p
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have : (mulT k : ℝ) ≤ (n : ℝ) ^ 2 + n := by
      simp only [mulT]
      push_cast
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith
  · have : ((n ^ 2 + n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + n := by exact_mod_cast Nat.sub_le (n ^ 2 + n) 1
    nlinarith

/-- binary64 raises MUL's level bounds by at most `c = κ_A 2^{n+1}` -/
theorem mulXB_le (hA : ((n : ℝ) ^ 2 + n) * u p ≤ 1 / 2) (α β : ℕ → ℝ) (m : ℕ) :
    mulXB p E n α β m ≤ mulX p n α β m + kapA E n * 2 ^ (n + 1) := by
  have hu := u_pos p
  obtain ⟨hT, hQ⟩ := mulTQ_half p n hA
  have hk : 0 ≤ kapA E n := by unfold kapA; positivity
  have hD := levD_one_le n hu.le hT
  simp only [mulXB, mulX, levX]
  split_ifs with hm
  · have h1 : 0 < 1 - (mulT m : ℝ) * u p := by linarith [hT m hm]
    rw [levD_add_const, add_div, mul_div_assoc]
    have h2 : levD (fun _ => (1 : ℝ)) mulT (u p) m / (1 - mulT m * u p) ≤ 2 ^ (n + 1) := by
      rw [div_le_iff₀ h1]
      have h3 := (hD m hm.le).2
      have h4 : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm.le
      have h5 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      have h6 : (2 : ℝ) ^ (n + 1) * (1 / 2) ≤ 2 ^ (n + 1) * (1 - mulT m * u p) :=
        mul_le_mul_of_nonneg_left (by linarith [hT m hm]) (by positivity)
      linarith
    nlinarith
  · have h1 : 0 < 1 - ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p := by linarith
    rw [levD_add_const, add_div, mul_div_assoc]
    have h2 : levD (fun _ => (1 : ℝ)) mulT (u p) n / (1 - ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p) ≤ 2 ^ (n + 1) := by
      rw [div_le_iff₀ h1]
      have h3 := (hD n le_rfl).2
      have h5 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      have h6 : (2 : ℝ) ^ (n + 1) * (1 / 2) ≤ 2 ^ (n + 1) * (1 - ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    nlinarith

/-- binary64 raises MUL's levels' error `R + Δ` by at most `c + κ_Y` -/
theorem mulRB_le (hA : ((n : ℝ) ^ 2 + n) * u p ≤ 1 / 2) (α β : ℕ → ℝ) :
    mulRB p E n α β + mulDelta n α β + kapY E n ≤
      mulR p n α β + mulDelta n α β + (kapA E n * 2 ^ (n + 1) + kapY E n) := by
  have hu := u_pos p
  obtain ⟨-, hQ⟩ := mulTQ_half p n hA
  have hk : 0 ≤ kapA E n * 2 ^ (n + 1) := by unfold kapA; positivity
  have hX := mulXB_le p E n hA α β n
  have hq0 : 0 ≤ ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p := mul_nonneg (Nat.cast_nonneg _) hu.le
  have : ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p * mulXB p E n α β n ≤
      ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p * mulX p n α β n + kapA E n * 2 ^ (n + 1) := by
    have := mul_le_mul_of_nonneg_left hX hq0
    nlinarith
  simp only [mulRB, mulR]
  linarith

/-- `min(a + x, b + y) ≤ min(a, b) + x + y` for `x, y ≥ 0` -/
theorem min_add_le {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min (a + x) (b + y) ≤ min a b + x + y := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)

/-- `V_j` moves by at most `2c` where every level bound does by `c`, for `(n + 1)ū(1 + u)^n ≤ 1` -/
theorem Vb_shift {X X' : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : ∀ m, X' m ≤ X m + c)
    (hs : ((n : ℝ) + 1) * us p * (1 + u p) ^ n ≤ 1) (j : ℕ) : Vb p n X' j ≤ Vb p n X j + 2 * c := by
  have hu := u_pos p
  have hk0 : 0 ≤ us p * (1 + u p) ^ (n - j) := mul_nonneg (us_nonneg p) (by positivity)
  have hσ : sigmaX n X' (j - 1) ≤ sigmaX n X (j - 1) + (n + 1) * c := by
    unfold sigmaX
    calc _ ≤ ∑ m ∈ Ico (j - 1) (n + 1), (X m + c) := sum_le_sum fun m _ => hX m
      _ = sigmaX n X (j - 1) + (Ico (j - 1) (n + 1)).card * c := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; rfl
      _ ≤ _ := by
          have : ((Ico (j - 1) (n + 1)).card : ℝ) ≤ n + 1 := by
            rw [Nat.card_Ico]; exact_mod_cast (by omega : n + 1 - (j - 1) ≤ n + 1)
          unfold sigmaX
          nlinarith
  have hk : us p * (1 + u p) ^ (n - j) * ((n + 1) * c) ≤ c := by
    have : (1 + u p) ^ (n - j) ≤ (1 + u p) ^ n := pow_le_pow_right₀ (by linarith) (Nat.sub_le n j)
    have : us p * (1 + u p) ^ (n - j) * ((n : ℝ) + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left this (us_nonneg p)
      nlinarith
    nlinarith
  unfold Vb
  calc min (X' (j - 1)) (us p * (1 + u p) ^ (n - j) * sigmaX n X' (j - 1)) ≤
        min (X (j - 1) + c) (us p * (1 + u p) ^ (n - j) * sigmaX n X (j - 1) +
          us p * (1 + u p) ^ (n - j) * ((n + 1) * c)) := by
        refine min_le_min (hX _) ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hσ hk0
    _ ≤ _ := (min_add_le hc (mul_nonneg hk0 (by positivity))).trans (by linarith)

/-- Lemma 13's error bound moves by at most `2f + 4nc` -/
theorem gErr_shift {X X' : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : ∀ m, X' m ≤ X m + c)
    (hs : ((n : ℝ) + 1) * us p * (1 + u p) ^ n ≤ 1) (hu1 : u p ≤ 1) (Zb : ℝ) {Fb Fb' f : ℝ} (hf : 0 ≤ f)
    (hF : Fb' ≤ Fb + f) : gErr p n X' Zb Fb' ≤ gErr p n X Zb Fb + (2 * f + 4 * n * c) := by
  have hu := u_pos p
  have hun : u p ^ n ≤ 1 := pow_le_one₀ hu.le hu1
  have hV := Vb_shift p n hc hX hs
  have hsum : ∑ j ∈ Ioc 0 n, (u p ^ n + u p ^ (n + 1 - j)) * Vb p n X' j ≤
      ∑ j ∈ Ioc 0 n, (u p ^ n + u p ^ (n + 1 - j)) * Vb p n X j + 4 * n * c := by
    calc _ ≤ ∑ j ∈ Ioc 0 n, ((u p ^ n + u p ^ (n + 1 - j)) * Vb p n X j + 2 * (2 * c)) := by
          refine sum_le_sum fun j _ => ?_
          have hj : u p ^ (n + 1 - j) ≤ 1 := pow_le_one₀ hu.le hu1
          have h0 : 0 ≤ u p ^ n + u p ^ (n + 1 - j) := by positivity
          have := mul_le_mul_of_nonneg_left (hV j) h0
          nlinarith
      _ = _ := by rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; ring
  simp only [gErr]
  have h1 := mul_le_mul_of_nonneg_left hF (by positivity : (0 : ℝ) ≤ 1 + u p ^ n)
  have h2 : (1 + u p ^ n) * f ≤ 2 * f := by nlinarith
  have h3 : (0 : ℝ) ≤ u p ^ n * Zb + 0 ∨ True := Or.inr trivial
  nlinarith

/-- Lemma 13's part bounds move by at most `η = 2f + 8nc` -/
theorem gParts_shift {X X' : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hX : ∀ m, X' m ≤ X m + c)
    (hs : ((n : ℝ) + 1) * us p * (1 + u p) ^ n ≤ 1) (hu4 : u p ≤ 1 / 4) (Zb : ℝ) {Fb Fb' f : ℝ} (hf : 0 ≤ f)
    (hF : Fb' ≤ Fb + f) : ∀ i, gParts p n X' Zb Fb' i ≤ gParts p n X Zb Fb i + (2 * f + 8 * n * c) := by
  have hu := u_pos p
  have hV := Vb_shift p n hc hX hs
  have hcnt : ∀ i, ∑ j ∈ Ioc i n, Vb p n X' j ≤ ∑ j ∈ Ioc i n, Vb p n X j + 2 * n * c := fun i => by
    calc _ ≤ ∑ j ∈ Ioc i n, (Vb p n X j + 2 * c) := sum_le_sum fun j _ => hV j
      _ = ∑ j ∈ Ioc i n, Vb p n X j + (n - i : ℕ) * (2 * c) := by
          rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ _ := by
          have : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n i
          nlinarith
  intro i
  induction i with
  | zero =>
    simp only [gParts]
    have h1 := hcnt 1
    have h2 : Zb + Fb' + ∑ j ∈ Ioc 1 n, Vb p n X' j ≤
        Zb + Fb + ∑ j ∈ Ioc 1 n, Vb p n X j + (f + 2 * n * c) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + u p)
    have h4 : (1 + u p) * (f + 2 * n * c) ≤ 2 * f + 8 * n * c := by
      have : (0 : ℝ) ≤ f + 2 * n * c := by positivity
      nlinarith
    linarith
  | succ i ih =>
    simp only [gParts]
    split_ifs
    · have := hcnt (i + 1)
      have h1 : (1 + u p) * (u p * gParts p n X' Zb Fb' i) ≤
          (1 + u p) * (u p * gParts p n X Zb Fb i) + (2 * f + 8 * n * c) / 2 := by
        have h2 := mul_le_mul_of_nonneg_left ih (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u p) hu.le)
        have h3 : (1 + u p) * u p ≤ 1 / 2 := by nlinarith
        have h4 : 0 ≤ 2 * f + 8 * n * c := by positivity
        nlinarith
      have h5 : u p * gParts p n X' Zb Fb' i + ∑ j ∈ Ioc (i + 1) n, Vb p n X' j ≤
          u p * gParts p n X' Zb Fb' i + (∑ j ∈ Ioc (i + 1) n, Vb p n X j + 2 * n * c) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 1 + u p)
      have h7 : (1 + u p) * (2 * n * c) ≤ (2 * f + 8 * n * c) / 2 := by
        have : (0 : ℝ) ≤ 2 * n * c := by positivity
        nlinarith
      nlinarith
    · positivity

/-- a product within `G_MUL` up to `η` is within it up to any larger `η'` -/
theorem MulWithin.mono {M : (ℕ → ℝ) → (ℕ → ℝ) → List ℝ} {η η' : ℝ} (h : MulWithin p n M η) (hle : η ≤ η') :
    MulWithin p n M η' := by
  intro a b α β Zb ha hb hα hβ hZ
  obtain ⟨r1, r2, r3, r4⟩ := h a b α β Zb ha hb hα hβ hZ
  have : (n : ℝ) * η ≤ n * η' := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
  exact ⟨r1.trans (by linarith), fun i => (r2 i).trans (by linarith), r3, r4⟩

/-- `η_M = 2(c + κ_Y) + 8nc` with `c = κ_A 2^{n+1}`: MUL in binary64 within `G_MUL` up to it -/
noncomputable def etaM : ℝ := 2 * (kapA E n * 2 ^ (n + 1) + kapY E n) + 8 * n * (kapA E n * 2 ^ (n + 1))

variable [Prec_gt_0 p]

/-- MUL in binary64 is within `G_MUL`'s bounds up to `nη_M` on the error and `η_M` per part -/
theorem mulOpB_within (hp : 1 < p) (hn : 1 ≤ n) (hA : ((n : ℝ) ^ 2 + n) * u p ≤ 1 / 2)
    (hs : ((n : ℝ) + 1) * us p * (1 + u p) ^ n ≤ 1) (hu4 : u p ≤ 1 / 4) :
    MulWithin p n (mulOpB p E n) (etaM E n) := by
  intro a b α β Zb ha hb hα hβ hZ
  have hA3 : ((n : ℝ) ^ 2 + n) * u p < 1 := by linarith
  obtain ⟨r1, r2, r3, r4⟩ := mul_GB p E n hp hn hA3 a b α β ha hb hα hβ Zb hZ
  have hc : 0 ≤ kapA E n * 2 ^ (n + 1) := by unfold kapA; positivity
  have hf : 0 ≤ kapA E n * 2 ^ (n + 1) + kapY E n := by unfold kapY; positivity
  have hX := mulXB_le p E n hA α β
  have hF := mulRB_le p E n hA α β
  have he := gErr_shift p n hc hX hs (by linarith) Zb hf hF
  have hP := gParts_shift p n hc hX hs hu4 Zb hf hF
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨r1.trans (he.trans ?_), fun i => (r2 i).trans (hP i), r3, r4⟩
  have h0 : 0 ≤ etaM E n := by unfold etaM kapA kapY; positivity
  have h1 := mul_le_mul_of_nonneg_right hn1 h0
  have h2 : 2 * (kapA E n * 2 ^ (n + 1) + kapY E n) + 4 * n * (kapA E n * 2 ^ (n + 1)) ≤ etaM E n := by
    unfold etaM; nlinarith
  simp only [GmulE]
  linarith

/-- at `n = 8` in binary64, `η_M ≤ 2^{-1050}` -/
theorem etaM_8 : etaM (-1074) 8 ≤ 1 / 2 ^ 1050 := by
  have e1 : (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1050 * (1 / 2 ^ 24) := by
    rw [show (-1074 : ℤ) = -((1050 + 24 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add]
    field_simp
  have e2 : (2 : ℝ) ^ ((-1074 : ℤ) - 1) = 1 / 2 ^ 1050 * (1 / 2 ^ 25) := by
    rw [show (-1074 : ℤ) - 1 = -((1050 + 25 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, pow_add]
    field_simp
  have hy : (0 : ℝ) < 1 / 2 ^ 1050 := by positivity
  simp only [etaM, kapA, kapY, e1, e2]
  generalize (1 : ℝ) / 2 ^ 1050 = y at hy ⊢
  norm_num
  nlinarith

end ExpansionBounds
