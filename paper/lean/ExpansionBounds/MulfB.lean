import ExpansionBounds.MulWithinB
import ExpansionBounds.ExpRed

/-!
# MULF in binary64 is within `G_MULF` up to `η_F`

MULF's program in binary64 is the pair program of ADD and MULF on `twoProdB`'s pairs. Each pair is within its model
bound for `λ_m + K`, `K = 2^{E+p}`: `|q| ≤ (1 + u)|ab| + 2^{E-1}` and `|e| ≤ ū|ab| + 2^E = u(|ab| + K)`. So Lemma 13
holds with `λ + K`, and the pairs sum to within `n 2^{E-1}` of `ab`. The level bounds of `λ + K` exceed those of `λ` by
at most `c = 2K 2^{n+1}`, so MULF in binary64 is within `G_MULF` up to `η_F = 2(c + n 2^{E-1}) + 8nc`
(`mulfB_within`), for `(n² + n)u ≤ 1/2` and `(1 + u)^n ≤ 2`.
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) (E : ℤ) (n : ℕ)

/-- MULF in binary64: the pair program on `twoProdB(a_i, b)`, then `Ren_n` -/
noncomputable def mulfOpB (a : ℕ → ℝ) (b : ℝ) : List ℝ :=
  ren p n n (runOps p n (pairOps n fun i => twoProdB p E (a i) b) LState.init).2.s

/-- `η_F = 2(c + n 2^{E-1}) + 8nc` with `c = 2 · 2^{E+p} 2^{n+1}` -/
noncomputable def etaF : ℝ :=
  2 * (2 * (2 : ℝ) ^ (E + p) * 2 ^ (n + 1) + n * (2 : ℝ) ^ (E - 1)) +
    8 * n * (2 * (2 : ℝ) ^ (E + p) * 2 ^ (n + 1))

/-- the pair program's level bounds for `λ + K` exceed those for `λ` by at most `2K 2^{n+1}` -/
theorem pairX_shift (hn : 1 ≤ n) (hA : ((n : ℝ) ^ 2 + n) * u p ≤ 1 / 2) (lam : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (m : ℕ) :
    pairX p n (fun i => lam i + K) m ≤ pairX p n lam m + 2 * K * 2 ^ (n + 1) := by
  have hu := u_pos p
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : u p ≤ 1 / 4 := by nlinarith
  have hT : ∀ k < n, ((id k : ℕ) : ℝ) * u p ≤ 1 / 2 := fun k hk => by
    have : (k : ℝ) ≤ (n : ℝ) ^ 2 + n := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      nlinarith
    simp only [id]
    nlinarith
  have hQ : ((n - 1 : ℕ) : ℝ) * u p ≤ 1 / 2 := by
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + n := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    nlinarith
  have hA' : ∀ k, pairA p n (fun i => lam i + K) k ≤ pairA p n lam k + 2 * K := fun k => by
    have hKu := mul_le_mul_of_nonneg_right hu1 hK
    simp only [pairA]
    split_ifs <;> nlinarith
  have hD1 := levD_one_le n hu.le hT
  have hDle : ∀ k ≤ n, levD (pairA p n fun i => lam i + K) id (u p) k ≤
      levD (pairA p n lam) id (u p) k + 2 * K * levD (fun _ => 1) id (u p) k := fun k hk => by
    rw [← levD_add_const]
    exact levD_mono hu.le hA' n (fun j hj => by linarith [hT j hj]) k hk
  simp only [pairX, levX]
  split_ifs with hm
  · have h1 : 0 < 1 - ((id m : ℕ) : ℝ) * u p := by linarith [hT m hm]
    have h2 : levD (fun _ => (1 : ℝ)) id (u p) m / (1 - (id m : ℕ) * u p) ≤ 2 ^ (n + 1) := by
      rw [div_le_iff₀ h1]
      have h3 := (hD1 m hm.le).2
      have h4 : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hm.le
      have h6 : (2 : ℝ) ^ (n + 1) * (1 / 2) ≤ 2 ^ (n + 1) * (1 - (id m : ℕ) * u p) :=
        mul_le_mul_of_nonneg_left (by linarith [hT m hm]) (by positivity)
      have h5 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      linarith
    calc _ ≤ (levD (pairA p n lam) id (u p) m + 2 * K * levD (fun _ => 1) id (u p) m) /
          (1 - (id m : ℕ) * u p) := div_le_div_of_nonneg_right (hDle m hm.le) h1.le
      _ = levD (pairA p n lam) id (u p) m / (1 - (id m : ℕ) * u p) +
          2 * K * (levD (fun _ => 1) id (u p) m / (1 - (id m : ℕ) * u p)) := by ring
      _ ≤ _ := by nlinarith
  · have h1 : 0 < 1 - ((n - 1 : ℕ) : ℝ) * u p := by linarith
    have h2 : levD (fun _ => (1 : ℝ)) id (u p) n / (1 - ((n - 1 : ℕ) : ℝ) * u p) ≤ 2 ^ (n + 1) := by
      rw [div_le_iff₀ h1]
      have h3 := (hD1 n le_rfl).2
      have h6 : (2 : ℝ) ^ (n + 1) * (1 / 2) ≤ 2 ^ (n + 1) * (1 - ((n - 1 : ℕ) : ℝ) * u p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      linarith
    calc _ ≤ (levD (pairA p n lam) id (u p) n + 2 * K * levD (fun _ => 1) id (u p) n) /
          (1 - ((n - 1 : ℕ) : ℝ) * u p) := div_le_div_of_nonneg_right (hDle n le_rfl) h1.le
      _ = levD (pairA p n lam) id (u p) n / (1 - ((n - 1 : ℕ) : ℝ) * u p) +
          2 * K * (levD (fun _ => 1) id (u p) n / (1 - ((n - 1 : ℕ) : ℝ) * u p)) := by ring
      _ ≤ _ := by nlinarith

variable [Prec_gt_0 p]

/-- MULF in binary64 is within `G_MULF`'s bounds up to `nη_F` on the error and `η_F` per part -/
theorem mulfB_within (hp : 1 < p) (hn : 1 ≤ n) (hA : ((n : ℝ) ^ 2 + n) * u p ≤ 1 / 2)
    (hs : ((n : ℝ) + 1) * us p * (1 + u p) ^ n ≤ 1) (hu4 : u p ≤ 1 / 4) (a : ℕ → ℝ) (b : ℝ) (α : ℕ → ℝ)
    (β0 : ℝ) (ha : ∀ i < n, F p (a i)) (hb : F p b) (hα : ∀ i < n, |a i| ≤ α i) (hβ : |b| ≤ β0) (Zb : ℝ)
    (hZ : |(∑ i ∈ range n, a i) * b| ≤ Zb) :
    |(∑ i ∈ range n, a i) * b - (mulfOpB p E n a b).sum| ≤ GmulfE p n α β0 Zb + n * etaF p E n ∧
      (∀ i, |(mulfOpB p E n a b).getD i 0| ≤ GmulfP p n α β0 Zb i + etaF p E n) ∧
      (∀ i, F p ((mulfOpB p E n a b).getD i 0)) ∧ (mulfOpB p E n a b).length ≤ n := by
  have hu := u_pos p
  have hA3 : ((n : ℝ) ^ 2 + n) * u p < 1 := by linarith
  set K : ℝ := (2 : ℝ) ^ (E + p) with hKdef
  have hK : 0 ≤ K := by positivity
  have huK : u p * K = (2 : ℝ) ^ E := by
    rw [hKdef]; unfold u; rw [← zpow_add₀ two_ne_zero]; ring_nf
  have hEK : (2 : ℝ) ^ (E - 1) ≤ K := by
    rw [hKdef]
    exact zpow_le_zpow_right₀ (by norm_num) (by linarith [(Prec_gt_0.pos : 0 < p)])
  set lam : ℕ → ℝ := fun m => α m * β0 with hlam
  set g : ℕ → ℝ × ℝ := fun i => twoProdB p E (a i) b with hg
  have hab : ∀ i < n, |a i * b| ≤ α i * β0 := fun i hi => by
    rw [abs_mul]
    exact mul_le_mul (hα i hi) hβ (abs_nonneg _) ((abs_nonneg _).trans (hα i hi))
  have hF : ∀ i < n, F p (g i).1 ∧ F p (g i).2 := fun i _ => ⟨F_RNb p E _, F_RNb p E _⟩
  have hs1 : ∀ i < n, |(g i).1| ≤ (1 + u p) * (lam i + K) := fun i hi => by
    have h1 := (twoProdB_spec p E (ha i hi) hb).2.1
    have h2 := mul_le_mul_of_nonneg_left (hab i hi) (by linarith : (0 : ℝ) ≤ 1 + u p)
    simp only [hg, hlam]
    nlinarith
  have ht1 : ∀ i < n, |(g i).2| ≤ u p * (lam i + K) := fun i hi => by
    have h1 := (twoProdB_spec p E (ha i hi) hb).2.2
    have h2 : us p * |a i * b| ≤ u p * (α i * β0) :=
      (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (hab i hi) hu.le)
    simp only [hg, hlam]
    nlinarith
  obtain ⟨c1, c2, -, -, c5⟩ := pairOps_levels p n hp hn g (fun i => lam i + K) hF hs1 ht1 hA3
  -- the pairs sum to within `n 2^{E-1}` of `ab`
  have hpairs : |(∑ i ∈ range n, a i * b) - ∑ i ∈ range n, ((g i).1 + (g i).2)| ≤ n * (2 : ℝ) ^ (E - 1) := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ i ∈ range n, |a i * b - ((g i).1 + (g i).2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, (2 : ℝ) ^ (E - 1) := sum_le_sum fun i hi => by
          rw [abs_sub_comm]; exact (twoProdB_spec p E (ha i (mem_range.mp hi)) hb).1
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hlev : |(∑ i ∈ range n, a i * b) -
      ∑ m ∈ range (n + 1), (runOps p n (pairOps n g) LState.init).2.s m| ≤
      pairR p n (fun i => lam i + K) + n * (2 : ℝ) ^ (E - 1) := by
    calc _ ≤ |(∑ i ∈ range n, a i * b) - ∑ i ∈ range n, ((g i).1 + (g i).2)| +
          |∑ i ∈ range n, ((g i).1 + (g i).2) - ∑ m ∈ range (n + 1), (runOps p n (pairOps n g) LState.init).2.s m| :=
          abs_sub_le _ _ _
      _ ≤ _ := by linarith
  rw [sum_mul] at hZ ⊢
  have hne : pairOps n g ≠ [] := by simp [pairOps]
  have hlast := runOps_last_mem p n _ hne LState.init
  obtain ⟨r1, r2, r3⟩ := ren_of_levels p hp n hn _ (fun i _ => c5 i) (pairX p n fun i => lam i + K)
    (c1 _ (List.mem_cons_of_mem _ hlast)) _ Zb _ hZ hlev
  obtain ⟨l1, l2, -⟩ := ren_spec p n hn _ (fun i _ => c5 i)
  have r2' := gParts_le p n _ _ _ _ l1 r2 r3
  -- the shift from `λ` to `λ + K`
  have hc : 0 ≤ 2 * K * 2 ^ (n + 1) := by positivity
  have hX := pairX_shift p n hn hA lam hK
  have hQ0 : 0 ≤ ((n - 1 : ℕ) : ℝ) * u p := mul_nonneg (Nat.cast_nonneg _) hu.le
  have hQ1 : ((n - 1 : ℕ) : ℝ) * u p ≤ 1 := by
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + n := by
      have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    nlinarith
  have hR : pairR p n (fun i => lam i + K) + n * (2 : ℝ) ^ (E - 1) ≤
      pairR p n lam + (2 * K * 2 ^ (n + 1) + n * (2 : ℝ) ^ (E - 1)) := by
    simp only [pairR]
    have := mul_le_mul_of_nonneg_left (hX n) hQ0
    nlinarith
  have hf : 0 ≤ 2 * K * 2 ^ (n + 1) + n * (2 : ℝ) ^ (E - 1) := by positivity
  have he := gErr_shift p n hc hX hs (by linarith) Zb hf hR
  have hP := gParts_shift p n hc hX hs hu4 Zb hf hR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have heta : 0 ≤ etaF p E n := by unfold etaF; positivity
  refine ⟨r1.trans (he.trans ?_), fun i => (r2' i).trans ((hP i).trans (le_of_eq ?_)), l2, l1⟩
  · have h1 := mul_le_mul_of_nonneg_right hn1 heta
    have h2 : 2 * (2 * K * 2 ^ (n + 1) + n * (2 : ℝ) ^ (E - 1)) + 4 * n * (2 * K * 2 ^ (n + 1)) ≤ etaF p E n := by
      unfold etaF; rw [← hKdef]; nlinarith
    simp only [GmulfE, hlam]
    linarith
  · simp only [GmulfP, etaF, hlam, hKdef]

end ExpansionBounds
