import ExpansionBounds.Underflow
import ExpansionBounds.Horner

/-!
# Lemma 13 for MUL in binary64 with subnormals

MUL's program in binary64 (`RNb E`) is a run of Lemma 11 in the model. Its sums are the model's (`RNb_add`); its
TwoProds are `twoProdB`; and each rounding of step (2), `s_n ← RNb(s_n + y)`, is the model's `s_n ← RN(s_n + y + d)`
with `d = dB(s_n + y)`, zero above the subnormals and at most `2^{E-1}` below (`RN_add_dB`). So Lemma 11 applies with
at most `2n²` inputs each at most `2^E` larger: every level's `A_m` grows by at most `κ_A = 2n² 2^E` (`mulOpsB_A`),
and the inputs sum to within `κ_Y = (n² + 2n) 2^{E-1}` of `∑_{i+j ≤ n} a_i b_j`.
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ) (E : ℤ) (n : ℕ)

/-- the move that makes the model's rounding binary64's: `RN(z + dB(z)) = RNb(z)`, zero above the subnormals -/
noncomputable def dB (z : ℝ) : ℝ := if (2 : ℝ) ^ (E + p - 1) ≤ |z| then 0 else RNb p E z - z

/-- level `n` during step (2) in binary64: `c_0 = 0` and `c_{i+1} = RNb(a_{i+1} b_{n-i-1} + c_i)` -/
noncomputable def chainB (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => RNb p E (a (i + 1) * b (n - (i + 1)) + chainB a b i)

/-- step (4) of MUL in binary64, indexed by `i - 1` -/
noncomputable def mulStep4B (a b : ℕ → ℝ) : List LOp :=
  (List.range (n - 1)).flatMap fun i => (List.range (n - 1 - i)).flatMap fun j =>
    [LOp.dep (i + 1 + j) (twoProdB p E (a (i + 1)) (b j)).1,
      LOp.dep (i + 1 + j + 1) (twoProdB p E (a (i + 1)) (b j)).2]

/-- MUL's program in binary64, as a run of Lemma 11 -/
noncomputable def mulOpsB (a b : ℕ → ℝ) : List LOp :=
  ((List.range n).map fun j => LOp.assign j (twoProdB p E (a 0) (b j)).1) ++
    ((List.range (n - 1)).map fun i => LOp.round (a (i + 1) * b (n - (i + 1)) +
      dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i))) ++
    ((List.range n).map fun l => LOp.dep (l + 1) (twoProdB p E (a 0) (b l)).2) ++
    mulStep4B p E n a b

/-- MUL in binary64: `Ren_n` of its levels -/
noncomputable def mulOpB (a b : ℕ → ℝ) : List ℝ := ren p n n (runOps p n (mulOpsB p E n a b) LState.init).2.s

/-- `κ_A = 2n² 2^E`, what binary64 adds to each `A_m` -/
noncomputable def kapA : ℝ := 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ E

/-- `κ_Y = (n² + 2n) 2^{E-1}`, what binary64 adds to the inputs' sum -/
noncomputable def kapY : ℝ := ((n : ℝ) ^ 2 + 2 * n) * (2 : ℝ) ^ (E - 1)

/-- MUL's level bounds in binary64: Lemma 11's `X_m` with `A_m + κ_A` -/
noncomputable def mulXB (α β : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m < n then levX (fun k => mulA p n α β k + kapA E n) mulT (u p) m
  else levD (fun k => mulA p n α β k + kapA E n) mulT (u p) n / (1 - ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p)

/-- `R = Q u X_n` for MUL in binary64 -/
noncomputable def mulRB (α β : ℕ → ℝ) : ℝ := ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p * mulXB p E n α β n

variable [Prec_gt_0 p]

theorem RN_add_dB (z : ℝ) : RN p (z + dB p E z) = RNb p E z := by
  unfold dB
  split_ifs with h
  · rw [add_zero, RNb_eq_RN p E h]
  · rw [add_sub_cancel, RN_of_F p (F_RNb p E z)]

theorem abs_dB_le (z : ℝ) : |dB p E z| ≤ (2 : ℝ) ^ (E - 1) := by
  unfold dB
  split_ifs with h
  · rw [abs_zero]; positivity
  · exact RNb_err_small p E (not_le.mp h)

omit [Prec_gt_0 p] in
/-- MUL's counts in binary64 are the model's: the programs differ only in their values -/
theorem mulOpsB_counts (hn : 1 ≤ n) (a b : ℕ → ℝ) :
    (∀ m < n, opsT (mulOpsB p E n a b) m = m * (m + 1)) ∧ opsQ (mulOpsB p E n a b) = n ^ 2 + n - 1 := by
  obtain ⟨cT, cQ⟩ := mulOps_counts p n hn a b
  have hT : ∀ m, opsT (mulOpsB p E n a b) m = opsT (mulOps p n a b) m := fun m => by
    simp only [opsT, mulOpsB, mulOps, mulStep4B, mulStep4, List.map_append, List.map_map, Function.comp_def,
      List.map_flatMap, List.map_cons, List.map_nil, opT]
  have hQ : opsQ (mulOpsB p E n a b) = opsQ (mulOps p n a b) := by
    simp only [opsQ, mulOpsB, mulOps, mulStep4B, mulStep4, List.map_append, List.map_map, Function.comp_def,
      List.map_flatMap, List.map_cons, List.map_nil, opQ]
  exact ⟨fun m hm => (hT m).trans (cT m hm), hQ.trans cQ⟩

/-- MUL's levels in binary64 receive at most `A_m + κ_A` -/
theorem mulOpsB_A (hn : 1 ≤ n) (a b α β : ℕ → ℝ) (ha : ∀ i < n, F p (a i)) (hb : ∀ j < n, F p (b j))
    (hα : ∀ i < n, |a i| ≤ α i) (hβ : ∀ j < n, |b j| ≤ β j) (m : ℕ) :
    opsA n (mulOpsB p E n a b) m ≤ mulA p n α β m + kapA E n := by
  have hu := u_pos p
  have hη : (0 : ℝ) < (2 : ℝ) ^ E := zpow_pos two_pos _
  have hE : (2 : ℝ) ^ (E - 1) ≤ (2 : ℝ) ^ E := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hab : ∀ i < n, ∀ j < n, |a i * b j| ≤ α i * β j := fun i hi j hj => by
    rw [abs_mul]
    exact mul_le_mul (hα i hi) (hβ j hj) (abs_nonneg _) ((abs_nonneg _).trans (hα i hi))
  have hq : ∀ i < n, ∀ j < n, |(twoProdB p E (a i) (b j)).1| ≤ (1 + u p) * (α i * β j) + (2 : ℝ) ^ E :=
    fun i hi j hj => by
      have := (twoProdB_spec p E (ha i hi) (hb j hj)).2.1
      nlinarith [mul_le_mul_of_nonneg_left (hab i hi j hj) (by linarith : (0 : ℝ) ≤ 1 + u p)]
  have he : ∀ i < n, ∀ j < n, |(twoProdB p E (a i) (b j)).2| ≤ u p * (α i * β j) + (2 : ℝ) ^ E :=
    fun i hi j hj => by
      have := (twoProdB_spec p E (ha i hi) (hb j hj)).2.2
      have h1 : us p * |a i * b j| ≤ u p * (α i * β j) :=
        (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (hab i hi j hj) hu.le)
      linarith
  have hy : ∀ i < n - 1, |a (i + 1) * b (n - (i + 1)) + dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i)| ≤
      α (i + 1) * β (n - (i + 1)) + (2 : ℝ) ^ E := fun i hi => by
    have h1 := hab (i + 1) (by omega) (n - (i + 1)) (by omega)
    have h2 := abs_dB_le p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i)
    linarith [abs_add_le (a (i + 1) * b (n - (i + 1)))
      (dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i))]
  have hexp : opsA n (mulOpsB p E n a b) m =
      (∑ j ∈ range n, if j = m then |(twoProdB p E (a 0) (b j)).1| else 0) +
        (∑ i ∈ range (n - 1), if m = n then
          |a (i + 1) * b (n - (i + 1)) + dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i)| else 0) +
        (∑ l ∈ range n, if l + 1 = m then |(twoProdB p E (a 0) (b l)).2| else 0) +
        ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i),
          ((if i + 1 + j = m then |(twoProdB p E (a (i + 1)) (b j)).1| else 0) +
            (if i + 1 + j + 1 = m then |(twoProdB p E (a (i + 1)) (b j)).2| else 0)) := by
    simp only [opsA, mulOpsB, mulStep4B, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      list_sum_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, opA,
      list_sum_map_range_gen]
  -- each input is its model bound plus at most `2^E`, and there are at most `2n²` of them
  have b1 : (∑ j ∈ range n, if j = m then |(twoProdB p E (a 0) (b j)).1| else 0) ≤
      (1 + u p) * mulP0 n α β m + n * (2 : ℝ) ^ E := by
    calc _ ≤ ∑ j ∈ range n, ((1 + u p) * (if j = m then α 0 * β j else 0) + (2 : ℝ) ^ E) := by
          refine sum_le_sum fun j hj => ?_
          split_ifs
          · exact hq 0 (by omega) j (mem_range.mp hj)
          · simp only [mul_zero, zero_add]; exact hη.le
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp [mulP0]
  have b2 : (∑ i ∈ range (n - 1), if m = n then
        |a (i + 1) * b (n - (i + 1)) + dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i)| else 0) ≤
      (if m = n then ∑ i ∈ range (n - 1), α (i + 1) * β (n - (i + 1)) else 0) + (n - 1 : ℕ) * (2 : ℝ) ^ E := by
    split_ifs
    · calc _ ≤ ∑ i ∈ range (n - 1), (α (i + 1) * β (n - (i + 1)) + (2 : ℝ) ^ E) :=
            sum_le_sum fun i hi => hy i (mem_range.mp hi)
        _ = _ := by rw [sum_add_distrib]; simp
    · simp only [sum_const_zero, zero_add]; positivity
  have b3 : (∑ l ∈ range n, if l + 1 = m then |(twoProdB p E (a 0) (b l)).2| else 0) ≤
      u p * (∑ l ∈ range n, if l + 1 = m then α 0 * β l else 0) + n * (2 : ℝ) ^ E := by
    calc _ ≤ ∑ l ∈ range n, (u p * (if l + 1 = m then α 0 * β l else 0) + (2 : ℝ) ^ E) := by
          refine sum_le_sum fun l hl => ?_
          split_ifs
          · exact he 0 (by omega) l (mem_range.mp hl)
          · simp only [mul_zero, zero_add]; exact hη.le
      _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
  have b4 : ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i),
      ((if i + 1 + j = m then |(twoProdB p E (a (i + 1)) (b j)).1| else 0) +
        (if i + 1 + j + 1 = m then |(twoProdB p E (a (i + 1)) (b j)).2| else 0)) ≤
      (1 + u p) * mulP4 n α β m + u p *
        (∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), if i + 1 + j + 1 = m then α (i + 1) * β j else 0) +
        ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) * (2 * (2 : ℝ) ^ E)) := by
    have hrow : ∀ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i),
        ((if i + 1 + j = m then |(twoProdB p E (a (i + 1)) (b j)).1| else 0) +
          (if i + 1 + j + 1 = m then |(twoProdB p E (a (i + 1)) (b j)).2| else 0)) ≤
        (1 + u p) * (∑ j ∈ range (n - 1 - i), if i + 1 + j = m then α (i + 1) * β j else 0) +
          u p * (∑ j ∈ range (n - 1 - i), if i + 1 + j + 1 = m then α (i + 1) * β j else 0) +
          (n - 1 : ℕ) * (2 * (2 : ℝ) ^ E) := by
      intro i hi
      simp only [mem_range] at hi
      calc _ ≤ ∑ j ∈ range (n - 1 - i), ((1 + u p) * (if i + 1 + j = m then α (i + 1) * β j else 0) +
            u p * (if i + 1 + j + 1 = m then α (i + 1) * β j else 0) + 2 * (2 : ℝ) ^ E) := by
            refine sum_le_sum fun j hj => ?_
            simp only [mem_range] at hj
            have hi' : i + 1 < n := by omega
            have hj' : j < n := by omega
            split_ifs
            · linarith [hq _ hi' _ hj', he _ hi' _ hj']
            · linarith [hq _ hi' _ hj']
            · linarith [he _ hi' _ hj']
            · simp only [mul_zero, add_zero]; linarith
        _ ≤ _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
            have : ((n - 1 - i : ℕ) : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast Nat.sub_le _ _
            nlinarith
    calc _ ≤ ∑ i ∈ range (n - 1), ((1 + u p) *
            (∑ j ∈ range (n - 1 - i), if i + 1 + j = m then α (i + 1) * β j else 0) +
          u p * (∑ j ∈ range (n - 1 - i), if i + 1 + j + 1 = m then α (i + 1) * β j else 0) +
          (n - 1 : ℕ) * (2 * (2 : ℝ) ^ E)) := sum_le_sum hrow
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
          rfl
  have hcount : (n : ℝ) * (2 : ℝ) ^ E + (n - 1 : ℕ) * (2 : ℝ) ^ E + n * (2 : ℝ) ^ E +
      ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) * (2 * (2 : ℝ) ^ E)) ≤ kapA E n := by
    unfold kapA
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    nlinarith [(Nat.cast_nonneg n' : (0 : ℝ) ≤ n')]
  have hflx : (1 + u p) * (mulP0 n α β m + mulP4 n α β m) +
      (if m = n then ∑ i ∈ range (n - 1), α (i + 1) * β (n - (i + 1)) else 0) +
      u p * ((∑ l ∈ range n, if l + 1 = m then α 0 * β l else 0) +
        ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), if i + 1 + j + 1 = m then α (i + 1) * β j else 0) =
      mulA p n α β m := by
    -- the error terms are the slices of `P_{m-1}`
    have hE : ∀ K, (∑ l ∈ range n, if l + 1 = K + 1 then α 0 * β l else 0) +
        (∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), if i + 1 + j + 1 = K + 1 then α (i + 1) * β j else 0) =
        mulP0 n α β K + mulP4 n α β K := fun K => by simp only [mulP0, mulP4, Nat.add_right_cancel_iff]
    have hz4 : ∀ K, n - 1 < K → mulP4 n α β K = 0 := fun K hK => sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
      simp only [mem_range] at hi hj
      simp only [show i + 1 + j ≠ K by omega, ite_false]
    have hz0 : ∀ K, n ≤ K → mulP0 n α β K = 0 := fun K hK => sum_eq_zero fun j hj => by
      simp only [mem_range] at hj
      simp only [show j ≠ K by omega, ite_false]
    have hzE : ∀ K, (K = 0 ∨ n < K) → (∑ l ∈ range n, if l + 1 = K then α 0 * β l else 0) +
        (∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), if i + 1 + j + 1 = K then α (i + 1) * β j else 0) = 0 := by
      intro K hK
      rw [sum_eq_zero fun l hl => by simp only [mem_range] at hl; simp only [show l + 1 ≠ K by omega, ite_false],
        sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
          simp only [mem_range] at hi hj
          simp only [show i + 1 + j + 1 ≠ K by omega, ite_false]]
      simp
    unfold mulA
    rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
    · simp only [hlt, ite_true, show m ≠ n by omega, ite_false, add_zero]
      rw [mulP_split n hn α β m hlt]
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [hzE 0 (Or.inl rfl)]
        simp
      · obtain ⟨K, rfl⟩ : ∃ K, m = K + 1 := ⟨m - 1, by omega⟩
        rw [hE K, Nat.add_sub_cancel, mulP_split n hn α β K (by omega)]
        simp
    · simp only [lt_irrefl, ite_false, ite_true]
      rw [hz0 m le_rfl, hz4 m (by omega), mulP_top m hn]
      obtain ⟨K, hK⟩ : ∃ K, m = K + 1 := ⟨m - 1, by omega⟩
      have h := hE K
      rw [← hK] at h
      rw [h, show m - 1 = K by omega, mulP_split m hn α β K (by omega)]
      ring
    · simp only [show ¬m < n by omega, show m ≠ n by omega, ite_false]
      rw [hz0 m (by omega), hz4 m (by omega), hzE m (Or.inr hgt)]
      ring
  rw [hexp, ← hflx]
  nlinarith [b1, b2, b3, b4, hcount]

/-- MUL's program in binary64 puts in `∑_{i+j ≤ n} a_i b_j` to within `κ_Y`: each TwoProd and each `d` of step (2)
moves it by at most `2^{E-1}`, and there are at most `n²` of them -/
theorem mulOpsB_Y (hn : 1 ≤ n) (a b : ℕ → ℝ) (ha : ∀ i < n, F p (a i)) (hb : ∀ j < n, F p (b j)) :
    |opsY (mulOpsB p E n a b) - ∑ i ∈ range n, ∑ j ∈ range n, if i + j ≤ n then a i * b j else 0| ≤ kapY E n := by
  have hη : (0 : ℝ) < (2 : ℝ) ^ (E - 1) := zpow_pos two_pos _
  rw [sum_le_n_split n hn (fun i j => a i * b j)]
  simp only [opsY, mulOpsB, mulStep4B, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    list_sum_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, opY,
    list_sum_map_range_gen]
  set δ0 : ℕ → ℝ := fun j => (twoProdB p E (a 0) (b j)).1 + (twoProdB p E (a 0) (b j)).2 - a 0 * b j with hδ0
  set δ4 : ℕ → ℕ → ℝ := fun i j =>
    (twoProdB p E (a (i + 1)) (b j)).1 + (twoProdB p E (a (i + 1)) (b j)).2 - a (i + 1) * b j with hδ4
  set d2 : ℕ → ℝ := fun i => dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i) with hd2
  have hsplit : (∑ j ∈ range n, (twoProdB p E (a 0) (b j)).1) +
      (∑ i ∈ range (n - 1), (a (i + 1) * b (n - (i + 1)) + d2 i)) +
      (∑ l ∈ range n, (twoProdB p E (a 0) (b l)).2) +
      (∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i),
        ((twoProdB p E (a (i + 1)) (b j)).1 + (twoProdB p E (a (i + 1)) (b j)).2)) -
      ((∑ j ∈ range n, a 0 * b j) + (∑ i ∈ range (n - 1), a (i + 1) * b (n - (i + 1))) +
        ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), a (i + 1) * b j) =
      (∑ j ∈ range n, δ0 j) + (∑ i ∈ range (n - 1), d2 i) + ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), δ4 i j := by
    simp only [hδ0, hδ4, sum_sub_distrib, sum_add_distrib]
    ring
  rw [hsplit]
  have e0 : |∑ j ∈ range n, δ0 j| ≤ n * (2 : ℝ) ^ (E - 1) := by
    calc _ ≤ ∑ j ∈ range n, |δ0 j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range n, (2 : ℝ) ^ (E - 1) :=
          sum_le_sum fun j hj => (twoProdB_spec p E (ha 0 (by omega)) (hb j (mem_range.mp hj))).1
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have e2 : |∑ i ∈ range (n - 1), d2 i| ≤ (n - 1 : ℕ) * (2 : ℝ) ^ (E - 1) := by
    calc _ ≤ ∑ i ∈ range (n - 1), |d2 i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range (n - 1), (2 : ℝ) ^ (E - 1) := sum_le_sum fun i _ => abs_dB_le p E _
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have e4 : |∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), δ4 i j| ≤
      ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) * (2 : ℝ) ^ (E - 1)) := by
    have hrow : ∀ i ∈ range (n - 1), |∑ j ∈ range (n - 1 - i), δ4 i j| ≤ (n - 1 : ℕ) * (2 : ℝ) ^ (E - 1) := by
      intro i hi
      simp only [mem_range] at hi
      calc _ ≤ ∑ j ∈ range (n - 1 - i), |δ4 i j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range (n - 1 - i), (2 : ℝ) ^ (E - 1) :=
            sum_le_sum fun j hj => (twoProdB_spec p E (ha (i + 1) (by omega)) (hb j (by simp at hj; omega))).1
        _ ≤ _ := by
            rw [sum_const, card_range, nsmul_eq_mul]
            have : ((n - 1 - i : ℕ) : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast Nat.sub_le _ _
            nlinarith [zpow_pos (two_pos : (0 : ℝ) < 2) (E - 1)]
    calc _ ≤ ∑ i ∈ range (n - 1), |∑ j ∈ range (n - 1 - i), δ4 i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range (n - 1), ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (E - 1) := sum_le_sum hrow
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hcount : (n : ℝ) * (2 : ℝ) ^ (E - 1) + (n - 1 : ℕ) * (2 : ℝ) ^ (E - 1) +
      ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) * (2 : ℝ) ^ (E - 1)) ≤ kapY E n := by
    unfold kapY
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast
    nlinarith [(Nat.cast_nonneg n' : (0 : ℝ) ≤ n')]
  calc _ ≤ |∑ j ∈ range n, δ0 j| + |∑ i ∈ range (n - 1), d2 i| +
        |∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1 - i), δ4 i j| := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

/-- Lemma 13 (c) for MUL in binary64: the levels stay within `X_m` of `A_m + κ_A` at every moment, and the final
ones sum to within `R + Δ + κ_Y` of `ab` -/
theorem mulOpsB_levels (hp : 1 < p) (hn : 1 ≤ n) (a b α β : ℕ → ℝ) (ha : ∀ i < n, F p (a i))
    (hb : ∀ j < n, F p (b j)) (hα : ∀ i < n, |a i| ≤ α i) (hβ : ∀ j < n, |b j| ≤ β j)
    (hA3 : ((n : ℝ) ^ 2 + n) * u p < 1) :
    (∀ x ∈ LState.init :: (runOps p n (mulOpsB p E n a b) LState.init).1, ∀ m ≤ n, |x.s m| ≤ mulXB p E n α β m) ∧
      |(∑ i ∈ range n, ∑ j ∈ range n, a i * b j) -
          ∑ m ∈ range (n + 1), (runOps p n (mulOpsB p E n a b) LState.init).2.s m| ≤
        mulRB p E n α β + mulDelta n α β + kapY E n ∧
      ∀ m, F p ((runOps p n (mulOpsB p E n a b) LState.init).2.s m) := by
  have hu := u_pos p
  obtain ⟨cT, cQ⟩ := mulOpsB_counts p E n hn a b
  set ops := mulOpsB p E n a b with hops
  have hwf : ∀ o ∈ ops, o.wf p n := by
    intro o ho
    simp only [hops, mulOpsB, mulStep4B, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with (((⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨l, hl, rfl⟩) | ⟨i, hi, j, hj, rfl | rfl⟩)
    · exact ⟨by omega, F_RNb p E _⟩
    · trivial
    · exact ⟨by omega, F_RNb p E _⟩
    · exact ⟨by omega, F_RNb p E _⟩
    · exact ⟨by omega, F_RNb p E _⟩
  have hok : (runOps p n ops LState.init).2.ok := by
    have hsplit : ops = ((List.range n).map fun j => LOp.assign j (twoProdB p E (a 0) (b j)).1) ++
        (((List.range (n - 1)).map fun i => LOp.round (a (i + 1) * b (n - (i + 1)) +
          dB p E (a (i + 1) * b (n - (i + 1)) + chainB p E n a b i))) ++
          ((List.range n).map fun l => LOp.dep (l + 1) (twoProdB p E (a 0) (b l)).2) ++ mulStep4B p E n a b) := by
      simp only [hops, mulOpsB, List.append_assoc]
    rw [hsplit, (runOps_append p n _ _ _).2, runOps_ok_noassign]
    · exact ((runOps_assigns p n _ n LState.init fun _ _ => rfl).1).mpr trivial
    · intro o ho m y
      simp only [mulStep4B, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_cons,
        List.mem_nil_iff, or_false] at ho
      rcases ho with ((⟨i, -, rfl⟩ | ⟨l, -, rfl⟩) | ⟨i, -, j, -, rfl | rfl⟩) <;> simp
  have hTu : ∀ m < n, (opsT ops m : ℝ) * u p < 1 := by
    intro m hm
    rw [cT m hm]
    push_cast
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    have : (m : ℝ) * (m + 1) ≤ (n : ℝ) ^ 2 + n := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith
  have hQu : (opsQ ops : ℝ) * u p < 1 := by
    rw [cQ]
    have : ((n ^ 2 + n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + n := by
      have := Nat.sub_le (n ^ 2 + n) 1
      exact_mod_cast this
    nlinarith
  obtain ⟨la, lb, lc, ld⟩ := levels p n hp ops hwf hTu hQu hok
  have hA := mulOpsB_A p E n hn a b α β ha hb hα hβ
  have hT' : ∀ k < n, opsT ops k = mulT k := fun k hk => cT k hk
  have hD : ∀ m ≤ n, levD (opsA n ops) (opsT ops) (u p) m ≤
      levD (fun k => mulA p n α β k + kapA E n) mulT (u p) m := by
    intro m hm
    rw [levD_congr n hT' m hm]
    exact levD_mono hu.le hA n (fun k hk => by have := hTu k hk; rwa [hT' k hk] at this) m hm
  have h1Q : 0 < 1 - ((n ^ 2 + n - 1 : ℕ) : ℝ) * u p := by rw [← cQ]; linarith
  have hX : ∀ m < n, levX (opsA n ops) (opsT ops) (u p) m ≤ mulXB p E n α β m := by
    intro m hm
    have h1 : 0 < 1 - (mulT m : ℝ) * u p := by have := hTu m hm; rw [hT' m hm] at this; linarith
    simp only [mulXB, hm, ite_true, levX, hT' m hm]
    exact div_le_div_of_nonneg_right (hD m hm.le) h1.le
  have hXn : levD (opsA n ops) (opsT ops) (u p) n / (1 - (opsQ ops : ℝ) * u p) ≤ mulXB p E n α β n := by
    simp only [mulXB, lt_irrefl, ite_false, cQ]
    exact div_le_div_of_nonneg_right (hD n le_rfl) h1Q.le
  refine ⟨fun x hx m hm => ?_, ?_, fun m => ?_⟩
  · rcases Nat.lt_or_ge m n with hlt | hge
    · exact ((la x hx).1 m hlt).trans (hX m hlt)
    · obtain rfl : m = n := by omega
      exact (la x hx).2.trans hXn
  · rw [lc]
    have hY := mulOpsB_Y p E n hn a b ha hb
    have hdrop : (∑ i ∈ range n, ∑ j ∈ range n, a i * b j) -
        ∑ i ∈ range n, ∑ j ∈ range n, (if i + j ≤ n then a i * b j else 0) =
        ∑ i ∈ range n, ∑ j ∈ range n, if n < i + j then a i * b j else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : n < i + j
      · simp [h, show ¬(i + j ≤ n) by omega]
      · simp [h, show i + j ≤ n by omega]
    have hΔ : |∑ i ∈ range n, ∑ j ∈ range n, (if n < i + j then a i * b j else 0)| ≤ mulDelta n α β := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
      simp only [mem_range] at hi hj
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (hα i hi) (hβ j hj) (abs_nonneg _) ((abs_nonneg _).trans (hα i hi))
      · simp
    have hr := runOps_rS p n ops LState.init (by simp [LState.init])
    have hR : (opsQ ops : ℝ) * u p * (levD (opsA n ops) (opsT ops) (u p) n / (1 - (opsQ ops : ℝ) * u p)) ≤
        mulRB p E n α β := by
      unfold mulRB
      rw [cQ] at hXn ⊢
      exact mul_le_mul_of_nonneg_left hXn (mul_nonneg (Nat.cast_nonneg _) hu.le)
    have hsplit : (∑ i ∈ range n, ∑ j ∈ range n, a i * b j) - (opsY ops - (runOps p n ops LState.init).2.rS) =
        (∑ i ∈ range n, ∑ j ∈ range n, if n < i + j then a i * b j else 0) -
          (opsY ops - ∑ i ∈ range n, ∑ j ∈ range n, if i + j ≤ n then a i * b j else 0) +
          (runOps p n ops LState.init).2.rS := by
      rw [← hdrop]
      ring
    rw [hsplit]
    calc _ ≤ |∑ i ∈ range n, ∑ j ∈ range n, (if n < i + j then a i * b j else 0)| +
          |opsY ops - ∑ i ∈ range n, ∑ j ∈ range n, if i + j ≤ n then a i * b j else 0| +
          |(runOps p n ops LState.init).2.rS| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub_le_add _ _) le_rfl)
      _ ≤ _ := by linarith [ld, hr]
  · obtain ⟨-, -, -, h⟩ := runOps_spec p n hp ops LState.init hwf (init_inv p n)
    exact (h hok).2.1 m

/-- Lemma 13 for MUL in binary64: `G_MUL`'s bounds with `A_m + κ_A` and `R + Δ + κ_Y` -/
theorem mul_GB (hp : 1 < p) (hn : 1 ≤ n) (hA3 : ((n : ℝ) ^ 2 + n) * u p < 1) (a b α β : ℕ → ℝ)
    (ha : ∀ i < n, F p (a i)) (hb : ∀ j < n, F p (b j)) (hα : ∀ i < n, |a i| ≤ α i) (hβ : ∀ j < n, |b j| ≤ β j)
    (Zb : ℝ) (hZ : |(∑ i ∈ range n, a i) * ∑ j ∈ range n, b j| ≤ Zb) :
    |(∑ i ∈ range n, a i) * (∑ j ∈ range n, b j) - (mulOpB p E n a b).sum| ≤
        gErr p n (mulXB p E n α β) Zb (mulRB p E n α β + mulDelta n α β + kapY E n) ∧
      (∀ i, |(mulOpB p E n a b).getD i 0| ≤
        gParts p n (mulXB p E n α β) Zb (mulRB p E n α β + mulDelta n α β + kapY E n) i) ∧
      (∀ i, F p ((mulOpB p E n a b).getD i 0)) ∧ (mulOpB p E n a b).length ≤ n := by
  rw [sum_mul_sum] at hZ ⊢
  obtain ⟨c1, c2, c5⟩ := mulOpsB_levels p E n hp hn a b α β ha hb hα hβ hA3
  have hne : mulOpsB p E n a b ≠ [] := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [mulOpsB, List.range_succ]
  have hlast := runOps_last_mem p n _ hne LState.init
  obtain ⟨r1, r2, r3⟩ := ren_of_levels p hp n hn _ (fun i _ => c5 i) (mulXB p E n α β)
    (c1 _ (List.mem_cons_of_mem _ hlast)) _ Zb _ hZ c2
  obtain ⟨l1, l2, -⟩ := ren_spec p n hn _ (fun i _ => c5 i)
  exact ⟨r1, gParts_le p n _ _ _ _ l1 r2 r3, l2, l1⟩

end ExpansionBounds
