import ExpansionBounds.NearestDD

/-!
# `nearest_dd` returns nearest floats

`Expansion::nearest` starts within one float of the sum (`expStart_near`), and its loop then ends at a nearest float
in two rounds (`expLoop_nearest`). With the quick split's test (`quick_nearest`), both floats of `nearest_dd` are
nearest (`nearestDD_spec`), and its error is at most `u²` of the sum (`nearestDD_err`).
-/

namespace ExpansionBounds

variable (p : ℤ) [Prec_gt_0 p]

/-! ### The loop -/

theorem nextUp_ne_zero {c : ℝ} (hc : F p c) (h0 : c ≠ 0) : nextUp p c ≠ 0 := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have h1 : F p (c / 2) := by
      have := F_zpow_mul p (-1) hc
      rwa [zpow_neg_one, inv_mul_eq_div] at this
    have := nextUp_le p hc h1 (by linarith)
    exact ne_of_lt (by linarith)
  · exact ne_of_gt (h.trans (nextUp_gt p h0))

theorem nextDown_ne_zero {c : ℝ} (hc : F p c) (h0 : c ≠ 0) : nextDown p c ≠ 0 :=
  neg_ne_zero.mpr (nextUp_ne_zero p (F_neg p hc) (neg_ne_zero.mpr h0))

theorem nextUp_nextDown {x : ℝ} (hx : F p x) (h0 : x ≠ 0) : nextUp p (nextDown p x) = x := by
  have h := nextDown_nextUp p (F_neg p hx) (neg_ne_zero.mpr h0) (nextUp_ne_zero p (F_neg p hx) (neg_ne_zero.mpr h0))
  unfold nextDown at h ⊢
  linarith

open Classical in
/-- a round of the loop in terms of the sum `V`: stop where `c` is nearest, take `even`'s choice at a tie, else go to
the neighbor `d` on `V`'s side -/
theorem expLoop_succ (hp : 1 < p) (even : ℝ → Prop) {v : List ℝ} (hv : IsExp p v) (k : ℕ) {c : ℝ} (hc : F p c)
    (h0 : c ≠ 0) (hV : v.sum ≠ c) :
    let d := if c < v.sum then nextUp p c else nextDown p c
    expLoop p even v (k + 1) c =
      if 2 * |v.sum - c| < |d - c| then c
      else if 2 * |v.sum - c| = |d - c| then (if even c then c else d)
      else expLoop p even v k d := by
  obtain ⟨r1, r2, -⟩ := expAdd_spec p hp v (-c) hv (F_neg p hc)
  rw [← sub_eq_add_neg] at r2
  obtain ⟨t1, t2⟩ := isExp_two p _ r1
  rw [r2] at t2
  have hup := nextUp_gt p h0
  have hdn := nextDown_lt p h0
  rcases lt_or_gt_of_ne hV with h | h
  · -- `V < c`
    have e1 : ¬c < v.sum := not_lt.mpr h.le
    have hgap : RN p (c - nextDown p c) = c - nextDown p c := RN_of_F p (F_nextDown_sub p h0)
    obtain ⟨w1, w2, -⟩ := expAdd_spec p hp _ (c - nextDown p c) t1 (F_nextDown_sub p h0)
    rw [t2] at w2
    have s1 : expSign (expAdd p v (-c)) = -1 := by
      rw [expSign_eq p r1, r2, sign_neg (by linarith)]
      simp
    have n1 : ((-1 : ℝ) = 0) = False := by norm_num
    have n2 : ((0 : ℝ) < -1) = False := by norm_num
    simp only [expLoop, e1, ite_false, s1, n1, n2, hgap, expSign_eq p w1, w2]
    rw [abs_of_neg (by linarith : v.sum - c < 0), abs_of_neg (by linarith : nextDown p c - c < 0)]
    rcases lt_trichotomy (2 * (v.sum - c) + (c - nextDown p c)) 0 with h2 | h2 | h2
    · have a1 : ¬2 * -(v.sum - c) < -(nextDown p c - c) := by linarith
      have a2 : ¬2 * -(v.sum - c) = -(nextDown p c - c) := fun h => by linarith
      rw [sign_neg h2]
      simp only [a1, a2, ite_false]
      norm_num
    · have a2 : 2 * -(v.sum - c) = -(nextDown p c - c) := by linarith
      rw [h2]
      simp only [a2, ite_true]
      norm_num
    · have a1 : 2 * -(v.sum - c) < -(nextDown p c - c) := by linarith
      rw [sign_pos h2]
      simp only [a1, ite_true]
      norm_num
  · have e1 : c < v.sum := h
    have hgap : RN p (c - nextUp p c) = c - nextUp p c := RN_of_F p (F_nextUp_sub p h0)
    obtain ⟨w1, w2, -⟩ := expAdd_spec p hp _ (c - nextUp p c) t1 (F_nextUp_sub p h0)
    rw [t2] at w2
    have s1 : expSign (expAdd p v (-c)) = 1 := by
      rw [expSign_eq p r1, r2, sign_pos (by linarith)]
      simp
    have n1 : ((1 : ℝ) = 0) = False := by norm_num
    have n2 : ((0 : ℝ) < 1) = True := by norm_num
    simp only [expLoop, e1, ite_true, ite_false, s1, n1, n2, hgap, expSign_eq p w1, w2]
    rw [abs_of_pos (by linarith : 0 < v.sum - c), abs_of_pos (by linarith : 0 < nextUp p c - c)]
    rcases lt_trichotomy (2 * (v.sum - c) + (c - nextUp p c)) 0 with h2 | h2 | h2
    · have a1 : 2 * (v.sum - c) < nextUp p c - c := by linarith
      rw [sign_neg h2]
      simp only [a1, ite_true]
      norm_num
    · have a2 : 2 * (v.sum - c) = nextUp p c - c := by linarith
      rw [h2]
      simp only [a2, ite_true]
      norm_num
    · have a1 : ¬2 * (v.sum - c) < nextUp p c - c := by linarith
      have a2 : ¬2 * (v.sum - c) = nextUp p c - c := fun h => by linarith
      rw [sign_pos h2]
      simp only [a1, a2, ite_false]
      norm_num

/-- `V` lies between the neighbors of `c`, which is 0 only for `V = 0` -/
def NearF (V c : ℝ) : Prop :=
  F p c ∧ (c = 0 → V = 0) ∧ (c < V → V ≤ nextUp p c) ∧ (V < c → nextDown p c ≤ V)

omit [Prec_gt_0 p] in
theorem nearest_self {c : ℝ} (hc : F p c) : Nearest p c c := ⟨hc, fun g _ => by simp⟩

theorem expLoop_done (even : ℝ → Prop) {v : List ℝ} (hp : 1 < p) (hv : IsExp p v) (hF : F p v.sum) (k : ℕ) :
    expLoop p even v k v.sum = v.sum := by
  rcases k with - | k
  · rfl
  · obtain ⟨r1, r2, -⟩ := expAdd_spec p hp v (-v.sum) hv (F_neg p hF)
    have s1 : expSign (expAdd p v (-v.sum)) = 0 := by
      rw [expSign_eq p r1, r2, add_neg_cancel]
      simp
    simp [expLoop, s1]

/-- from a float next to the sum the loop ends at a nearest float, in two rounds at most -/
theorem expLoop_nearest (hp : 1 < p) (even : ℝ → Prop) {v : List ℝ} (hv : IsExp p v) (k : ℕ) {c : ℝ}
    (h : NearF p v.sum c) : Nearest p v.sum (expLoop p even v (k + 2) c) := by
  classical
  obtain ⟨hc, hz, h1, h2⟩ := h
  by_cases hV : v.sum = c
  · rw [← hV] at hc ⊢
    rw [expLoop_done p even hp hv hc]
    exact nearest_self p hc
  have h0 : c ≠ 0 := fun h => hV (by rw [hz h, h])
  rw [show k + 2 = (k + 1) + 1 from rfl, expLoop_succ p hp even hv (k + 1) hc h0 hV]
  have hup := nextUp_gt p h0
  have hdn := nextDown_lt p h0
  -- a float at most half a gap away
  have near : ∀ {c : ℝ}, F p c → c ≠ 0 → 2 * |v.sum - c| ≤ |(if c < v.sum then nextUp p c else nextDown p c) - c| →
      Nearest p v.sum c := by
    intro c hc h0 h
    have hup := nextUp_gt p h0
    have hdn := nextDown_lt p h0
    refine nearest_of_gaps p hc ?_ ?_
    · by_cases hcV : c < v.sum
      · rw [ite_eq_left hcV, abs_of_pos (by linarith), abs_of_pos (by linarith)] at h
        exact Or.inl h
      · exact Or.inr (not_lt.mp hcV)
    · by_cases hcV : c < v.sum
      · exact Or.inr hcV.le
      · rw [ite_eq_right hcV, abs_of_nonpos (by linarith [not_lt.mp hcV]), abs_of_neg (by linarith)] at h
        exact Or.inl (by linarith)
  set d := if c < v.sum then nextUp p c else nextDown p c with hd
  have hFd : F p d := by
    rw [hd]
    split_ifs
    · exact F_nextUp p hc
    · exact F_nextDown p hc
  have hd0 : d ≠ 0 := by
    rw [hd]
    split_ifs
    · exact nextUp_ne_zero p hc h0
    · exact nextDown_ne_zero p hc h0
  -- the sum lies between `c` and `d`
  have hside : |d - v.sum| = |d - c| - |v.sum - c| := by
    rw [hd]
    split_ifs with hcV
    · have := h1 hcV
      rw [abs_of_nonneg (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
      ring
    · have hcV' := lt_of_le_of_ne (not_lt.mp hcV) hV
      have := h2 hcV'
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith), abs_of_neg (by linarith)]
      ring
  split_ifs with a1 a2 a3
  · exact near hc h0 a1.le
  · exact near hc h0 a2.le
  · refine nearest_of_tie p (near hc h0 a2.le) hFd ?_
    rw [hside, ← a2, abs_sub_comm c]
    ring
  · -- past the midpoint: `d` is nearest, and the next round stops there
    have hlt : |d - c| < 2 * |v.sum - c| := lt_of_le_of_ne (not_lt.mp a1) (Ne.symm a2)
    by_cases hVd : v.sum = d
    · rw [← hVd] at hFd ⊢
      rw [expLoop_done p even hp hv hFd]
      exact nearest_self p hFd
    · have hback : (if d < v.sum then nextUp p d else nextDown p d) = c := by
        rw [hd]
        split_ifs with g1 g2 g2
        · exact absurd (h1 g1) (not_le.mpr (by simpa [hd, g1] using g2))
        · exact nextDown_nextUp p hc h0 (nextUp_ne_zero p hc h0)
        · exact nextUp_nextDown p hc h0
        · exfalso
          have g3 := lt_of_le_of_ne (not_lt.mp g1) hV
          exact hVd (le_antisymm (by simpa [hd, g1] using g2) (by simpa [hd, g1] using h2 g3))
      have hstop : 2 * |v.sum - d| < |c - d| := by
        rw [abs_sub_comm v.sum, hside, abs_sub_comm c]
        linarith
      rw [expLoop_succ p hp even hv k hFd hd0 hVd, hback, ite_eq_left hstop]
      exact near hFd hd0 (by rw [hback]; exact hstop.le)

/-! ### The estimate -/

/-- a rounded value `RN(W)`, `W` within `(u/8)|V|` of `V > RN(W)`: `V` is at most the next float -/
theorem start_up {V W : ℝ} (hV : V ≠ 0) (hu8 : u p ≤ 1 / 8) (h : |W - V| ≤ u p / 8 * |V|) (hc : RN p W < V) :
    V ≤ nextUp p (RN p W) := by
  have hu := u_pos p
  have hVp : 0 < |V| := abs_pos.mpr hV
  have hN := RN_nearest p W
  have hW0 : W ≠ 0 := by
    rintro rfl
    rw [zero_sub, abs_neg] at h
    nlinarith
  have hc0 : RN p W ≠ 0 := fun h => hW0 (RN_eq_zero p h)
  set c := RN p W
  set d := nextUp p c with hd
  have hcd : c < d := nextUp_gt p hc0
  have hFd : F p d := F_nextUp p hN.1
  by_contra hlt
  have hdV := not_le.mp hlt
  have h1 := hN.2 d hFd
  have hgap := gap_ge p hFd hN.1 (ne_of_gt hcd)
  rw [abs_of_neg (by linarith : c - d < 0)] at hgap
  -- `W` is at most the midpoint of `c` and `d`
  have hmid : 2 * W ≤ c + d := by
    by_contra hm
    have hm := not_le.mp hm
    have h3 : |c - W| = W - c := by rw [abs_of_neg (by linarith)]; ring
    rw [h3] at h1
    rcases abs_cases (d - W) with ⟨h4, -⟩ | ⟨h4, -⟩ <;> linarith
  have h5 := neg_abs_le (W - V)
  have h6 : |V| ≤ |d| + |W - V| := by
    have h7 : V - d ≤ |W - V| := by linarith
    calc |V| = |d + (V - d)| := by ring_nf
      _ ≤ |d| + |V - d| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos (by linarith : 0 < V - d)]; linarith
  have h8 : |V| ≤ 2 * |d| := by nlinarith
  have h9 : u p * |d| ≤ 2 * (u p / 8 * |V|) := by linarith
  have h10 : u p * |V| ≤ u p / 2 * |V| := by nlinarith
  nlinarith

theorem start_near {V W : ℝ} (hu8 : u p ≤ 1 / 8) (h : |W - V| ≤ u p / 8 * |V|) : NearF p V (RN p W) := by
  by_cases hV : V = 0
  · rw [hV, abs_zero, mul_zero, sub_zero] at h
    have hW : W = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [hV, hW, RN_zero]
    exact ⟨F_zero p, fun _ => rfl, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · have hu := u_pos p
    have hVp : 0 < |V| := abs_pos.mpr hV
    refine ⟨F_RN p W, fun h0 => ?_, start_up p hV hu8 h, fun hc => ?_⟩
    · rw [RN_eq_zero p h0, zero_sub, abs_neg] at h
      nlinarith
    · have h1 := start_up p (V := -V) (W := -W) (neg_ne_zero.mpr hV) hu8 (by
        rw [abs_neg, show -W - -V = -(W - V) by ring, abs_neg]
        exact h) (by rw [RN_neg]; linarith)
      rw [RN_neg] at h1
      unfold nextDown
      linarith

/-- the parts of an expansion of at most 6 summed in binary64: within `2^9 u` of its sum -/
theorem expApprox_le (hp : 53 ≤ p) {l : List ℝ} (hl : IsExp p l) (hn : l.length ≤ 6) :
    |expApprox p l - l.sum| ≤ 2 ^ 9 * u p * |l.sum| := by
  have hu := u_pos p
  have hu53 : u p ≤ 1 / 2 ^ 53 := by
    unfold u
    calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 ^ 53 := by norm_num
  have h1 := expApprox_err p l 0
  rw [zero_add, abs_zero, zero_add] at h1
  have h2 := (isExp_sum p l hl).2.2
  have h3 : (1 + u p) ^ l.length - 1 ≤ 8 * u p := by
    have h4 : (1 + u p) ^ l.length ≤ (1 + u p) ^ 6 := pow_le_pow_right₀ (by linarith) hn
    have h5 : (1 + u p) ^ 6 ≤ 1 + 8 * u p := by
      have : (1 + u p) ^ 6 = 1 + u p * (6 + 15 * u p + 20 * u p ^ 2 + 15 * u p ^ 3 + 6 * u p ^ 4 + u p ^ 5) := by ring
      have hle : ∀ k : ℕ, u p ^ (k + 1) ≤ 1 / 2 ^ 53 := fun k => by
        calc u p ^ (k + 1) = u p ^ k * u p := pow_succ _ _
          _ ≤ 1 * (1 / 2 ^ 53) := mul_le_mul (pow_le_one₀ hu.le (by linarith [show (1 : ℝ) / 2 ^ 53 ≤ 1 by norm_num]))
            hu53 hu.le zero_le_one
          _ = _ := one_mul _
      have k2 := hle 1
      have k3 := hle 2
      have k4 := hle 3
      have k5 := hle 4
      norm_num at k2 k3 k4 k5 hu53
      rw [this]
      nlinarith
    linarith
  have h6 : (2 : ℝ) ^ l.length - 1 ≤ 63 := by
    have : (2 : ℝ) ^ l.length ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hn
    linarith
  have h7 : 0 ≤ (1 + u p) ^ l.length - 1 := by linarith [one_le_pow₀ (n := l.length) (by linarith : (1 : ℝ) ≤ 1 + u p)]
  calc _ ≤ ((1 + u p) ^ l.length - 1) * (l.map (|·|)).sum := h1
    _ ≤ (8 * u p) * (63 * |l.sum|) := by
        have h8 : (2 ^ l.length - 1) * |l.sum| ≤ 63 * |l.sum| := mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
        refine mul_le_mul h3 (h2.trans h8) ?_ (by positivity)
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg y
    _ ≤ _ := by nlinarith [mul_nonneg hu.le (abs_nonneg l.sum)]

/-- `Expansion::nearest` returns a float nearest the sum of an expansion of at most 5 parts -/
theorem expNearest_spec (hp : 53 ≤ p) (even : ℝ → Prop) {v : List ℝ} (hv : IsExp p v) (hn : v.length ≤ 5) :
    Nearest p v.sum (expNearest p even v) := by
  have hu := u_pos p
  have hu53 : u p ≤ 1 / 2 ^ 53 := by
    unfold u
    calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 ^ 53 := by norm_num
  have hp1 : 1 < p := by omega
  refine expLoop_nearest p hp1 even hv 2 (start_near p (by linarith [show (1 : ℝ) / 2 ^ 53 ≤ 1 / 8 by norm_num]) ?_)
  have h1 := expApprox_le p hp hv (by omega)
  set c0 := expApprox p v
  obtain ⟨w1, w2, w3⟩ := expAdd_spec p hp1 v (-c0) hv (F_neg p (F_expApprox p v))
  have h2 := expApprox_le p hp w1 (by omega)
  rw [w2] at h2
  calc |c0 + expApprox p (expAdd p v (-c0)) - v.sum| = |expApprox p (expAdd p v (-c0)) - (v.sum + -c0)| := by ring_nf
    _ ≤ _ := h2
    _ ≤ 2 ^ 9 * u p * (2 ^ 9 * u p * |v.sum|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rwa [show v.sum + -c0 = -(c0 - v.sum) by ring, abs_neg]
    _ = u p * (2 ^ 18 * u p) * |v.sum| := by ring
    _ ≤ u p * (1 / 8) * |v.sum| := by
        have : 2 ^ 18 * u p ≤ 1 / 8 := by
          calc 2 ^ 18 * u p ≤ 2 ^ 18 * (1 / 2 ^ 53) := by gcongr
            _ ≤ _ := by norm_num
        have h0 := abs_nonneg v.sum
        gcongr
    _ = _ := by ring

/-! ### The quick split -/

/-- a float within `room` of `z`, up to three roundings, is nearest `z` -/
theorem nearest_of_room (hp : 53 ≤ p) {z c r : ℝ} (hc : F p c) (hr0 : 0 ≤ r) (hr : r < room p c)
    (hz : |z - c| ≤ (1 + u p) ^ 2 * r) : Nearest p z c := by
  have hu := u_pos p
  have hu53 : u p ≤ 1 / 2 ^ 53 := by
    unfold u
    calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 / 2 ^ 53 := by norm_num
  have h0 : c ≠ 0 := by
    rintro rfl
    have h1 : nextUp p 0 = 0 := by
      have h2 := FloatSpec.Core.FLX.ulp_FLX_0 (prec := p) 2 trivial
      have h3 : FloatSpec.Core.Ulp.ulp 2 (FloatSpec.Core.FLX.FLX_exp p) 0 = 0 := by
        simpa [Std.Do.wp, Std.Do.PostCond.noThrow, pure] using h2
      simp [nextUp, FloatSpec.Core.Ulp.succ, h3]
    have h2 : room p 0 = 0 := by simp [room, nextDown, h1, RN_zero]
    linarith
  have hup := nextUp_gt p h0
  have hdn := nextDown_lt p h0
  have e1 : RN p (nextUp p c - c) = nextUp p c - c := by
    have := F_neg p (F_nextUp_sub p h0)
    rw [neg_sub] at this
    exact RN_of_F p this
  have e2 : RN p (c - nextDown p c) = c - nextDown p c := RN_of_F p (F_nextDown_sub p h0)
  unfold room at hr
  rw [e1, e2] at hr
  set m := min (nextUp p c - c) (c - nextDown p c)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  have h1 : RN p (m * (1 / 2 - 1 / 2 ^ 51)) ≤ (1 + u p) * (m * (1 / 2 - 1 / 2 ^ 51)) := by
    have h2 := abs_RN_le p (m * (1 / 2 - 1 / 2 ^ 51))
    rw [abs_of_pos (mul_pos hm (by norm_num) : 0 < m * (1 / 2 - 1 / 2 ^ 51))] at h2
    exact (le_abs_self _).trans h2
  have h3 : 2 * |z - c| ≤ m := by
    have h4 : (1 + u p) ^ 3 * (1 / 2 - 1 / 2 ^ 51) ≤ 1 / 2 := by
      have h5 : (1 + u p) ^ 3 ≤ (1 + 1 / 2 ^ 53) ^ 3 := by gcongr
      calc _ ≤ (1 + 1 / 2 ^ 53) ^ 3 * (1 / 2 - 1 / 2 ^ 51 : ℝ) := mul_le_mul_of_nonneg_right h5 (by norm_num)
        _ ≤ _ := by norm_num
    calc 2 * |z - c| ≤ 2 * ((1 + u p) ^ 2 * ((1 + u p) * (m * (1 / 2 - 1 / 2 ^ 51)))) := by
          have := hr.le.trans h1
          have := hz.trans (mul_le_mul_of_nonneg_left this (by positivity))
          linarith
      _ = 2 * ((1 + u p) ^ 3 * (1 / 2 - 1 / 2 ^ 51)) * m := by ring
      _ ≤ 2 * (1 / 2) * m := by gcongr
      _ = m := by ring
  refine nearest_of_gaps p hc (Or.inl ?_) (Or.inl ?_)
  · have := (le_abs_self (z - c))
    have := min_le_left (nextUp p c - c) (c - nextDown p c)
    linarith
  · have := (neg_abs_le (z - c))
    have := min_le_right (nextUp p c - c) (c - nextDown p c)
    linarith

/-- `nearest_dd` on four floats of sum `T`: `h` is nearest `T` and `ℓ` nearest `T - h` -/
theorem nearestDD_spec (hp : 53 ≤ p) (even : ℝ → Prop) (t : ℝ × ℝ × ℝ × ℝ)
    (ht : F p t.1 ∧ F p t.2.1 ∧ F p t.2.2.1 ∧ F p t.2.2.2) :
    Nearest p (t.1 + t.2.1 + t.2.2.1 + t.2.2.2) (nearestDD p even t).1 ∧
      Nearest p (t.1 + t.2.1 + t.2.2.1 + t.2.2.2 - (nearestDD p even t).1) (nearestDD p even t).2 := by
  have hu := u_pos p
  have hp1 : 1 < p := by omega
  obtain ⟨h0, h1, h2, h3⟩ := ht
  have a1 := twoSum_add p hp1 h0 h1
  have a2 := twoSum_add p hp1 h2 h3
  have hFh : F p (twoSum p t.1 t.2.1).1 := F_twoSum_fst p _ _
  have a3 := twoSum_add p hp1 (F_twoSum_snd p t.1 t.2.1) (F_twoSum_fst p t.2.2.1 t.2.2.2)
  have hFx : F p (twoSum p (twoSum p t.1 t.2.1).2 (twoSum p t.2.2.1 t.2.2.2).1).1 := F_twoSum_fst p _ _
  simp only [nearestDD]
  split_ifs with hq
  · obtain ⟨q1, q2⟩ := hq
    simp only
    generalize (twoSum p t.1 t.2.1).1 = h at *
    generalize (twoSum p t.1 t.2.1).2 = e at *
    generalize (twoSum p t.2.2.1 t.2.2.2).1 = s at *
    generalize (twoSum p t.2.2.1 t.2.2.2).2 = e2 at *
    generalize (twoSum p e s).1 = x at *
    generalize (twoSum p e s).2 = e3 at *
    have b1 := abs_RN_sub_le_u_RN p (e3 + e2)
    set y := RN p (e3 + e2)
    have b2 : |e3 + e2| ≤ (1 + u p) * |y| := by
      calc |e3 + e2| = |y + -(y - (e3 + e2))| := by ring_nf
        _ ≤ |y| + |-(y - (e3 + e2))| := abs_add_le _ _
        _ ≤ _ := by rw [abs_neg]; linarith
    have b3 := abs_RN_sub_le_u_RN p (|x| + |y|)
    have hxy : 0 ≤ |x| + |y| := by positivity
    have hR0 : 0 ≤ RN p (|x| + |y|) := by
      have := RN_mono p hxy
      rwa [RN_zero] at this
    rw [abs_of_nonneg hR0] at b3
    have b4 := neg_abs_le (RN p (|x| + |y|) - (|x| + |y|))
    constructor
    · refine nearest_of_room p hp hFh hR0 q1 ?_
      calc |t.1 + t.2.1 + t.2.2.1 + t.2.2.2 - h| = |x + (e3 + e2)| := by
            congr 1
            linarith
        _ ≤ |x| + |e3 + e2| := abs_add_le _ _
        _ ≤ (1 + u p) * (|x| + |y|) := by nlinarith [abs_nonneg x]
        _ ≤ (1 + u p) * ((1 + u p) * RN p (|x| + |y|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            linarith
        _ = _ := by ring
    · refine nearest_of_room p hp hFx (abs_nonneg y) q2 ?_
      calc |t.1 + t.2.1 + t.2.2.1 + t.2.2.2 - h - x| = |e3 + e2| := by
            congr 1
            linarith
        _ ≤ _ := b2
        _ ≤ _ := by nlinarith [abs_nonneg y, mul_nonneg hu.le (abs_nonneg y)]
  · obtain ⟨v1, s1, n1⟩ := expAdd_spec p hp1 [] t.1 trivial h0
    obtain ⟨v2, s2, n2⟩ := expAdd_spec p hp1 _ t.2.1 v1 h1
    obtain ⟨v3, s3, n3⟩ := expAdd_spec p hp1 _ t.2.2.1 v2 h2
    obtain ⟨v4, s4, n4⟩ := expAdd_spec p hp1 _ t.2.2.2 v3 h3
    rw [s3, s2, s1, List.sum_nil, zero_add] at s4
    simp only [List.length_nil] at n1
    have hi := expNearest_spec p hp even v4 (by omega)
    rw [s4] at hi
    set V := expAdd p (expAdd p (expAdd p (expAdd p [] t.1) t.2.1) t.2.2.1) t.2.2.2
    obtain ⟨v5, s5, n5⟩ := expAdd_spec p hp1 V _ v4 (F_neg p hi.1)
    have lo := expNearest_spec p hp even v5 (by omega)
    rw [s5, s4, ← sub_eq_add_neg] at lo
    exact ⟨hi, lo⟩

/-- `nearest_dd` within `u²` of the sum, its result two floats with `|ℓ| ≤ u|h|` -/
theorem nearestDD_err (hp : 53 ≤ p) (even : ℝ → Prop) (t : ℝ × ℝ × ℝ × ℝ)
    (ht : F p t.1 ∧ F p t.2.1 ∧ F p t.2.2.1 ∧ F p t.2.2.2) :
    FPair p (nearestDD p even t) ∧ |dwVal (nearestDD p even t) - (t.1 + t.2.1 + t.2.2.1 + t.2.2.2)| ≤
      u p ^ 2 * |t.1 + t.2.1 + t.2.2.1 + t.2.2.2| := by
  have hu := u_pos p
  obtain ⟨h1, h2⟩ := nearestDD_spec p hp even t ht
  set T := t.1 + t.2.1 + t.2.2.1 + t.2.2.2
  set z := nearestDD p even t
  obtain ⟨a1, a2⟩ := h1.abs_le
  obtain ⟨b1, -⟩ := h2.abs_le
  refine ⟨⟨h1.1, h2.1, ?_⟩, ?_⟩
  · -- `u|h|` is a float at least `|T - h|`, so a nearest float is no larger
    have hF : F p (u p * |z.1|) := by
      have h3 : F p |z.1| := by
        rcases abs_choice z.1 with h | h <;> rw [h]
        · exact h1.1
        · exact F_neg p h1.1
      exact F_zpow_mul p (-p) h3
    rw [abs_sub_comm] at a2
    set r := T - z.1
    rw [abs_le]
    have h4 := abs_le.mp a2
    constructor
    · by_contra hlt
      have hlt := not_le.mp hlt
      have := h2.2 _ (F_neg p hF)
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at this
      linarith
    · by_contra hlt
      have hlt := not_le.mp hlt
      have := h2.2 _ hF
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at this
      linarith
  · calc |dwVal z - T| = |z.2 - (T - z.1)| := by unfold dwVal; ring_nf
      _ ≤ _ := b1
      _ ≤ u p * (u p * |T|) := by
          rw [abs_sub_comm] at a1
          exact mul_le_mul_of_nonneg_left a1 hu.le
      _ = _ := by ring

end ExpansionBounds
