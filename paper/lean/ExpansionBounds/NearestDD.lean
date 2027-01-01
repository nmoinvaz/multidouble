import ExpansionBounds.FastDot
import FloatSpec.src.Core.Ulp

/-!
# The rounding of four floats to a double-double

`nearest_dd` of `src/dot.rs` rounds `t_0 + t_1 + t_2 + t_3` to `(h, ℓ)`, `h` a float nearest the sum and `ℓ` a float
nearest the rest. Where its quick split passes a test on the gaps around `h` and `ℓ`, that split is the result;
otherwise the sum is held exactly as an expansion (`expAdd`, Shewchuk's GROW-EXPANSION without zeros), and `expNearest`
moves an estimate to a nearest float by the sign of an exact difference. Both ways return nearest floats
(`nearestDD_spec`), so the pair is within `u²|t_0 + t_1 + t_2 + t_3|` (`nearestDD_err`) and `|ℓ| ≤ u|h|`.

The pair need not be a double word: where the rest lies just below half a gap of an odd `h`, `ℓ` rounds to that half
gap, and `RN(h + ℓ)` is the even neighbor of `h`.
-/

namespace ExpansionBounds

open FloatSpec.Core.Defs

variable (p : ℤ)

/-! ### The code -/

/-- `f64::next_up`, the least float above `x`; at 0 the model has none, and it is 0 -/
noncomputable def nextUp (x : ℝ) : ℝ := FloatSpec.Core.Ulp.succ 2 (FloatSpec.Core.FLX.FLX_exp p) x

/-- `f64::next_down` -/
noncomputable def nextDown (x : ℝ) : ℝ := -nextUp p (-x)

/-- a little less than half the gap from `v` to its nearer neighbor -/
noncomputable def room (v : ℝ) : ℝ :=
  RN p (min (RN p (nextUp p v - v)) (RN p (v - nextDown p v)) * (1 / 2 - 1 / 2 ^ 51))

open Classical in
/-- `Expansion::add`: the expansion `l`, its parts in increasing magnitude, plus `q`, exactly, its zeros left out -/
noncomputable def expAdd : List ℝ → ℝ → List ℝ
  | [], q => if q = 0 then [] else [q]
  | h :: l, q =>
    let st := twoSum p q h
    if st.2 = 0 then expAdd l st.1 else st.2 :: expAdd l st.1

/-- `Expansion::sign`: the sign of its largest part, 0 for none -/
noncomputable def expSign (l : List ℝ) : ℝ := (SignType.sign (l.getLastD 0) : ℝ)

/-- the parts of an expansion summed in binary64 -/
noncomputable def expApprox (l : List ℝ) : ℝ := l.foldl (fun s x => RN p (s + x)) 0

open Classical in
/-- the loop of `Expansion::nearest` of at most `k` rounds from the candidate `c`; `even` decides a tie -/
noncomputable def expLoop (even : ℝ → Prop) (v : List ℝ) : ℕ → ℝ → ℝ
  | 0, c => c
  | k + 1, c =>
    let r := expAdd p v (-c)
    let s := expSign r
    if s = 0 then c
    else
      let next := if 0 < s then nextUp p c else nextDown p c
      let past := expSign (expAdd p (r.map fun x => RN p (x * 2)) (RN p (c - next))) * s
      if past < 0 then c
      else if past = 0 then (if even c then c else next)
      else expLoop even v k next

/-- `Expansion::nearest`: an estimate of the sum, refined once, and the loop -/
noncomputable def expNearest (even : ℝ → Prop) (v : List ℝ) : ℝ :=
  let c0 := expApprox p v
  expLoop p even v 4 (RN p (c0 + expApprox p (expAdd p v (-c0))))

open Classical in
/-- `nearest_dd` of four finite floats -/
noncomputable def nearestDD (even : ℝ → Prop) (t : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let h := twoSum p t.1 t.2.1
  let s := twoSum p t.2.2.1 t.2.2.2
  let x := twoSum p h.2 s.1
  let y := RN p (x.2 + s.2)
  if RN p (|x.1| + |y|) < room p h.1 ∧ |y| < room p x.1 then (h.1, x.1)
  else
    let v := expAdd p (expAdd p (expAdd p (expAdd p [] t.1) t.2.1) t.2.2.1) t.2.2.2
    let hi := expNearest p even v
    (hi, expNearest p even (expAdd p v (-hi)))

/-! ### Neighbors -/

variable [Prec_gt_0 p]

/-- `c` is a float nearest `z` -/
def Nearest (z c : ℝ) : Prop := Rnd_N_pt (F p) z c

/-- a nearest float is as near as `RN` -/
theorem Nearest.abs_eq {z c : ℝ} (h : Nearest p z c) : |c - z| = |RN p z - z| :=
  le_antisymm (h.2 _ (F_RN p z)) ((RN_nearest p z).2 _ h.1)

/-- a nearest float `c` is within `u|z|` of `z`, and within `u|c|` -/
theorem Nearest.abs_le {z c : ℝ} (h : Nearest p z c) : |c - z| ≤ u p * |z| ∧ |c - z| ≤ u p * |c| := by
  have hu := u_pos p
  have h1 := h.abs_eq.trans_le (abs_RN_sub_le_us p z)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _)), ?_⟩
  have h2 : |z| ≤ |c| + |c - z| := by
    calc |z| = |c + -(c - z)| := by ring_nf
      _ ≤ |c| + |-(c - z)| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have h3 : us p * (1 + u p) = u p := by unfold us; field_simp
  have h4 : (1 + u p) * |c - z| ≤ u p * |z| := by
    calc _ ≤ (1 + u p) * (us p * |z|) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = us p * (1 + u p) * |z| := by ring
      _ = _ := by rw [h3]
  have h5 := mul_le_mul_of_nonneg_left h2 hu.le
  linarith

theorem nextUp_gt {x : ℝ} (h0 : x ≠ 0) : x < nextUp p x := by
  have h := FloatSpec.Core.Ulp.succ_gt_id (beta := 2) (fexp := FloatSpec.Core.FLX.FLX_exp p) x h0 (by norm_num)
  simpa [Std.Do.wp, Std.Do.PostCond.noThrow, pure, nextUp] using h

theorem F_nextUp {x : ℝ} (hx : F p x) : F p (nextUp p x) := by
  have h := FloatSpec.Core.Ulp.generic_format_succ (beta := 2) (fexp := FloatSpec.Core.FLX.FLX_exp p) x hx
    (by norm_num) trivial
  simpa [Std.Do.wp, Std.Do.PostCond.noThrow, pure, nextUp, F] using h

/-- no float lies between `x` and `nextUp x` -/
theorem nextUp_le {x y : ℝ} (hx : F p x) (hy : F p y) (h : x < y) : nextUp p x ≤ y := by
  have h := FloatSpec.Core.Ulp.succ_le_lt (beta := 2) (fexp := FloatSpec.Core.FLX.FLX_exp p) x y hx hy h (by norm_num)
  simpa [Std.Do.wp, Std.Do.PostCond.noThrow, pure, nextUp] using h

theorem nextDown_lt {x : ℝ} (h0 : x ≠ 0) : nextDown p x < x := by
  have := nextUp_gt p (neg_ne_zero.mpr h0)
  unfold nextDown
  linarith

theorem F_nextDown {x : ℝ} (hx : F p x) : F p (nextDown p x) := F_neg p (F_nextUp p (F_neg p hx))

theorem le_nextDown {x y : ℝ} (hx : F p x) (hy : F p y) (h : y < x) : y ≤ nextDown p x := by
  have := nextUp_le p (F_neg p hx) (F_neg p hy) (neg_lt_neg h)
  unfold nextDown
  linarith

theorem nextDown_nextUp {x : ℝ} (hx : F p x) (h0 : x ≠ 0) (h1 : nextUp p x ≠ 0) : nextDown p (nextUp p x) = x := by
  have h := nextUp_gt p h0
  have hF := F_nextUp p hx
  refine le_antisymm ?_ (le_nextDown p hF hx h)
  by_contra hlt
  have := nextUp_le p hx (F_nextDown p hF) (not_le.mp hlt)
  exact absurd (nextDown_lt p h1) (not_lt.mpr this)

/-- a nonzero multiple of `2^E` is at least `2^E` -/
theorem zpow_le_abs_of_mult {E : ℤ} {z : ℝ} (hz : Mult E z) (h0 : z ≠ 0) : (2 : ℝ) ^ E ≤ |z| := by
  obtain ⟨k, rfl⟩ := hz
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h0
  have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ E)]
  exact le_mul_of_one_le_left (by positivity) this

/-- two floats apart differ by at least `u` times either -/
theorem gap_ge {x y : ℝ} (hx : F p x) (hy : F p y) (h : x ≠ y) : u p * |x| ≤ |y - x| := by
  have hu := u_pos p
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hp0 := ‹Prec_gt_0 p›.pos
  obtain ⟨e, hme, hlo, hhi⟩ := exists_exp p hx h0
  have hue : u p * (2 : ℝ) ^ (e + p) = (2 : ℝ) ^ e := by
    unfold u
    rw [← zpow_add₀ two_ne_zero]
    congr 1
    ring
  by_cases hy1 : (2 : ℝ) ^ (e + p - 1) ≤ |y|
  · have hmy := mult_of_F p hy hy1
    have := zpow_le_abs_of_mult (hmy.sub hme) (sub_ne_zero.mpr h.symm)
    nlinarith
  · -- `y` is below the binade of `x`: at most `2^{e+p-1} - 2^{e-1}`
    have hy2 := not_le.mp hy1
    have hyb : |y| + (2 : ℝ) ^ (e - 1) ≤ (2 : ℝ) ^ (e + p - 1) := by
      by_cases hy3 : (2 : ℝ) ^ (e - 1 + p - 1) ≤ |y|
      · have hmy : Mult (e - 1) y := mult_of_F p hy hy3
        have hma : Mult (e - 1) |y| := by
          rcases abs_choice y with h1 | h1 <;> rw [h1]
          · exact hmy
          · obtain ⟨k, hk⟩ := hmy
            exact ⟨-k, by rw [hk]; push_cast; ring⟩
        have hm2 : Mult (e - 1) ((2 : ℝ) ^ (e + p - 1)) := by
          refine ⟨2 ^ p.toNat, ?_⟩
          push_cast
          rw [← zpow_natCast, Int.toNat_of_nonneg hp0.le, ← zpow_add₀ two_ne_zero]
          congr 1
          ring
        have h1 := zpow_le_abs_of_mult (hm2.sub hma) (ne_of_gt (by linarith))
        rw [abs_of_pos (by linarith)] at h1
        linarith
      · have h1 : (2 : ℝ) ^ (e - 1 + p - 1) + (2 : ℝ) ^ (e - 1 + p - 1) = (2 : ℝ) ^ (e + p - 1) := by
          rw [← two_mul, ← zpow_one_add₀ two_ne_zero]
          congr 1
          ring
        have h2 : (2 : ℝ) ^ (e - 1) ≤ (2 : ℝ) ^ (e - 1 + p - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith [not_le.mp hy3]
    have h1 : |x| - |y| ≤ |y - x| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub x y
    have h2 : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by
      rw [← zpow_one_add₀ two_ne_zero]
      congr 1
      ring
    have h3 : u p * (2 : ℝ) ^ (e + p - 1) = (2 : ℝ) ^ (e - 1) := by
      unfold u
      rw [← zpow_add₀ two_ne_zero]
      congr 1
      ring
    have hu1 : u p ≤ 1 := by
      unfold u
      calc (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 := zpow_zero _
    nlinarith

omit [Prec_gt_0 p] in
/-- the gap from a nonzero float to its neighbor is a power of two -/
theorem nextUp_sub {x : ℝ} (h0 : x ≠ 0) : ∃ e : ℤ, nextUp p x - x = (2 : ℝ) ^ e := by
  unfold nextUp FloatSpec.Core.Ulp.succ
  split_ifs with h
  · refine ⟨FloatSpec.Core.Generic_fmt.cexp 2 (FloatSpec.Core.FLX.FLX_exp p) x, ?_⟩
    simp [FloatSpec.Core.Ulp.ulp, h0]
  · simp only [FloatSpec.Core.Ulp.pred_pos]
    split_ifs with h1
    · refine ⟨FloatSpec.Core.FLX.FLX_exp p (FloatSpec.Core.Raux.mag 2 (-x) - 1), ?_⟩
      push_cast
      ring
    · refine ⟨FloatSpec.Core.Generic_fmt.cexp 2 (FloatSpec.Core.FLX.FLX_exp p) (-x), ?_⟩
      simp [FloatSpec.Core.Ulp.ulp, h0]

theorem F_nextUp_sub {x : ℝ} (h0 : x ≠ 0) : F p (x - nextUp p x) := by
  obtain ⟨e, he⟩ := nextUp_sub p h0
  rw [show x - nextUp p x = -(2 : ℝ) ^ e by linarith]
  exact F_neg p (F_two_zpow p e)

theorem F_nextDown_sub {x : ℝ} (h0 : x ≠ 0) : F p (x - nextDown p x) := by
  have := F_neg p (F_nextUp_sub p (neg_ne_zero.mpr h0))
  unfold nextDown
  rwa [show x - -nextUp p (-x) = -(-x - nextUp p (-x)) by ring]

/-- within half the gap above and below, a float is nearest -/
theorem nearest_of_gaps {z c : ℝ} (hc : F p c) (h1 : 2 * (z - c) ≤ nextUp p c - c ∨ z ≤ c)
    (h2 : 2 * (c - z) ≤ c - nextDown p c ∨ c ≤ z) : Nearest p z c := by
  refine ⟨hc, fun g hg => ?_⟩
  rcases lt_trichotomy g c with h | rfl | h
  · have h3 := le_nextDown p hc hg h
    rcases le_total z c with hz | hz
    · rcases h2 with h2 | h2
      · rw [abs_of_nonneg (by linarith : 0 ≤ c - z)]
        exact le_trans (by linarith) (neg_le_abs (g - z))
      · rw [show z = c by linarith]
        simp
    · rw [abs_of_nonpos (by linarith : c - z ≤ 0), abs_of_nonpos (by linarith : g - z ≤ 0)]
      linarith
  · exact le_rfl
  · have h3 := nextUp_le p hc hg h
    rcases le_total c z with hz | hz
    · rcases h1 with h1 | h1
      · rw [abs_of_nonpos (by linarith : c - z ≤ 0)]
        exact le_trans (by linarith) (le_abs_self (g - z))
      · rw [show z = c by linarith]
        simp
    · rw [abs_of_nonneg (by linarith : 0 ≤ c - z), abs_of_nonneg (by linarith : 0 ≤ g - z)]
      linarith

omit [Prec_gt_0 p] in
/-- a tie: the other neighbor is as near -/
theorem nearest_of_tie {z c d : ℝ} (hc : Nearest p z c) (hd : F p d) (h : |d - z| = |c - z|) : Nearest p z d :=
  ⟨hd, fun g hg => h.trans_le (hc.2 g hg)⟩

/-! ### Expansions -/

/-- the parts of an expansion: nonzero floats, each at most half a power of two that divides every later one -/
def IsExp : List ℝ → Prop
  | [] => True
  | h :: l => F p h ∧ h ≠ 0 ∧ (∃ G : ℤ, |h| ≤ (2 : ℝ) ^ (G - 1) ∧ ∀ x ∈ l, Mult G x) ∧ IsExp l

theorem half_zpow (G : ℤ) : (2 : ℝ) ^ (G - 1) = (2 : ℝ) ^ G / 2 := by
  rw [zpow_sub_one₀ two_ne_zero]
  ring

/-- a nonzero rounded value is a multiple of a power of two whose half bounds the rounding -/
theorem RN_half_grid {z : ℝ} (h0 : RN p z ≠ 0) : ∃ g : ℤ, Mult g (RN p z) ∧ |RN p z - z| ≤ (2 : ℝ) ^ (g - 1) := by
  have hp0 := ‹Prec_gt_0 p›.pos
  obtain ⟨g, hm, -, hhi⟩ := exists_exp p (F_RN p z) h0
  refine ⟨g, hm, ?_⟩
  have hN := (RN_nearest p z).2
  set s := RN p z
  have hG : (0 : ℝ) < 2 ^ g := by positivity
  have hone : Mult g ((2 : ℝ) ^ g) := ⟨1, by push_cast; ring⟩
  -- one step of the grid past `s` is still within the binade's end
  have hb : |s| + (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (g + p) := by
    obtain ⟨k, hk⟩ := hm
    have e1 : (2 : ℝ) ^ (g + p) = ((2 : ℤ) ^ p.toNat : ℤ) * (2 : ℝ) ^ g := by
      push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg hp0.le, ← zpow_add₀ two_ne_zero, add_comm]
    rw [hk, abs_mul, abs_of_pos hG, e1] at hhi ⊢
    have h1 : |(k : ℝ)| < ((2 : ℤ) ^ p.toNat : ℤ) := lt_of_mul_lt_mul_right hhi hG.le
    have h2 : |k| + 1 ≤ (2 : ℤ) ^ p.toNat := by
      have : |k| < (2 : ℤ) ^ p.toNat := by exact_mod_cast h1
      omega
    have h3 : |(k : ℝ)| + 1 ≤ ((2 : ℤ) ^ p.toNat : ℤ) := by exact_mod_cast h2
    nlinarith
  have h1 := hN (s + 2 ^ g) (F_of_mult_le p (hm.add hone) ((abs_add_le _ _).trans (by
    rw [abs_of_pos hG]
    exact hb)))
  have h2 := hN (s - 2 ^ g) (F_of_mult_le p (hm.sub hone) ((abs_sub _ _).trans (by
    rw [abs_of_pos hG]
    exact hb)))
  rw [half_zpow]
  rcases le_total 0 (s - z) with h | h
  · rw [abs_of_nonneg h] at h1 h2 ⊢
    rcases le_abs'.mp h2 with h3 | h3 <;> linarith
  · rw [abs_of_nonpos h] at h1 h2 ⊢
    rcases le_abs'.mp h1 with h3 | h3 <;> linarith

omit [Prec_gt_0 p] in
theorem twoSum_mem_grid {E : ℤ} {a b : ℝ} (ha : Mult E a) (hb : Mult E b) :
    Mult E (twoSum p a b).1 ∧ Mult E (twoSum p a b).2 := by
  have hs := RN_mult p (ha.add hb)
  have hb' := RN_mult p (hs.sub ha)
  exact ⟨hs, RN_mult p ((RN_mult p (ha.sub (RN_mult p (hs.sub hb')))).add (RN_mult p (hb.sub hb')))⟩

omit [Prec_gt_0 p] in
theorem expAdd_mult {E : ℤ} (l : List ℝ) : ∀ q, Mult E q → (∀ x ∈ l, Mult E x) → ∀ x ∈ expAdd p l q, Mult E x := by
  induction l with
  | nil =>
    intro q hq _ x hx
    simp only [expAdd] at hx
    split_ifs at hx
    · simp at hx
    · rw [List.mem_singleton.mp hx]
      exact hq
  | cons h l ih =>
    intro q hq hl x hx
    obtain ⟨h1, h2⟩ := twoSum_mem_grid p hq (hl h (by simp))
    have h3 := ih _ h1 fun x hx => hl x (by simp [hx])
    simp only [expAdd] at hx
    split_ifs at hx
    · exact h3 x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h2
      · exact h3 x hx

/-- `Expansion::add` returns an expansion of the exact sum, of at most one part more -/
theorem expAdd_spec (hp : 1 < p) (l : List ℝ) : ∀ q, IsExp p l → F p q →
    IsExp p (expAdd p l q) ∧ (expAdd p l q).sum = l.sum + q ∧ (expAdd p l q).length ≤ l.length + 1 := by
  induction l with
  | nil =>
    intro q _ hq
    simp only [expAdd]
    split_ifs with h
    · simp [IsExp, h]
    · obtain ⟨e, -, -, hb⟩ := exists_exp p hq h
      exact ⟨⟨hq, h, ⟨e + p + 1, by rw [add_sub_cancel_right]; exact hb.le, by simp⟩, trivial⟩, by simp, by simp⟩
  | cons h l ih =>
    intro q ⟨hFh, hh0, ⟨G, hG, hGl⟩, hl⟩ hq
    obtain ⟨hs, hle, -⟩ := facts_a p hp hq hFh
    have hFs : F p (twoSum p q h).1 := F_twoSum_fst p q h
    have hFe : F p (twoSum p q h).2 := F_twoSum_snd p q h
    obtain ⟨i1, i2, i3⟩ := ih _ hl hFs
    simp only [expAdd]
    split_ifs with h0
    · refine ⟨i1, ?_, i3.trans (by simp)⟩
      rw [i2, List.sum_cons]
      linarith
    · refine ⟨⟨hFe, h0, ?_, i1⟩, ?_, by simpa using i3⟩
      · have hs0 : RN p (q + h) ≠ 0 := by
          intro hz
          have h1 : q + h = 0 := RN_eq_zero p hz
          have h2 : (twoSum p q h).1 = 0 := hz
          exact h0 (by linarith)
        obtain ⟨g, hg1, hg2⟩ := RN_half_grid p hs0
        have e1 : |(twoSum p q h).2| ≤ (2 : ℝ) ^ (g - 1) := by
          rw [show (twoSum p q h).2 = -(RN p (q + h) - (q + h)) by
            have : (twoSum p q h).1 = RN p (q + h) := rfl
            linarith, abs_neg]
          exact hg2
        have e2 : |(twoSum p q h).2| ≤ (2 : ℝ) ^ (G - 1) :=
          (hle.trans ((min_le_left _ _).trans (min_le_right _ _))).trans hG
        refine ⟨min g G, ?_, expAdd_mult p l _ (hg1.mono (min_le_left _ _)) fun x hx =>
          (hGl x hx).mono (min_le_right _ _)⟩
        rcases min_choice g G with h1 | h1 <;> rw [h1] <;> assumption
      · rw [List.sum_cons, i2, List.sum_cons]
        linarith

theorem mult_sum {E : ℤ} (l : List ℝ) (h : ∀ x ∈ l, Mult E x) : Mult E l.sum := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))

omit [Prec_gt_0 p] in
/-- the sign of an expansion is that of its largest part, and it bounds its parts -/
theorem isExp_sum (l : List ℝ) (hl : IsExp p l) :
    (l ≠ [] → l.sum ≠ 0) ∧ SignType.sign (l.getLastD 0) = SignType.sign l.sum ∧
      (l.map (|·|)).sum ≤ (2 ^ l.length - 1) * |l.sum| := by
  induction l with
  | nil => simp
  | cons h l ih =>
    obtain ⟨-, hh0, ⟨G, hG, hGl⟩, hl⟩ := hl
    obtain ⟨i1, i2, i3⟩ := ih hl
    rcases l with - | ⟨a, l⟩
    · simp [hh0]
      norm_num
    · set S := (a :: l).sum with hS
      have hS0 : S ≠ 0 := i1 (by simp)
      have hSG := zpow_le_abs_of_mult (mult_sum _ hGl) hS0
      rw [half_zpow] at hG
      have hpos : (0 : ℝ) < 2 ^ G := by positivity
      have hlt : |h| ≤ |S| / 2 := by linarith
      have hSp : 0 < |S| := abs_pos.mpr hS0
      have hsum : (h :: a :: l).sum = h + S := by rw [List.sum_cons]
      have hlow : |S| / 2 ≤ |h + S| := by
        have : |S| ≤ |h + S| + |h| := by
          calc |S| = |(h + S) + -h| := by ring_nf
            _ ≤ |h + S| + |-h| := abs_add_le _ _
            _ = _ := by rw [abs_neg]
        linarith
      rw [hsum]
      refine ⟨fun _ h0 => ?_, ?_, ?_⟩
      · rw [h0, abs_zero] at hlow
        linarith
      · rw [show (h :: a :: l).getLastD 0 = (a :: l).getLastD 0 by simp [List.getLastD], i2]
        rcases lt_or_gt_of_ne hS0 with hn | hn
        · rw [abs_of_neg hn] at hlt
          rw [sign_neg hn, sign_neg (by linarith [le_abs_self h])]
        · rw [abs_of_pos hn] at hlt
          rw [sign_pos hn, sign_pos (by linarith [neg_abs_le h])]
      · rw [List.map_cons, List.sum_cons, List.length_cons, pow_succ]
        have h1 : (1 : ℝ) ≤ 2 ^ (a :: l).length := one_le_pow₀ (by norm_num)
        nlinarith

omit [Prec_gt_0 p] in
theorem expSign_eq {l : List ℝ} (hl : IsExp p l) : expSign l = (SignType.sign l.sum : ℝ) := by
  unfold expSign
  rw [(isExp_sum p l hl).2.1]

/-- twice an expansion -/
theorem isExp_two (l : List ℝ) (hl : IsExp p l) :
    IsExp p (l.map fun x => RN p (x * 2)) ∧ (l.map fun x => RN p (x * 2)).sum = 2 * l.sum := by
  have hF : ∀ {x}, F p x → RN p (x * 2) = 2 * x := fun {x} hx => by
    have := F_zpow_mul p 1 hx
    rw [zpow_one] at this
    rw [mul_comm, RN_of_F p this]
  induction l with
  | nil => simp [IsExp]
  | cons h l ih =>
    obtain ⟨hFh, hh0, ⟨G, hG, hGl⟩, hl⟩ := hl
    obtain ⟨i1, i2⟩ := ih hl
    have hFl : ∀ l : List ℝ, IsExp p l → ∀ x ∈ l, F p x := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro ha x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha.1
        · exact ih ha.2.2.2 x hx
    have hFh2 := F_zpow_mul p 1 hFh
    rw [zpow_one] at hFh2
    simp only [List.map_cons, List.sum_cons, hF hFh]
    refine ⟨⟨hFh2, mul_ne_zero two_ne_zero hh0, ⟨G + 1, ?_, ?_⟩, i1⟩, by rw [i2]; ring⟩
    · rw [abs_mul, abs_two, half_zpow, zpow_add_one₀ two_ne_zero]
      rw [half_zpow] at hG
      linarith
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [hF (hFl l hl y hy)]
      obtain ⟨k, hk⟩ := hGl y hy
      exact ⟨k, by rw [hk, zpow_add_one₀ two_ne_zero]; ring⟩

/-- the parts summed in binary64 -/
theorem expApprox_err (l : List ℝ) : ∀ s : ℝ,
    |l.foldl (fun s x => RN p (s + x)) s - (s + l.sum)| ≤
      ((1 + u p) ^ l.length - 1) * (|s| + (l.map (|·|)).sum) := by
  have hu := u_pos p
  induction l with
  | nil => simp
  | cons h l ih =>
    intro s
    have h1 := ih (RN p (s + h))
    obtain ⟨r1, r2⟩ := RN_le_of_le p (abs_add_le s h)
    rw [List.foldl_cons, List.sum_cons, List.map_cons, List.sum_cons, List.length_cons, pow_succ]
    have hg : 1 ≤ (1 + u p) ^ l.length := one_le_pow₀ (by linarith)
    have hA : 0 ≤ (l.map (|·|)).sum := List.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg y
    have hs := abs_nonneg s
    have hh := abs_nonneg h
    set A := (l.map (|·|)).sum
    set g := (1 + u p) ^ l.length
    calc _ = |(l.foldl (fun s x => RN p (s + x)) (RN p (s + h)) - (RN p (s + h) + l.sum)) +
            (RN p (s + h) - (s + h))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (g - 1) * ((1 + u p) * (|s| + |h|) + A) + u p * (|s| + |h|) := by
          refine add_le_add (h1.trans ?_) r1
          have : 0 ≤ g - 1 := by linarith
          gcongr
      _ ≤ _ := by
          have : 0 ≤ g * u p * A := by positivity
          nlinarith

theorem F_expApprox (l : List ℝ) : F p (expApprox p l) := by
  unfold expApprox
  have h : ∀ s : ℝ, F p s → F p (l.foldl (fun s x => RN p (s + x)) s) := by
    induction l with
    | nil => exact fun s hs => hs
    | cons a l ih => exact fun s _ => ih _ (F_RN p _)
  exact h 0 (F_zero p)

end ExpansionBounds
