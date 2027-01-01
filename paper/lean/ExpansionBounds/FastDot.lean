import ExpansionBounds.AccDWPlusDW
import ExpansionBounds.Recip
import ExpansionBounds.RunLoop

/-!
# The fast double-double dot product, step for step

`dd_dot` with `fast` (`dot_on` of `src/dot.rs`, `DDotAcc` of `src/dv.rs`) puts element `i` of its vectors, padded
with zeros to a multiple of 8, in lane `i mod 8`. A lane adds its products to a run `(s, e)`: the leading products by
`TwoSum` into `s`, the rest in binary64 into `e` (`dotStep`). Every 8 steps the run's `TwoSum(s, e)` goes to the
lane's total `(s, e_h, e_ℓ)` by three TwoSums whose last errors go to `e_ℓ` (`dotFold`). At the end each total is
rounded to a double word (`dotFinish`), and AccurateDWPlusDW adds the 8 lanes in order (`dotSum`).

This file has the definitions, a lane as runs of up to 8 steps (`dotLane_eq`), and the bounds of a run
(`dotRun_bounds`).
-/

namespace ExpansionBounds

variable (p : ℤ)

/-- what `DDotAcc::add_prod` keeps of `xy` besides `RN(x_h y_h)`: `RN(x_ℓ y_h + RN(x_h y_ℓ + e))`, two fused
multiply-adds, with `e` the error of `TwoProd(x_h, y_h)` -/
noncomputable def dotC (x y : ℝ × ℝ) : ℝ := RN p (x.2 * y.1 + RN p (x.1 * y.2 + (twoProd p x.1 y.1).2))

/-- `DDotAcc::add_prod`: the run `a = (s, e)` plus `xy` -/
noncomputable def dotStep (a x y : ℝ × ℝ) : ℝ × ℝ :=
  let st := twoSum p a.1 (twoProd p x.1 y.1).1
  (st.1, RN p (a.2 + RN p (st.2 + dotC p x y)))

/-- `DotTotal::add`: the total `t = (s, e_h, e_ℓ)` plus the pair `v` -/
noncomputable def dotFold (t : ℝ × ℝ × ℝ) (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let st := twoSum p t.1 v.1
  let a := twoSum p t.2.1 st.2
  let b := twoSum p a.1 v.2
  (st.1, b.1, RN p (t.2.2 + RN p (a.2 + b.2)))

/-- `DotTotal::finish`: the total `t = (s, e_h, e_ℓ)` as a double word -/
noncomputable def dotFinish (t : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let h := twoSum p t.1 t.2.1
  twoSum p h.1 (RN p (h.2 + t.2.2))

/-- a lane of `dot_on` of `m` steps on `x` and `y`: the loop, whose run goes to the total as `TwoSum(s, e)`
(`DDotAcc::finish`), and the total's `dotFinish` -/
noncomputable def dotLane (x y : ℕ → ℝ × ℝ) (m : ℕ) : ℝ × ℝ :=
  let fold := fun (t : ℝ × ℝ × ℝ) (a : ℝ × ℝ) => dotFold p t (twoSum p a.1 a.2)
  let st := runLoop 8 fold (fun k a => dotStep p a (x k) (y k)) 0 0 m
  dotFinish p (fold st.1 st.2)

/-- the double words `z 0, ..., z (j - 1)` added to zero in order by AccurateDWPlusDW -/
noncomputable def dotSum (z : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => 0
  | j + 1 => accDWPlusDW p (dotSum z j) (z j)

/-- element `i` of a vector of `n` pairs, zero past its end -/
noncomputable def dotPad (n : ℕ) (x : ℕ → ℝ × ℝ) (i : ℕ) : ℝ × ℝ := if i < n then x i else 0

/-- `dd_dot` with `fast` on two vectors of `n` pairs: lane `j` holds the elements `8k + j`, `k < ⌈n/8⌉` -/
noncomputable def fastDot (n : ℕ) (x y : ℕ → ℝ × ℝ) : ℝ × ℝ :=
  dotSum p (fun j => dotLane p (fun k => dotPad n x (8 * k + j)) (fun k => dotPad n y (8 * k + j)) ((n + 7) / 8)) 8

/-! ### The loop as runs -/

/-- a run of `k` steps from zero -/
noncomputable def dotRun (x y : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => 0
  | k + 1 => dotStep p (dotRun x y k) (x k) (y k)

/-- the pairs `v 0, ..., v (r - 1)` folded into a zero total -/
noncomputable def dotFolds (v : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => 0
  | r + 1 => dotFold p (dotFolds v r) (v r)

/-- run `i` of a lane, of `k` steps, as the pair that goes to the total -/
noncomputable def dotRunV (x y : ℕ → ℝ × ℝ) (k i : ℕ) : ℝ × ℝ :=
  let a := dotRun p (fun l => x (8 * i + l)) (fun l => y (8 * i + l)) k
  twoSum p a.1 a.2

/-- a lane of `8r + j` steps, `1 ≤ j ≤ 8`: `r + 1` runs folded, the last of `j` steps -/
theorem dotLane_eq (x y : ℕ → ℝ × ℝ) (r j : ℕ) (h1 : 1 ≤ j) (h8 : j ≤ 8) : dotLane p x y (8 * r + j) =
    dotFinish p (dotFolds p (fun i => dotRunV p x y (if i < r then 8 else j) i) (r + 1)) := by
  have hrun : ∀ i l, runFrom (fun k a => dotStep p a (x k) (y k)) 0 i l =
      dotRun p (fun l => x (i + l)) (fun l => y (i + l)) l := by
    intro i l
    induction l with
    | zero => rfl
    | succ l ih => rw [runFrom, dotRun, ih]
  have hfold : ∀ (v : ℕ → ℝ × ℝ) k, foldRuns (fun (t : ℝ × ℝ × ℝ) (a : ℝ × ℝ) => dotFold p t (twoSum p a.1 a.2)) 0 v k =
      dotFolds p (fun i => twoSum p (v i).1 (v i).2) k := by
    intro v k
    induction k with
    | zero => rfl
    | succ k ih => rw [foldRuns, dotFolds, ih]
  have h := runLoop_last 8 (fun (t : ℝ × ℝ × ℝ) (a : ℝ × ℝ) => dotFold p t (twoSum p a.1 a.2))
    (fun k a => dotStep p a (x k) (y k)) 0 0 r j h1 h8
  rw [hfold] at h
  simp only [hrun] at h
  exact congrArg (dotFinish p) h

/-! ### One step -/

variable [Prec_gt_0 p]

/-- `RN(z)` is within `u B` of `z` and at most `(1 + u)B` for `|z| ≤ B` -/
theorem RN_le_of_le {z B : ℝ} (h : |z| ≤ B) : |RN p z - z| ≤ u p * B ∧ |RN p z| ≤ (1 + u p) * B := by
  have hu := u_pos p
  exact ⟨((abs_RN_sub_le_us p z).trans (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _))).trans
      (mul_le_mul_of_nonneg_left h hu.le), (abs_RN_le p z).trans (mul_le_mul_of_nonneg_left h (by linarith))⟩

/-- the TwoSum of two floats of sum at most `B`: exact, the sum at most `(1 + u)B` and the error at most `uB` -/
theorem twoSum_le_of_le (hp : 1 < p) {a b B : ℝ} (ha : F p a) (hb : F p b) (h : |a + b| ≤ B) :
    (twoSum p a b).1 + (twoSum p a b).2 = a + b ∧ |(twoSum p a b).1| ≤ (1 + u p) * B ∧
      |(twoSum p a b).2| ≤ u p * B := by
  obtain ⟨h1, h2⟩ := RN_le_of_le p h
  have hs := twoSum_add p hp ha hb
  refine ⟨hs, h2, ?_⟩
  rwa [show (twoSum p a b).2 = -(RN p (a + b) - (a + b)) by
    have : (twoSum p a b).1 = RN p (a + b) := rfl
    linarith, abs_neg]

/-- two floats with `|x_ℓ| ≤ u|x_h|`: what the bounds ask of an element -/
def FPair (x : ℝ × ℝ) : Prop := F p x.1 ∧ F p x.2 ∧ |x.2| ≤ u p * |x.1|

theorem DW.fpair {x : ℝ × ℝ} (hx : DW p x) : FPair p x := ⟨hx.1, hx.2.1, dw_lo_le_u p hx.2.2⟩

/-- the product of a step: `RN(x_h y_h) + c` within `6u²|x_h y_h|` of `xy`, and `|c| ≤ 3u(1 + u)²|x_h y_h|` -/
theorem dotProd_err {x y : ℝ × ℝ} (hx : FPair p x) (hy : FPair p y) :
    |(twoProd p x.1 y.1).1 + dotC p x y - dwVal x * dwVal y| ≤ 6 * u p ^ 2 * |x.1 * y.1| ∧
      |dotC p x y| ≤ 3 * u p * (1 + u p) ^ 2 * |x.1 * y.1| := by
  have hu := u_pos p
  have hs0 : 0 ≤ us p := by unfold us; positivity
  have hsu := us_le_u p
  have hsu1 : us p * (1 + u p) = u p := by unfold us; field_simp
  have hs1 : us p * (1 + us p) ≤ u p := by nlinarith
  obtain ⟨hsum, he, -⟩ := facts_c p hx.1 hy.1
  have hxl := hx.2.2
  have hyl := hy.2.2
  unfold dotC
  obtain ⟨xh, xl⟩ := x
  obtain ⟨yh, yl⟩ := y
  simp only [dwVal] at *
  set e := (twoProd p xh yh).2
  set q := (twoProd p xh yh).1
  set P := |xh * yh| with hP
  have hP0 : 0 ≤ P := abs_nonneg _
  have h1 : |xh * yl| ≤ u p * P := by
    rw [hP, abs_mul, abs_mul]
    nlinarith [abs_nonneg xh]
  have h2 : |xl * yh| ≤ u p * P := by
    rw [hP, abs_mul, abs_mul]
    nlinarith [abs_nonneg yh]
  have h3 : |xl * yl| ≤ u p ^ 2 * P := by
    rw [hP, abs_mul, abs_mul]
    calc |xl| * |yl| ≤ (u p * |xh|) * (u p * |yh|) := mul_le_mul hxl hyl (abs_nonneg _) (by positivity)
      _ = u p ^ 2 * (|xh| * |yh|) := by ring
  -- the first multiply-add
  have hA : |xh * yl + e| ≤ (u p + us p) * P := (abs_add_le _ _).trans (by linarith)
  have hA1 := (abs_RN_sub_le_us p (xh * yl + e)).trans (mul_le_mul_of_nonneg_left hA hs0)
  set t := RN p (xh * yl + e)
  have ht : |t| ≤ (1 + us p) * ((u p + us p) * P) := by
    calc |t| = |(t - (xh * yl + e)) + (xh * yl + e)| := by ring_nf
      _ ≤ |t - (xh * yl + e)| + |xh * yl + e| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- the second
  have hB : |xl * yh + t| ≤ u p * P + (1 + us p) * ((u p + us p) * P) := (abs_add_le _ _).trans (by linarith)
  have hB1 := (abs_RN_sub_le_us p (xl * yh + t)).trans (mul_le_mul_of_nonneg_left hB hs0)
  have hB2 := (RN_le_of_le p hB).2
  set c := RN p (xl * yh + t)
  constructor
  · have e1 : q + c - (xh + xl) * (yh + yl) = (c - (xl * yh + t)) + (t - (xh * yl + e)) + -(xl * yl) := by
      linear_combination hsum
    have b1 : us p * ((u p + us p) * P) ≤ 2 * u p ^ 2 * P := by
      have : us p * (u p + us p) ≤ 2 * u p ^ 2 := by nlinarith
      nlinarith
    have b2 : us p * (u p * P + (1 + us p) * ((u p + us p) * P)) ≤ 3 * u p ^ 2 * P := by
      have : us p * u p + us p * (1 + us p) * (u p + us p) ≤ 3 * u p ^ 2 := by
        have := mul_le_mul_of_nonneg_right hs1 (by linarith : 0 ≤ u p + us p)
        nlinarith
      nlinarith
    rw [e1]
    calc _ ≤ |c - (xl * yh + t)| + |t - (xh * yl + e)| + |-(xl * yl)| := abs_add_three _ _ _
      _ ≤ 3 * u p ^ 2 * P + 2 * u p ^ 2 * P + u p ^ 2 * P := by rw [abs_neg]; linarith
      _ = _ := by ring
  · refine hB2.trans ?_
    have : u p + (1 + us p) * (u p + us p) ≤ 3 * u p * (1 + u p) := by
      have := mul_le_mul (by linarith : 1 + us p ≤ 1 + u p) (by linarith : u p + us p ≤ 2 * u p) (by linarith)
        (by linarith)
      nlinarith
    calc _ = (1 + u p) * (u p + (1 + us p) * (u p + us p)) * P := by ring
      _ ≤ (1 + u p) * (3 * u p * (1 + u p)) * P := by gcongr
      _ = _ := by ring

/-! ### A run -/

/-- the constant of a run of `R` steps: 6 for one step, `(R + 2)(R + 5)/2` for more -/
noncomputable def dotRunC (R : ℕ) : ℝ := if R ≤ 1 then 6 else (R + 2) * (R + 5) / 2

omit [Prec_gt_0 p] in
theorem dotRunC_le (R : ℕ) (h : 1 ≤ R) : dotRunC R ≤ (R + 2) * (R + 5) / 2 := by
  have : (1 : ℝ) ≤ R := by exact_mod_cast h
  unfold dotRunC
  split_ifs
  · nlinarith
  · exact le_rfl

/-- a run of `R ≥ 1` steps on products of sum `X`, `Q` the sum of their `|x_h y_h|`: the bounds of `s` and `e`, and
`s + e` within `dotRunC(R) u²(1 + u)^{R+3} Q` of `X` -/
theorem dotRun_bounds (hp : 1 < p) (x y : ℕ → ℝ × ℝ) (R : ℕ) (hR : 1 ≤ R) (hx : ∀ k < R, FPair p (x k))
    (hy : ∀ k < R, FPair p (y k)) :
    F p (dotRun p x y R).1 ∧ F p (dotRun p x y R).2 ∧
      |(dotRun p x y R).1| ≤ (1 + u p) ^ R * ∑ k ∈ Finset.range R, |(x k).1 * (y k).1| ∧
      |(dotRun p x y R).2| ≤ u p * (1 + u p) ^ (R + 3) * ((R + 2) * ∑ k ∈ Finset.range R, |(x k).1 * (y k).1|) ∧
      |dwVal (dotRun p x y R) - ∑ k ∈ Finset.range R, dwVal (x k) * dwVal (y k)| ≤
        u p ^ 2 * (1 + u p) ^ (R + 3) * (dotRunC R * ∑ k ∈ Finset.range R, |(x k).1 * (y k).1|) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  induction R, hR using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := dotProd_err p (hx 0 (by norm_num)) (hy 0 (by norm_num))
    have hq := (facts_c p (hx 0 (by norm_num)).1 (hy 0 (by norm_num)).1).2.2
    have hFq : F p (twoProd p (x 0).1 (y 0).1).1 := F_RN p _
    have hFc : F p (dotC p (x 0) (y 0)) := F_RN p _
    have e : dotRun p x y 1 = ((twoProd p (x 0).1 (y 0).1).1, dotC p (x 0) (y 0)) := by
      simp [dotRun, dotStep, twoSum_zero_left p hp hFq, RN_of_F p hFc]
    have hc : dotRunC 1 = 6 := by simp [dotRunC]
    rw [e, hc]
    simp only [Finset.sum_range_one, dwVal]
    set P := |(x 0).1 * (y 0).1|
    have hP0 : 0 ≤ P := abs_nonneg _
    have g4 : (1 : ℝ) ≤ (1 + u p) ^ 4 := one_le_pow₀ hg
    have g24 : (1 + u p) ^ 2 ≤ (1 + u p) ^ 4 := pow_le_pow_right₀ hg (by norm_num)
    refine ⟨hFq, hFc, by simpa using hq, h2.trans ?_, h1.trans ?_⟩
    · calc 3 * u p * (1 + u p) ^ 2 * P ≤ 3 * u p * (1 + u p) ^ 4 * P := by gcongr
        _ = _ := by push_cast; ring
    · calc 6 * u p ^ 2 * P = u p ^ 2 * 1 * (6 * P) := by ring
        _ ≤ u p ^ 2 * (1 + u p) ^ 4 * (6 * P) := by gcongr
        _ = _ := by norm_num
  | succ k hk ih =>
    obtain ⟨hF1, hF2, hs, he, hD⟩ := ih (fun i hi => hx i (by omega)) fun i hi => hy i (by omega)
    obtain ⟨h1, h2⟩ := dotProd_err p (hx k (by omega)) (hy k (by omega))
    have hq := (facts_c p (hx k (by omega)).1 (hy k (by omega)).1).2.2
    have hFq : F p (twoProd p (x k).1 (y k).1).1 := F_RN p _
    have hC := dotRunC_le k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hC1 : dotRunC (k + 1) = (k + 3) * (k + 6) / 2 := by
      unfold dotRunC
      rw [ite_eq_right (by omega)]
      push_cast
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hC1]
    simp only [dotRun, dotStep]
    set a := dotRun p x y k
    set q := (twoProd p (x k).1 (y k).1).1
    set c := dotC p (x k) (y k)
    set P := |(x k).1 * (y k).1|
    set Q := ∑ i ∈ Finset.range k, |(x i).1 * (y i).1|
    set X := ∑ i ∈ Finset.range k, dwVal (x i) * dwVal (y i)
    have hP0 : 0 ≤ P := abs_nonneg _
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
    clear_value a q c P Q X
    have hg1k : (1 + u p) ≤ (1 + u p) ^ k := by
      calc (1 + u p) = (1 + u p) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hg hk
    have hgk : (1 + u p) ^ k ≤ (1 + u p) ^ (k + 2) := pow_le_pow_right₀ hg (by omega)
    have hg2 : (1 + u p) ^ 2 ≤ (1 + u p) ^ (k + 2) := pow_le_pow_right₀ hg (by omega)
    have hg0 : 0 < (1 + u p) ^ (k + 2) := by positivity
    have hg3 : (1 + u p) ^ (k + 3) = (1 + u p) * (1 + u p) ^ (k + 2) := by ring
    have hg4 : (1 + u p) ^ (k + 1 + 3) = (1 + u p) * (1 + u p) ^ (k + 3) := by ring
    -- the sum of the leading parts
    have b1 : |a.1 + q| ≤ (1 + u p) ^ k * (Q + P) := by
      calc |a.1 + q| ≤ |a.1| + |q| := abs_add_le _ _
        _ ≤ (1 + u p) ^ k * Q + (1 + u p) ^ k * P :=
            add_le_add hs (hq.trans (mul_le_mul_of_nonneg_right hg1k hP0))
        _ = _ := by ring
    obtain ⟨s1, s2, s3⟩ := twoSum_le_of_le p hp hF1 hFq b1
    set s := (twoSum p a.1 q).1
    set t := (twoSum p a.1 q).2
    -- the sum of the two error terms
    have b2 : |t + c| ≤ u p * (1 + u p) ^ (k + 2) * (Q + 4 * P) := by
      calc |t + c| ≤ |t| + |c| := abs_add_le _ _
        _ ≤ u p * ((1 + u p) ^ (k + 2) * (Q + P)) + 3 * u p * (1 + u p) ^ (k + 2) * P :=
            add_le_add (s3.trans (by gcongr)) (h2.trans (by gcongr))
        _ = _ := by ring
    obtain ⟨r1, r2⟩ := RN_le_of_le p b2
    set w := RN p (t + c)
    -- its sum into `e`
    have b3 : |a.2 + w| ≤ u p * (1 + u p) ^ (k + 3) * ((k + 3) * (Q + P)) := by
      calc |a.2 + w| ≤ |a.2| + |w| := abs_add_le _ _
        _ ≤ u p * (1 + u p) ^ (k + 3) * ((k + 2) * Q) + (1 + u p) * (u p * (1 + u p) ^ (k + 2) * (Q + 4 * P)) :=
            add_le_add he r2
        _ = u p * (1 + u p) ^ (k + 3) * ((k + 3) * Q + 4 * P) := by rw [hg3]; ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith
    obtain ⟨r3, r4⟩ := RN_le_of_le p b3
    set e := RN p (a.2 + w)
    refine ⟨F_RN p _, F_RN p _, ?_, ?_, ?_⟩
    · calc |s| ≤ _ := s2
        _ = _ := by ring
    · calc |e| ≤ _ := r4
        _ = _ := by rw [hg4]; push_cast; ring
    · have e1 : dwVal (s, e) - (X + dwVal (x k) * dwVal (y k)) =
          (dwVal a - X) + (e - (a.2 + w)) + ((w - (t + c)) + (q + c - dwVal (x k) * dwVal (y k))) := by
        simp only [dwVal]
        linear_combination s1
      have g23 : (1 + u p) ^ (k + 2) ≤ (1 + u p) ^ (k + 3) := pow_le_pow_right₀ hg (by omega)
      have g03 : 1 ≤ (1 + u p) ^ (k + 3) := one_le_pow₀ hg
      have g34 : (1 + u p) ^ (k + 3) ≤ (1 + u p) ^ (k + 1 + 3) := pow_le_pow_right₀ hg (by omega)
      have hCQ : dotRunC k * Q ≤ (k + 2) * (k + 5) / 2 * Q := mul_le_mul_of_nonneg_right hC hQ0
      have hfin : (k + 2) * (k + 5) / 2 * Q + (k + 3) * (Q + P) + ((Q + 4 * P) + 6 * P) ≤
          (k + 3) * (k + 6) / 2 * (Q + P) := by
        have : 0 ≤ ((k : ℝ) - 1) * (k + 8) * P := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hP0
        linarith
      rw [e1]
      calc _ ≤ |dwVal a - X| + |e - (a.2 + w)| + |(w - (t + c)) + (q + c - dwVal (x k) * dwVal (y k))| :=
            abs_add_three _ _ _
        _ ≤ |dwVal a - X| + |e - (a.2 + w)| + (|w - (t + c)| + |q + c - dwVal (x k) * dwVal (y k)|) := by
            gcongr
            exact abs_add_le _ _
        _ ≤ u p ^ 2 * (1 + u p) ^ (k + 3) * (dotRunC k * Q) +
              u p * (u p * (1 + u p) ^ (k + 3) * ((k + 3) * (Q + P))) +
              (u p * (u p * (1 + u p) ^ (k + 2) * (Q + 4 * P)) + 6 * u p ^ 2 * P) := by gcongr
        _ ≤ u p ^ 2 * (1 + u p) ^ (k + 3) * ((k + 2) * (k + 5) / 2 * Q) +
              u p * (u p * (1 + u p) ^ (k + 3) * ((k + 3) * (Q + P))) +
              (u p * (u p * (1 + u p) ^ (k + 3) * (Q + 4 * P)) + 6 * u p ^ 2 * (1 + u p) ^ (k + 3) * P) := by
            have : 6 * u p ^ 2 * P ≤ 6 * u p ^ 2 * (1 + u p) ^ (k + 3) * P := by
              calc 6 * u p ^ 2 * P = 6 * u p ^ 2 * 1 * P := by ring
                _ ≤ _ := by gcongr
            gcongr
        _ = u p ^ 2 * (1 + u p) ^ (k + 3) *
              ((k + 2) * (k + 5) / 2 * Q + (k + 3) * (Q + P) + ((Q + 4 * P) + 6 * P)) := by ring
        _ ≤ u p ^ 2 * (1 + u p) ^ (k + 1 + 3) * ((k + 3) * (k + 6) / 2 * (Q + P)) := by
            refine mul_le_mul ?_ hfin (by positivity) (by positivity)
            gcongr

end ExpansionBounds
