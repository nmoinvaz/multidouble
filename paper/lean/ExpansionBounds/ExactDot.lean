import ExpansionBounds.FastDot

/-!
# The default double-double dot product, its sums step for step

`dd_dot`, `dd_matvec` and `dd_matmul` without `fast` sum the products on levels and round once (`ExactDot`,
`ExactRows` and `exact_lanes` of `src/dot.rs`). A step (`exStep`) forms `xy` as `RN(x_h y_h)`, the three terms of
size `u`, and the rest in binary64, and adds them to a run `(s, m, ℓ)` by TwoSums whose errors go one level down.
Every 32 steps the run goes to a total of four floats the same way (`exFold`), and `exact_lanes` adds the 8 totals by
the same sums (`exAdd`). Only the last level of each rounds.

This file has the definitions and the bounds of a step (`exStep_bounds`), a run (`exRun_bounds`), and of one addition
to a total (`exAdd_bounds`).
-/

namespace ExpansionBounds

open Finset

variable (p : ℤ)

/-- `exact_step`: the run `a = (s, m, ℓ)` plus `xy` -/
noncomputable def exStep (a : ℝ × ℝ × ℝ) (x y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let q1 := twoProd p x.1 y.1
  let q2 := twoProd p x.1 y.2
  let q3 := twoProd p x.2 y.1
  let r := RN p (x.2 * y.2 + RN p (q2.2 + q3.2))
  let s := twoSum p a.1 q1.1
  let m1 := twoSum p a.2.1 s.2
  let m2 := twoSum p m1.1 q1.2
  let m3 := twoSum p m2.1 q2.1
  let m4 := twoSum p m3.1 q3.1
  (s.1, m4.1, RN p (a.2.2 + RN p (RN p (RN p (m1.2 + m2.2) + RN p (m3.2 + m4.2)) + r)))

/-- `ExactTotal::add`: the total `t = (t_0, t_1, t_2, t_3)` plus the run `v = (s, m, ℓ)` -/
noncomputable def exFold (t : ℝ × ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let a := twoSum p t.1 v.1
  let b := twoSum p t.2.1 a.2
  let c := twoSum p b.1 v.2.1
  let d := twoSum p t.2.2.1 b.2
  let e := twoSum p d.1 c.2
  let f := twoSum p e.1 v.2.2
  (a.1, c.1, f.1, RN p (t.2.2.2 + RN p (RN p (d.2 + e.2) + f.2)))

/-- a step of `exact_lanes`: the total `t` plus a lane's total `v`, both `(t_0, t_1, t_2, t_3)` -/
noncomputable def exAdd (t v : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let a := twoSum p t.1 v.1
  let b := twoSum p t.2.1 a.2
  let c := twoSum p b.1 v.2.1
  let d := twoSum p t.2.2.1 b.2
  let e := twoSum p d.1 c.2
  let f := twoSum p e.1 v.2.2.1
  (a.1, c.1, f.1, RN p (t.2.2.2 + RN p (RN p (RN p (d.2 + e.2) + f.2) + v.2.2.2)))

/-- a lane's total after `m` steps on `x` and `y` -/
noncomputable def exLane (x y : ℕ → ℝ × ℝ) (m : ℕ) : ℝ × ℝ × ℝ × ℝ :=
  let st := runLoop 32 (exFold p) (fun k a => exStep p a (x k) (y k)) 0 0 m
  exFold p st.1 st.2

/-- `exact_lanes` on the first `j` lanes' totals -/
noncomputable def exLanes (z : ℕ → ℝ × ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => 0
  | j + 1 => exAdd p (exLanes z j) (z j)

/-- the total of `ExactDot` on two vectors of `n` pairs, before its rounding: lane `j` holds the elements `8k + j` -/
noncomputable def exDotTotal (n : ℕ) (x y : ℕ → ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  exLanes p (fun j => exLane p (fun k => dotPad n x (8 * k + j)) (fun k => dotPad n y (8 * k + j)) ((n + 7) / 8)) 8

/-- the sum of a run's three floats -/
def sum3 (a : ℝ × ℝ × ℝ) : ℝ := a.1 + a.2.1 + a.2.2

/-- the sum of a total's four floats -/
def sum4 (t : ℝ × ℝ × ℝ × ℝ) : ℝ := t.1 + t.2.1 + t.2.2.1 + t.2.2.2

variable [Prec_gt_0 p]

theorem exFold_eq (t : ℝ × ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) : exFold p t v = exAdd p t (v.1, v.2.1, v.2.2, 0) := by
  simp only [exFold, exAdd, add_zero, RN_of_F p (F_RN p _)]

/-! ### A step of a run -/

/-- `TwoProd` of two floats with `|ab| ≤ B` -/
theorem twoProd_le_of_le {a b B : ℝ} (ha : F p a) (hb : F p b) (h : |a * b| ≤ B) :
    (twoProd p a b).1 + (twoProd p a b).2 = a * b ∧ |(twoProd p a b).1| ≤ (1 + u p) * B ∧
      |(twoProd p a b).2| ≤ u p * B := by
  have hu := u_pos p
  obtain ⟨h1, h2, h3⟩ := facts_c p ha hb
  exact ⟨h1, h3.trans (mul_le_mul_of_nonneg_left h (by linarith)),
    (h2.trans (mul_le_mul_of_nonneg_right (us_le_u p) (abs_nonneg _))).trans (mul_le_mul_of_nonneg_left h hu.le)⟩

/-- `exact_step` on a run with `|s| ≤ A`, `|m| ≤ uB` and `|ℓ| ≤ u²C`, with `q = |x_h y_h|`: the new run's parts, and
the loss of the step's roundings -/
theorem exStep_bounds (hp : 1 < p) {a : ℝ × ℝ × ℝ} {x y : ℝ × ℝ} (ha : F p a.1 ∧ F p a.2.1 ∧ F p a.2.2)
    (hx : FPair p x) (hy : FPair p y) {A B C : ℝ} (hA : |a.1| ≤ A) (hB : |a.2.1| ≤ u p * B)
    (hC : |a.2.2| ≤ u p ^ 2 * C) :
    (F p (exStep p a x y).1 ∧ F p (exStep p a x y).2.1 ∧ F p (exStep p a x y).2.2) ∧
      |(exStep p a x y).1| ≤ (1 + u p) ^ 8 * (A + |x.1 * y.1|) ∧
      |(exStep p a x y).2.1| ≤ u p * ((1 + u p) ^ 8 * (B + A + 4 * |x.1 * y.1|)) ∧
      |(exStep p a x y).2.2| ≤ u p ^ 2 * ((1 + u p) ^ 8 * (C + 4 * (B + A + 4 * |x.1 * y.1|) + 3 * |x.1 * y.1|)) ∧
      |sum3 (exStep p a x y) - (sum3 a + dwVal x * dwVal y)| ≤ u p ^ 3 * ((1 + u p) ^ 8 *
        (C + 16 * (B + A + 4 * |x.1 * y.1|) + 11 * |x.1 * y.1|)) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨hF1, hF2, hF3⟩ := ha
  obtain ⟨hxh, hxl, hx'⟩ := hx
  obtain ⟨hyh, hyl, hy'⟩ := hy
  have hA0 := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := by
    by_contra h
    have := (abs_nonneg _).trans hB
    nlinarith
  have hC0 : 0 ≤ C := by
    by_contra h
    have := (abs_nonneg _).trans hC
    nlinarith [pow_pos hu 2]
  simp only [exStep, sum3, dwVal]
  set q := |x.1 * y.1| with hq
  have hq0 : 0 ≤ q := abs_nonneg _
  set g := 1 + u p with hgd
  have pw : ∀ k : ℕ, 1 ≤ g ^ k := fun k => one_le_pow₀ hg
  have pm : ∀ {j k : ℕ}, j ≤ k → g ^ j ≤ g ^ k := fun h => pow_le_pow_right₀ hg h
  -- the products
  have b2 : |x.1 * y.2| ≤ u p * q := by
    rw [hq, abs_mul, abs_mul]
    nlinarith [abs_nonneg x.1]
  have b3 : |x.2 * y.1| ≤ u p * q := by
    rw [hq, abs_mul, abs_mul]
    nlinarith [abs_nonneg y.1]
  have b4 : |x.2 * y.2| ≤ u p ^ 2 * q := by
    rw [hq, abs_mul, abs_mul]
    calc |x.2| * |y.2| ≤ (u p * |x.1|) * (u p * |y.1|) := mul_le_mul hx' hy' (abs_nonneg _) (by positivity)
      _ = u p ^ 2 * (|x.1| * |y.1|) := by ring
  obtain ⟨p1, p2, p3⟩ := twoProd_le_of_le p hxh hyh (le_refl q)
  obtain ⟨q1, q2, q3⟩ := twoProd_le_of_le p hxh hyl b2
  obtain ⟨r1, r2, r3⟩ := twoProd_le_of_le p hxl hyh b3
  have hFp : F p (twoProd p x.1 y.1).1 := F_RN p _
  have hFp' : F p (twoProd p x.1 y.1).2 := F_RN p _
  have hFq : F p (twoProd p x.1 y.2).1 := F_RN p _
  have hFr : F p (twoProd p x.2 y.1).1 := F_RN p _
  generalize (twoProd p x.1 y.1).1 = P1 at *
  generalize (twoProd p x.1 y.1).2 = E1 at *
  generalize (twoProd p x.1 y.2).1 = P2 at *
  generalize (twoProd p x.1 y.2).2 = E2 at *
  generalize (twoProd p x.2 y.1).1 = P3 at *
  generalize (twoProd p x.2 y.1).2 = E3 at *
  -- the rest of the product
  have c1 : |E2 + E3| ≤ 2 * u p ^ 2 * q := (abs_add_le _ _).trans (by linarith)
  obtain ⟨v1, v2⟩ := RN_le_of_le p c1
  generalize RN p (E2 + E3) = R1 at *
  have c2 : |x.2 * y.2 + R1| ≤ 3 * u p ^ 2 * (g * q) := by
    calc _ ≤ |x.2 * y.2| + |R1| := abs_add_le _ _
      _ ≤ u p ^ 2 * (g * q) + g * (2 * u p ^ 2 * q) := by
          refine add_le_add (b4.trans ?_) v2
          have : q ≤ g * q := le_mul_of_one_le_left hq0 hg
          gcongr
      _ = _ := by ring
  obtain ⟨v3, v4⟩ := RN_le_of_le p c2
  generalize RN p (x.2 * y.2 + R1) = R at *
  -- the sums of the levels
  set D := B + A + 4 * q with hD
  have hD0 : 0 ≤ D := by positivity
  have d0 : |a.1 + P1| ≤ g * (A + q) := by
    calc _ ≤ |a.1| + |P1| := abs_add_le _ _
      _ ≤ g * A + g * q := add_le_add (hA.trans (le_mul_of_one_le_left hA0 hg)) p2
      _ = _ := by ring
  obtain ⟨s1, s2, s3⟩ := twoSum_le_of_le p hp hF1 hFp d0
  have hFs : F p (twoSum p a.1 P1).1 := F_twoSum_fst p _ _
  have hFt : F p (twoSum p a.1 P1).2 := F_twoSum_snd p _ _
  generalize (twoSum p a.1 P1).1 = S at *
  generalize (twoSum p a.1 P1).2 = t at *
  have d1 : |a.2.1 + t| ≤ u p * (g * (B + A + q)) := by
    calc _ ≤ |a.2.1| + |t| := abs_add_le _ _
      _ ≤ u p * (g * B) + u p * (g * (A + q)) := by
          refine add_le_add (hB.trans ?_) s3
          have : B ≤ g * B := le_mul_of_one_le_left hB0 hg
          gcongr
      _ = _ := by ring
  obtain ⟨t1, t2, t3⟩ := twoSum_le_of_le p hp hF2 hFt d1
  have hFm1 : F p (twoSum p a.2.1 t).1 := F_twoSum_fst p _ _
  generalize (twoSum p a.2.1 t).1 = M1 at *
  generalize (twoSum p a.2.1 t).2 = U1 at *
  have d2 : |M1 + E1| ≤ u p * (g ^ 2 * (B + A + 2 * q)) := by
    calc _ ≤ |M1| + |E1| := abs_add_le _ _
      _ ≤ g * (u p * (g * (B + A + q))) + u p * (g ^ 2 * q) := by
          refine add_le_add t2 (p3.trans ?_)
          have : q ≤ g ^ 2 * q := le_mul_of_one_le_left hq0 (pw 2)
          gcongr
      _ = _ := by ring
  obtain ⟨t4, t5, t6⟩ := twoSum_le_of_le p hp hFm1 hFp' d2
  have hFm2 : F p (twoSum p M1 E1).1 := F_twoSum_fst p _ _
  generalize (twoSum p M1 E1).1 = M2 at *
  generalize (twoSum p M1 E1).2 = U2 at *
  have d3 : |M2 + P2| ≤ u p * (g ^ 3 * (B + A + 3 * q)) := by
    calc _ ≤ |M2| + |P2| := abs_add_le _ _
      _ ≤ g * (u p * (g ^ 2 * (B + A + 2 * q))) + u p * (g ^ 3 * q) := by
          refine add_le_add t5 (q2.trans ?_)
          have : g * q ≤ g ^ 3 * q := by simpa using mul_le_mul_of_nonneg_right (pm (by norm_num : 1 ≤ 3)) hq0
          calc g * (u p * q) = u p * (g * q) := by ring
            _ ≤ _ := by gcongr
      _ = _ := by ring
  obtain ⟨t7, t8, t9⟩ := twoSum_le_of_le p hp hFm2 hFq d3
  have hFm3 : F p (twoSum p M2 P2).1 := F_twoSum_fst p _ _
  generalize (twoSum p M2 P2).1 = M3 at *
  generalize (twoSum p M2 P2).2 = U3 at *
  have d4 : |M3 + P3| ≤ u p * (g ^ 4 * D) := by
    calc _ ≤ |M3| + |P3| := abs_add_le _ _
      _ ≤ g * (u p * (g ^ 3 * (B + A + 3 * q))) + u p * (g ^ 4 * q) := by
          refine add_le_add t8 (r2.trans ?_)
          have : g * q ≤ g ^ 4 * q := by simpa using mul_le_mul_of_nonneg_right (pm (by norm_num : 1 ≤ 4)) hq0
          calc g * (u p * q) = u p * (g * q) := by ring
            _ ≤ _ := by gcongr
      _ = _ := by rw [hD]; ring
  obtain ⟨t10, t11, t12⟩ := twoSum_le_of_le p hp hFm3 hFr d4
  have hFm4 : F p (twoSum p M3 P3).1 := F_twoSum_fst p _ _
  generalize (twoSum p M3 P3).1 = M4 at *
  generalize (twoSum p M3 P3).2 = U4 at *
  have hU : ∀ {z : ℝ} {k : ℕ} {c : ℝ}, k ≤ 4 → c ≤ D → |z| ≤ u p * (u p * (g ^ k * c)) → |z| ≤ u p ^ 2 * (g ^ 4 * D) :=
    fun {z k c} hk hc h => by
      refine h.trans ?_
      calc u p * (u p * (g ^ k * c)) ≤ u p * (u p * (g ^ 4 * D)) := by
            have h1 : g ^ k * c ≤ g ^ 4 * D := (mul_le_mul_of_nonneg_left hc (by positivity)).trans
              (mul_le_mul_of_nonneg_right (pm hk) hD0)
            gcongr
        _ = _ := by ring
  have w1 : |U1| ≤ u p ^ 2 * (g ^ 4 * D) :=
    hU (k := 1) (c := B + A + q) (by norm_num) (by rw [hD]; linarith) (by simpa using t3)
  have w2 : |U2| ≤ u p ^ 2 * (g ^ 4 * D) := hU (by norm_num) (by rw [hD]; linarith) t6
  have w3 : |U3| ≤ u p ^ 2 * (g ^ 4 * D) := hU (by norm_num) (by rw [hD]; linarith) t9
  have w4 : |U4| ≤ u p ^ 2 * (g ^ 4 * D) := hU le_rfl le_rfl t12
  -- the errors of the middle level, rounded into the last
  have e1 : |U1 + U2| ≤ 2 * u p ^ 2 * (g ^ 4 * D) := (abs_add_le _ _).trans (by linarith)
  have e2 : |U3 + U4| ≤ 2 * u p ^ 2 * (g ^ 4 * D) := (abs_add_le _ _).trans (by linarith)
  obtain ⟨x1, x2⟩ := RN_le_of_le p e1
  obtain ⟨x3, x4⟩ := RN_le_of_le p e2
  generalize RN p (U1 + U2) = V1 at *
  generalize RN p (U3 + U4) = V2 at *
  have e3 : |V1 + V2| ≤ 4 * u p ^ 2 * (g ^ 5 * D) := by
    calc _ ≤ |V1| + |V2| := abs_add_le _ _
      _ ≤ g * (2 * u p ^ 2 * (g ^ 4 * D)) + g * (2 * u p ^ 2 * (g ^ 4 * D)) := add_le_add x2 x4
      _ = _ := by ring
  obtain ⟨x5, x6⟩ := RN_le_of_le p e3
  generalize RN p (V1 + V2) = V3 at *
  have e4 : |V3 + R| ≤ u p ^ 2 * (g ^ 6 * (4 * D + 3 * q)) := by
    calc _ ≤ |V3| + |R| := abs_add_le _ _
      _ ≤ g * (4 * u p ^ 2 * (g ^ 5 * D)) + 3 * u p ^ 2 * (g ^ 6 * q) := by
          refine add_le_add x6 (v4.trans ?_)
          have : g ^ 2 * q ≤ g ^ 6 * q := mul_le_mul_of_nonneg_right (pm (by norm_num)) hq0
          calc g * (3 * u p ^ 2 * (g * q)) = 3 * u p ^ 2 * (g ^ 2 * q) := by ring
            _ ≤ _ := by gcongr
      _ = _ := by ring
  obtain ⟨x7, x8⟩ := RN_le_of_le p e4
  generalize RN p (V3 + R) = V4 at *
  have e5 : |a.2.2 + V4| ≤ u p ^ 2 * (g ^ 7 * (C + 4 * D + 3 * q)) := by
    calc _ ≤ |a.2.2| + |V4| := abs_add_le _ _
      _ ≤ u p ^ 2 * (g ^ 7 * C) + g * (u p ^ 2 * (g ^ 6 * (4 * D + 3 * q))) := by
          refine add_le_add (hC.trans ?_) x8
          have : C ≤ g ^ 7 * C := le_mul_of_one_le_left hC0 (pw 7)
          gcongr
      _ = _ := by ring
  obtain ⟨x9, x10⟩ := RN_le_of_le p e5
  have hFe : F p (RN p (a.2.2 + V4)) := F_RN p _
  generalize RN p (a.2.2 + V4) = L at *
  refine ⟨⟨hFs, hFm4, hFe⟩, ?_, ?_, ?_, ?_⟩
  · calc |S| ≤ _ := s2
      _ = g ^ 2 * (A + q) := by ring
      _ ≤ _ := by
          have := pm (by norm_num : 2 ≤ 8)
          gcongr
  · calc |M4| ≤ _ := t11
      _ = u p * (g ^ 5 * D) := by ring
      _ ≤ _ := by
          have := pm (by norm_num : 5 ≤ 8)
          gcongr
  · calc |L| ≤ _ := x10
      _ = _ := by ring
  · have ee : S + M4 + L - (a.1 + a.2.1 + a.2.2 + (x.1 + x.2) * (y.1 + y.2)) =
        (L - (a.2.2 + V4)) + (V4 - (V3 + R)) + (V3 - (V1 + V2)) + ((V1 - (U1 + U2)) + (V2 - (U3 + U4))) +
          ((R - (x.2 * y.2 + R1)) + (R1 - (E2 + E3))) := by
      linear_combination s1 + t1 + t4 + t7 + t10 + p1 + q1 + r1
    have k7 : ∀ {j : ℕ} {z : ℝ}, j ≤ 8 → 0 ≤ z → g ^ j * z ≤ g ^ 8 * z := fun hj hz =>
      mul_le_mul_of_nonneg_right (pm hj) hz
    have y1 : |L - (a.2.2 + V4)| ≤ u p ^ 3 * (g ^ 8 * (C + 4 * D + 3 * q)) := by
      calc _ ≤ _ := x9
        _ = u p ^ 3 * (g ^ 7 * (C + 4 * D + 3 * q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    have y2 : |V4 - (V3 + R)| ≤ u p ^ 3 * (g ^ 8 * (4 * D + 3 * q)) := by
      calc _ ≤ _ := x7
        _ = u p ^ 3 * (g ^ 6 * (4 * D + 3 * q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    have y3 : |V3 - (V1 + V2)| ≤ u p ^ 3 * (g ^ 8 * (4 * D)) := by
      calc _ ≤ _ := x5
        _ = u p ^ 3 * (g ^ 5 * (4 * D)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    have y4 : |V1 - (U1 + U2)| ≤ u p ^ 3 * (g ^ 8 * (2 * D)) := by
      calc _ ≤ _ := x1
        _ = u p ^ 3 * (g ^ 4 * (2 * D)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    have y5 : |V2 - (U3 + U4)| ≤ u p ^ 3 * (g ^ 8 * (2 * D)) := by
      calc _ ≤ _ := x3
        _ = u p ^ 3 * (g ^ 4 * (2 * D)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    have y6 : |R - (x.2 * y.2 + R1)| ≤ u p ^ 3 * (g ^ 8 * (3 * q)) := by
      calc _ ≤ _ := v3
        _ = u p ^ 3 * (g ^ 1 * (3 * q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    have y7 : |R1 - (E2 + E3)| ≤ u p ^ 3 * (g ^ 8 * (2 * q)) := by
      calc _ ≤ _ := v1
        _ = u p ^ 3 * (g ^ 0 * (2 * q)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (k7 (by norm_num) (by positivity)) (by positivity)
    rw [ee]
    have z1 := abs_add_le (V1 - (U1 + U2)) (V2 - (U3 + U4))
    have z2 := abs_add_le (R - (x.2 * y.2 + R1)) (R1 - (E2 + E3))
    have z3 := abs_add_three (L - (a.2.2 + V4)) (V4 - (V3 + R)) (V3 - (V1 + V2))
    have z4 := abs_add_three ((L - (a.2.2 + V4)) + (V4 - (V3 + R)) + (V3 - (V1 + V2)))
      ((V1 - (U1 + U2)) + (V2 - (U3 + U4))) ((R - (x.2 * y.2 + R1)) + (R1 - (E2 + E3)))
    calc _ ≤ u p ^ 3 * (g ^ 8 * (C + 4 * D + 3 * q)) + u p ^ 3 * (g ^ 8 * (4 * D + 3 * q)) +
          u p ^ 3 * (g ^ 8 * (4 * D)) + (u p ^ 3 * (g ^ 8 * (2 * D)) + u p ^ 3 * (g ^ 8 * (2 * D))) +
          (u p ^ 3 * (g ^ 8 * (3 * q)) + u p ^ 3 * (g ^ 8 * (2 * q))) := by linarith
      _ = _ := by ring

/-! ### An addition to a total -/

/-- one addition to a total with `|t_i| ≤ u^i A_i` of four floats with `|v_i| ≤ u^i B_i`: the new total's parts, with
`C_1 = A_0 + B_0 + A_1 + B_1`, `C_2 = A_2 + B_2 + 2C_1` and `C_3 = A_3 + B_3 + 3C_2`, and the loss of its roundings -/
theorem exAdd_bounds (hp : 1 < p) {t v : ℝ × ℝ × ℝ × ℝ}
    (ht : F p t.1 ∧ F p t.2.1 ∧ F p t.2.2.1 ∧ F p t.2.2.2) (hv : F p v.1 ∧ F p v.2.1 ∧ F p v.2.2.1)
    {A0 A1 A2 A3 B0 B1 B2 B3 : ℝ} (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hB0 : 0 ≤ B0)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (a0 : |t.1| ≤ A0) (a1 : |t.2.1| ≤ u p * A1)
    (a2 : |t.2.2.1| ≤ u p ^ 2 * A2) (a3 : |t.2.2.2| ≤ u p ^ 3 * A3) (b0 : |v.1| ≤ B0) (b1 : |v.2.1| ≤ u p * B1)
    (b2 : |v.2.2.1| ≤ u p ^ 2 * B2) (b3 : |v.2.2.2| ≤ u p ^ 3 * B3) :
    (F p (exAdd p t v).1 ∧ F p (exAdd p t v).2.1 ∧ F p (exAdd p t v).2.2.1 ∧ F p (exAdd p t v).2.2.2) ∧
      |(exAdd p t v).1| ≤ (1 + u p) ^ 7 * (A0 + B0) ∧
      |(exAdd p t v).2.1| ≤ u p * ((1 + u p) ^ 7 * (A0 + B0 + A1 + B1)) ∧
      |(exAdd p t v).2.2.1| ≤ u p ^ 2 * ((1 + u p) ^ 7 * (A2 + B2 + 2 * (A0 + B0 + A1 + B1))) ∧
      |(exAdd p t v).2.2.2| ≤
        u p ^ 3 * ((1 + u p) ^ 7 * (A3 + B3 + 3 * (A2 + B2 + 2 * (A0 + B0 + A1 + B1)))) ∧
      |sum4 (exAdd p t v) - (sum4 t + sum4 v)| ≤
        u p ^ 4 * ((1 + u p) ^ 7 * (A3 + 2 * B3 + 11 * (A2 + B2 + 2 * (A0 + B0 + A1 + B1)))) := by
  have hu := u_pos p
  have hg : (1 : ℝ) ≤ 1 + u p := by linarith
  obtain ⟨hF0, hF1, hF2, hF3⟩ := ht
  obtain ⟨hG0, hG1, hG2⟩ := hv
  simp only [exAdd, sum4]
  set g := 1 + u p with hgd
  have pm : ∀ {j k : ℕ}, j ≤ k → g ^ j ≤ g ^ k := fun h => pow_le_pow_right₀ hg h
  have pw : ∀ {j : ℕ} {z : ℝ}, 0 ≤ z → z ≤ g ^ j * z := fun hz => le_mul_of_one_le_left hz (one_le_pow₀ hg)
  have pz : ∀ {j k : ℕ} {z : ℝ}, j ≤ k → 0 ≤ z → g ^ j * z ≤ g ^ k * z := fun h hz =>
    mul_le_mul_of_nonneg_right (pm h) hz
  set C1 := A0 + B0 + A1 + B1 with hC1
  set C2 := A2 + B2 + 2 * C1 with hC2
  have hC1' : 0 ≤ C1 := by positivity
  have hC2' : 0 ≤ C2 := by positivity
  -- level 0
  obtain ⟨s1, s2, s3⟩ := twoSum_le_of_le p hp hF0 hG0 ((abs_add_le _ _).trans (add_le_add a0 b0))
  have hFs : F p (twoSum p t.1 v.1).1 := F_twoSum_fst p _ _
  have hFa : F p (twoSum p t.1 v.1).2 := F_twoSum_snd p _ _
  generalize (twoSum p t.1 v.1).1 = S at *
  generalize (twoSum p t.1 v.1).2 = a at *
  -- level 1
  have d1 : |t.2.1 + a| ≤ u p * (A0 + B0 + A1) := (abs_add_le _ _).trans (by linarith)
  obtain ⟨t1, t2, t3⟩ := twoSum_le_of_le p hp hF1 hFa d1
  have hFx : F p (twoSum p t.2.1 a).1 := F_twoSum_fst p _ _
  have hFb : F p (twoSum p t.2.1 a).2 := F_twoSum_snd p _ _
  generalize (twoSum p t.2.1 a).1 = X1 at *
  generalize (twoSum p t.2.1 a).2 = b at *
  have d2 : |X1 + v.2.1| ≤ u p * (g ^ 1 * C1) := by
    calc _ ≤ |X1| + |v.2.1| := abs_add_le _ _
      _ ≤ g * (u p * (A0 + B0 + A1)) + u p * (g ^ 1 * B1) :=
          add_le_add t2 (b1.trans (mul_le_mul_of_nonneg_left (pw hB1) hu.le))
      _ = _ := by rw [hC1]; ring
  obtain ⟨t4, t5, t6⟩ := twoSum_le_of_le p hp hFx hG1 d2
  have hFx' : F p (twoSum p X1 v.2.1).1 := F_twoSum_fst p _ _
  have hFc : F p (twoSum p X1 v.2.1).2 := F_twoSum_snd p _ _
  generalize (twoSum p X1 v.2.1).1 = X2 at *
  generalize (twoSum p X1 v.2.1).2 = c at *
  have hb : |b| ≤ u p ^ 2 * (g ^ 1 * C1) := by
    calc |b| ≤ _ := t3
      _ = u p ^ 2 * (A0 + B0 + A1) := by ring
      _ ≤ u p ^ 2 * C1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pw hC1') (by positivity)
  have hc : |c| ≤ u p ^ 2 * (g ^ 1 * C1) := t6.trans (le_of_eq (by ring))
  -- level 2
  have d3 : |t.2.2.1 + b| ≤ u p ^ 2 * (g ^ 1 * (A2 + C1)) := by
    calc _ ≤ |t.2.2.1| + |b| := abs_add_le _ _
      _ ≤ u p ^ 2 * (g ^ 1 * A2) + u p ^ 2 * (g ^ 1 * C1) :=
          add_le_add (a2.trans (mul_le_mul_of_nonneg_left (pw hA2) (by positivity))) hb
      _ = _ := by ring
  obtain ⟨r1, r2, r3⟩ := twoSum_le_of_le p hp hF2 hFb d3
  have hFy1 : F p (twoSum p t.2.2.1 b).1 := F_twoSum_fst p _ _
  generalize (twoSum p t.2.2.1 b).1 = Y1 at *
  generalize (twoSum p t.2.2.1 b).2 = d at *
  have d4 : |Y1 + c| ≤ u p ^ 2 * (g ^ 2 * (A2 + 2 * C1)) := by
    calc _ ≤ |Y1| + |c| := abs_add_le _ _
      _ ≤ g * (u p ^ 2 * (g ^ 1 * (A2 + C1))) + u p ^ 2 * (g ^ 2 * C1) :=
          add_le_add r2 (hc.trans (mul_le_mul_of_nonneg_left (pz (by norm_num) hC1') (by positivity)))
      _ = _ := by ring
  obtain ⟨r4, r5, r6⟩ := twoSum_le_of_le p hp hFy1 hFc d4
  have hFy2 : F p (twoSum p Y1 c).1 := F_twoSum_fst p _ _
  generalize (twoSum p Y1 c).1 = Y2 at *
  generalize (twoSum p Y1 c).2 = e at *
  have d5 : |Y2 + v.2.2.1| ≤ u p ^ 2 * (g ^ 3 * C2) := by
    calc _ ≤ |Y2| + |v.2.2.1| := abs_add_le _ _
      _ ≤ g * (u p ^ 2 * (g ^ 2 * (A2 + 2 * C1))) + u p ^ 2 * (g ^ 3 * B2) :=
          add_le_add r5 (b2.trans (mul_le_mul_of_nonneg_left (pw hB2) (by positivity)))
      _ = _ := by rw [hC2]; ring
  obtain ⟨r7, r8, r9⟩ := twoSum_le_of_le p hp hFy2 hG2 d5
  have hFy3 : F p (twoSum p Y2 v.2.2.1).1 := F_twoSum_fst p _ _
  generalize (twoSum p Y2 v.2.2.1).1 = Y3 at *
  generalize (twoSum p Y2 v.2.2.1).2 = f at *
  -- the errors of level 2, rounded into level 3
  have hW : ∀ {z : ℝ} {k : ℕ} {c : ℝ}, k ≤ 3 → c ≤ C2 → |z| ≤ u p * (u p ^ 2 * (g ^ k * c)) →
      |z| ≤ u p ^ 3 * (g ^ 3 * C2) := fun {z k c} hk hc h => by
    refine h.trans ?_
    have h1 : g ^ k * c ≤ g ^ 3 * C2 := (mul_le_mul_of_nonneg_left hc (by positivity)).trans (pz hk hC2')
    calc u p * (u p ^ 2 * (g ^ k * c)) ≤ u p * (u p ^ 2 * (g ^ 3 * C2)) := by gcongr
      _ = _ := by ring
  have w1 : |d| ≤ u p ^ 3 * (g ^ 3 * C2) := hW (by norm_num) (by rw [hC2]; linarith) r3
  have w2 : |e| ≤ u p ^ 3 * (g ^ 3 * C2) := hW (by norm_num) (by rw [hC2]; linarith) r6
  have w3 : |f| ≤ u p ^ 3 * (g ^ 3 * C2) := hW le_rfl le_rfl r9
  have e1 : |d + e| ≤ u p ^ 3 * (g ^ 3 * (2 * C2)) := (abs_add_le _ _).trans (by linarith)
  obtain ⟨x1, x2⟩ := RN_le_of_le p e1
  generalize RN p (d + e) = V1 at *
  have e2 : |V1 + f| ≤ u p ^ 3 * (g ^ 4 * (3 * C2)) := by
    calc _ ≤ |V1| + |f| := abs_add_le _ _
      _ ≤ g * (u p ^ 3 * (g ^ 3 * (2 * C2))) + u p ^ 3 * (g ^ 4 * C2) :=
          add_le_add x2 (w3.trans (mul_le_mul_of_nonneg_left (pz (by norm_num) hC2') (by positivity)))
      _ = _ := by ring
  obtain ⟨x3, x4⟩ := RN_le_of_le p e2
  generalize RN p (V1 + f) = V2 at *
  have e3 : |V2 + v.2.2.2| ≤ u p ^ 3 * (g ^ 5 * (3 * C2 + B3)) := by
    calc _ ≤ |V2| + |v.2.2.2| := abs_add_le _ _
      _ ≤ g * (u p ^ 3 * (g ^ 4 * (3 * C2))) + u p ^ 3 * (g ^ 5 * B3) :=
          add_le_add x4 (b3.trans (mul_le_mul_of_nonneg_left (pw hB3) (by positivity)))
      _ = _ := by ring
  obtain ⟨x5, x6⟩ := RN_le_of_le p e3
  generalize RN p (V2 + v.2.2.2) = V3 at *
  have e4 : |t.2.2.2 + V3| ≤ u p ^ 3 * (g ^ 6 * (A3 + B3 + 3 * C2)) := by
    calc _ ≤ |t.2.2.2| + |V3| := abs_add_le _ _
      _ ≤ u p ^ 3 * (g ^ 6 * A3) + g * (u p ^ 3 * (g ^ 5 * (3 * C2 + B3))) :=
          add_le_add (a3.trans (mul_le_mul_of_nonneg_left (pw hA3) (by positivity))) x6
      _ = _ := by ring
  obtain ⟨x7, x8⟩ := RN_le_of_le p e4
  have hFz : F p (RN p (t.2.2.2 + V3)) := F_RN p _
  generalize RN p (t.2.2.2 + V3) = Z at *
  refine ⟨⟨hFs, hFx', hFy3, hFz⟩, ?_, ?_, ?_, ?_, ?_⟩
  · calc |S| ≤ _ := s2
      _ = g ^ 1 * (A0 + B0) := by ring
      _ ≤ _ := pz (by norm_num) (by positivity)
  · calc |X2| ≤ _ := t5
      _ = u p * (g ^ 2 * C1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) hC1') hu.le
  · calc |Y3| ≤ _ := r8
      _ = u p ^ 2 * (g ^ 4 * C2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) hC2') (by positivity)
  · calc |Z| ≤ _ := x8
      _ = _ := by ring
  · have ee : S + X2 + Y3 + Z - (t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + (v.1 + v.2.1 + v.2.2.1 + v.2.2.2)) =
        (Z - (t.2.2.2 + V3)) + (V3 - (V2 + v.2.2.2)) + ((V2 - (V1 + f)) + (V1 - (d + e))) := by
      linear_combination s1 + t1 + t4 + r1 + r4 + r7
    have y1 : |Z - (t.2.2.2 + V3)| ≤ u p ^ 4 * (g ^ 7 * (A3 + B3 + 3 * C2)) := by
      calc _ ≤ _ := x7
        _ = u p ^ 4 * (g ^ 6 * (A3 + B3 + 3 * C2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) (by positivity)) (by positivity)
    have y2 : |V3 - (V2 + v.2.2.2)| ≤ u p ^ 4 * (g ^ 7 * (3 * C2 + B3)) := by
      calc _ ≤ _ := x5
        _ = u p ^ 4 * (g ^ 5 * (3 * C2 + B3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) (by positivity)) (by positivity)
    have y3 : |V2 - (V1 + f)| ≤ u p ^ 4 * (g ^ 7 * (3 * C2)) := by
      calc _ ≤ _ := x3
        _ = u p ^ 4 * (g ^ 4 * (3 * C2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) (by positivity)) (by positivity)
    have y4 : |V1 - (d + e)| ≤ u p ^ 4 * (g ^ 7 * (2 * C2)) := by
      calc _ ≤ _ := x1
        _ = u p ^ 4 * (g ^ 3 * (2 * C2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pz (by norm_num) (by positivity)) (by positivity)
    rw [ee]
    have z1 := abs_add_le (V2 - (V1 + f)) (V1 - (d + e))
    have z2 := abs_add_three (Z - (t.2.2.2 + V3)) (V3 - (V2 + v.2.2.2)) ((V2 - (V1 + f)) + (V1 - (d + e)))
    calc _ ≤ u p ^ 4 * (g ^ 7 * (A3 + B3 + 3 * C2)) + u p ^ 4 * (g ^ 7 * (3 * C2 + B3)) +
          (u p ^ 4 * (g ^ 7 * (3 * C2)) + u p ^ 4 * (g ^ 7 * (2 * C2))) := by linarith
      _ = _ := by ring

end ExpansionBounds
