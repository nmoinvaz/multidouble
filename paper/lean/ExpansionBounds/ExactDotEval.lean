import ExpansionBounds.ExactDot
import ExpansionBounds.FastDotEval

/-!
# The default dot product's sums on rationals

The sums of `ExactDot.lean` on rationals, operation for operation, which the kernel can evaluate. Cast to `ℝ` they
are those definitions (`cast_exLane`, `cast_exDotTotal`).
-/

namespace ExpansionBounds

variable (p : ℤ)

/-- TwoProd on rationals -/
def twoProdQ (a b : ℚ) : ℚ × ℚ :=
  let q := rnQ p (a * b)
  (q, rnQ p (a * b - q))

def exStepQ (a : ℚ × ℚ × ℚ) (x y : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let q1 := twoProdQ p x.1 y.1
  let q2 := twoProdQ p x.1 y.2
  let q3 := twoProdQ p x.2 y.1
  let r := rnQ p (x.2 * y.2 + rnQ p (q2.2 + q3.2))
  let s := twoSumOQ p a.1 q1.1
  let m1 := twoSumOQ p a.2.1 s.2
  let m2 := twoSumOQ p m1.1 q1.2
  let m3 := twoSumOQ p m2.1 q2.1
  let m4 := twoSumOQ p m3.1 q3.1
  (s.1, m4.1, rnQ p (a.2.2 + rnQ p (rnQ p (rnQ p (m1.2 + m2.2) + rnQ p (m3.2 + m4.2)) + r)))

def exFoldQ (t : ℚ × ℚ × ℚ × ℚ) (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let a := twoSumOQ p t.1 v.1
  let b := twoSumOQ p t.2.1 a.2
  let c := twoSumOQ p b.1 v.2.1
  let d := twoSumOQ p t.2.2.1 b.2
  let e := twoSumOQ p d.1 c.2
  let f := twoSumOQ p e.1 v.2.2
  (a.1, c.1, f.1, rnQ p (t.2.2.2 + rnQ p (rnQ p (d.2 + e.2) + f.2)))

def exAddQ (t v : ℚ × ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let a := twoSumOQ p t.1 v.1
  let b := twoSumOQ p t.2.1 a.2
  let c := twoSumOQ p b.1 v.2.1
  let d := twoSumOQ p t.2.2.1 b.2
  let e := twoSumOQ p d.1 c.2
  let f := twoSumOQ p e.1 v.2.2.1
  (a.1, c.1, f.1, rnQ p (t.2.2.2 + rnQ p (rnQ p (rnQ p (d.2 + e.2) + f.2) + v.2.2.2)))

def exLaneQ (x y : ℕ → ℚ × ℚ) (m : ℕ) : ℚ × ℚ × ℚ × ℚ :=
  let st := runLoop 32 (exFoldQ p) (fun k a => exStepQ p a (x k) (y k)) 0 0 m
  exFoldQ p st.1 st.2

def exLanesQ (z : ℕ → ℚ × ℚ × ℚ × ℚ) : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => 0
  | j + 1 => exAddQ p (exLanesQ z j) (z j)

def exDotTotalQ (n : ℕ) (x y : ℕ → ℚ × ℚ) : ℚ × ℚ × ℚ × ℚ :=
  exLanesQ p (fun j => exLaneQ p (fun k => dotPadQ n x (8 * k + j)) (fun k => dotPadQ n y (8 * k + j)) ((n + 7) / 8)) 8

/-! ### Cast to the reals -/

/-- a total of four rationals as one of reals -/
noncomputable def castW (t : ℚ × ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ × ℝ := (t.1, t.2.1, t.2.2.1, t.2.2.2)

theorem castW_zero : castW 0 = 0 := by simp [castW, Prod.ext_iff]

theorem cast_twoProd (a b : ℚ) :
    ((twoProdQ p a b).1 : ℝ) = (twoProd p a b).1 ∧ ((twoProdQ p a b).2 : ℝ) = (twoProd p a b).2 := by
  simp [twoProd, twoProdQ, cast_rn]

theorem cast_exStep (a : ℚ × ℚ × ℚ) (x y : ℚ × ℚ) :
    castT (exStepQ p a x y) = exStep p (castT a) (castP x) (castP y) := by
  simp only [castT, castP, exStepQ, exStep, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2, (cast_twoProd p _ _).1,
    (cast_twoProd p _ _).2, cast_rn, Rat.cast_add, Rat.cast_mul]

theorem cast_exFold (t : ℚ × ℚ × ℚ × ℚ) (v : ℚ × ℚ × ℚ) :
    castW (exFoldQ p t v) = exFold p (castW t) (castT v) := by
  simp only [castW, castT, exFoldQ, exFold, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2, cast_rn, Rat.cast_add]

theorem cast_exAdd (t v : ℚ × ℚ × ℚ × ℚ) : castW (exAddQ p t v) = exAdd p (castW t) (castW v) := by
  simp only [castW, exAddQ, exAdd, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2, cast_rn, Rat.cast_add]

/-- `exLaneQ`, cast to `ℝ`, is `exLane` -/
theorem cast_exLane (x y : ℕ → ℚ × ℚ) (m : ℕ) :
    exLane p (fun i => castP (x i)) (fun i => castP (y i)) m = castW (exLaneQ p x y m) := by
  have h : ∀ k, runLoop 32 (exFold p) (fun k a => exStep p a (castP (x k)) (castP (y k))) 0 0 k =
      let st := runLoop 32 (exFoldQ p) (fun k a => exStepQ p a (x k) (y k)) 0 0 k
      (castW st.1, castT st.2) := by
    intro k
    induction k with
    | zero => simp [runLoop, castW_zero, castT_zero]
    | succ k ih =>
      simp only [runLoop, ih]
      split_ifs
      · simp only [cast_exStep, cast_exFold, castT_zero]
      · simp only [cast_exStep]
  simp only [exLane, exLaneQ, h, cast_exFold]

/-- `exDotTotalQ`, cast to `ℝ`, is `exDotTotal` -/
theorem cast_exDotTotal (n : ℕ) (x y : ℕ → ℚ × ℚ) :
    exDotTotal p n (fun i => castP (x i)) (fun i => castP (y i)) = castW (exDotTotalQ p n x y) := by
  have h : ∀ (z : ℕ → ℚ × ℚ × ℚ × ℚ) (k : ℕ), exLanes p (fun j => castW (z j)) k = castW (exLanesQ p z k) := by
    intro z k
    induction k with
    | zero => exact castW_zero.symm
    | succ k ih => simp only [exLanes, exLanesQ, ih, cast_exAdd]
  simp only [exDotTotal, exDotTotalQ, cast_dotPad, cast_exLane, h]

end ExpansionBounds
