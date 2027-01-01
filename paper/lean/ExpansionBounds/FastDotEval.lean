import ExpansionBounds.FastDot
import ExpansionBounds.RoundEval

/-!
# The fast dot product on rationals

The definitions of `FastDot.lean` on rationals, operation for operation, which the kernel can evaluate. Cast to `ℝ`
they are those definitions (`cast_fastDot`).
-/

namespace ExpansionBounds

variable (p : ℤ)

/-- a pair of rationals as a pair of reals -/
noncomputable def castP (z : ℚ × ℚ) : ℝ × ℝ := (z.1, z.2)

/-- TwoSum on rationals, operation for operation -/
def twoSumOQ (a b : ℚ) : ℚ × ℚ :=
  let s := rnQ p (a + b)
  let b' := rnQ p (s - a)
  (s, rnQ p (rnQ p (a - rnQ p (s - b')) + rnQ p (b - b')))

def fastTwoSumQ (a b : ℚ) : ℚ × ℚ :=
  let s := rnQ p (a + b)
  (s, rnQ p (b - rnQ p (s - a)))

def accDWPlusDWQ (x y : ℚ × ℚ) : ℚ × ℚ :=
  let s := twoSumOQ p x.1 y.1
  let t := twoSumOQ p x.2 y.2
  let v := fastTwoSumQ p s.1 (rnQ p (s.2 + t.1))
  fastTwoSumQ p v.1 (rnQ p (t.2 + v.2))

def dotStepQ (a x y : ℚ × ℚ) : ℚ × ℚ :=
  let q := rnQ p (x.1 * y.1)
  let st := twoSumOQ p a.1 q
  (st.1, rnQ p (a.2 + rnQ p (st.2 + rnQ p (x.2 * y.1 + rnQ p (x.1 * y.2 + rnQ p (x.1 * y.1 - q))))))

def dotFoldQ (t : ℚ × ℚ × ℚ) (v : ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let st := twoSumOQ p t.1 v.1
  let a := twoSumOQ p t.2.1 st.2
  let b := twoSumOQ p a.1 v.2
  (st.1, b.1, rnQ p (t.2.2 + rnQ p (a.2 + b.2)))

def dotFinishQ (t : ℚ × ℚ × ℚ) : ℚ × ℚ :=
  let h := twoSumOQ p t.1 t.2.1
  twoSumOQ p h.1 (rnQ p (h.2 + t.2.2))

def dotLaneQ (x y : ℕ → ℚ × ℚ) (m : ℕ) : ℚ × ℚ :=
  let fold := fun (t : ℚ × ℚ × ℚ) (a : ℚ × ℚ) => dotFoldQ p t (twoSumOQ p a.1 a.2)
  let st := runLoop 8 fold (fun k a => dotStepQ p a (x k) (y k)) 0 0 m
  dotFinishQ p (fold st.1 st.2)

def dotSumQ (z : ℕ → ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => 0
  | j + 1 => accDWPlusDWQ p (dotSumQ z j) (z j)

def dotPadQ (n : ℕ) (x : ℕ → ℚ × ℚ) (i : ℕ) : ℚ × ℚ := if i < n then x i else 0

def fastDotQ (n : ℕ) (x y : ℕ → ℚ × ℚ) : ℚ × ℚ :=
  dotSumQ p (fun j => dotLaneQ p (fun k => dotPadQ n x (8 * k + j)) (fun k => dotPadQ n y (8 * k + j)) ((n + 7) / 8)) 8

/-! ### Cast to the reals -/

/-- a total of rationals as a total of reals -/
noncomputable def castT (t : ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ := (t.1, t.2.1, t.2.2)

theorem castP_zero : castP 0 = 0 := by simp [castP, Prod.ext_iff]

theorem castT_zero : castT 0 = 0 := by simp [castT, Prod.ext_iff]

theorem cast_twoSumO (a b : ℚ) :
    ((twoSumOQ p a b).1 : ℝ) = (twoSum p a b).1 ∧ ((twoSumOQ p a b).2 : ℝ) = (twoSum p a b).2 := by
  simp [twoSum, twoSumOQ, cast_rn]

theorem cast_fastTwoSum (a b : ℚ) :
    ((fastTwoSumQ p a b).1 : ℝ) = (fastTwoSum p a b).1 ∧ ((fastTwoSumQ p a b).2 : ℝ) = (fastTwoSum p a b).2 := by
  simp [fastTwoSum, fastTwoSumQ, cast_rn]

theorem cast_accDWPlusDW (x y : ℚ × ℚ) : castP (accDWPlusDWQ p x y) = accDWPlusDW p (castP x) (castP y) := by
  simp only [castP, accDWPlusDWQ, accDWPlusDW, dwAddW, dwAddV, dwAddC, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2,
    (cast_fastTwoSum p _ _).1, (cast_fastTwoSum p _ _).2, cast_rn, Rat.cast_add]

theorem cast_dotStep (a x y : ℚ × ℚ) : castP (dotStepQ p a x y) = dotStep p (castP a) (castP x) (castP y) := by
  simp only [castP, dotStepQ, dotStep, dotC, twoProd, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2, cast_rn,
    Rat.cast_add, Rat.cast_mul, Rat.cast_sub]

theorem cast_dotFold (t : ℚ × ℚ × ℚ) (v : ℚ × ℚ) : castT (dotFoldQ p t v) = dotFold p (castT t) (castP v) := by
  simp only [castP, castT, dotFoldQ, dotFold, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2, cast_rn, Rat.cast_add]

theorem cast_dotFinish (t : ℚ × ℚ × ℚ) : castP (dotFinishQ p t) = dotFinish p (castT t) := by
  simp only [castP, castT, dotFinishQ, dotFinish, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2, cast_rn,
    Rat.cast_add]

theorem cast_twoSumP (a : ℚ × ℚ) : castP (twoSumOQ p a.1 a.2) = twoSum p (castP a).1 (castP a).2 := by
  simp only [castP, (cast_twoSumO p _ _).1, (cast_twoSumO p _ _).2]

theorem cast_dotLane (x y : ℕ → ℚ × ℚ) (m : ℕ) :
    dotLane p (fun i => castP (x i)) (fun i => castP (y i)) m = castP (dotLaneQ p x y m) := by
  have h : ∀ k, runLoop 8 (fun (t : ℝ × ℝ × ℝ) (a : ℝ × ℝ) => dotFold p t (twoSum p a.1 a.2))
      (fun k a => dotStep p a (castP (x k)) (castP (y k))) 0 0 k =
      let st := runLoop 8 (fun (t : ℚ × ℚ × ℚ) (a : ℚ × ℚ) => dotFoldQ p t (twoSumOQ p a.1 a.2))
        (fun k a => dotStepQ p a (x k) (y k)) 0 0 k
      (castT st.1, castP st.2) := by
    intro k
    induction k with
    | zero => simp [runLoop, castP_zero, castT_zero]
    | succ k ih =>
      simp only [runLoop, ih]
      split_ifs
      · simp only [cast_dotStep, cast_dotFold, cast_twoSumP, castP_zero]
      · simp only [cast_dotStep]
  simp only [dotLane, dotLaneQ, h, cast_dotFinish, cast_dotFold, cast_twoSumP]

theorem cast_dotPad (n : ℕ) (x : ℕ → ℚ × ℚ) (i : ℕ) : dotPad n (fun i => castP (x i)) i = castP (dotPadQ n x i) := by
  unfold dotPad dotPadQ
  split_ifs
  · rfl
  · exact castP_zero.symm

/-- `fastDotQ`, cast to `ℝ`, is `fastDot` -/
theorem cast_fastDot (n : ℕ) (x y : ℕ → ℚ × ℚ) :
    fastDot p n (fun i => castP (x i)) (fun i => castP (y i)) = castP (fastDotQ p n x y) := by
  have h : ∀ (z : ℕ → ℚ × ℚ) (k : ℕ), dotSum p (fun j => castP (z j)) k = castP (dotSumQ p z k) := by
    intro z k
    induction k with
    | zero => exact castP_zero.symm
    | succ k ih => simp only [dotSum, dotSumQ, ih, cast_accDWPlusDW]
  simp only [fastDot, fastDotQ, cast_dotPad, cast_dotLane, h]

end ExpansionBounds
