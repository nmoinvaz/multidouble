import ExpansionBounds.OzakiRound

/-!
# Controls of the rounding of `ozaki`'s pairs to quad-double

Each constant of the rounding fails when made smaller. Past `u^4 |x|`, `renorm5` errs by more than `2^{a-203}`, in
units of the top pair's `2^a`. A pair's integer reaches past `2^{47}`, so pairs 47 bits apart would overlap, and VecSum's
partial sums need the 48. The guard's `2^{206} / D ≤ 2^{-219}(1 + 2^{-40}) S` fails without its `1 + 2^{-40}`. The total
fails with `6784/2048` for `6785/2048`, and it exceeds `2^{-206.3} S`.
-/

namespace ExpansionBounds

set_option exponentiation.threshold 1000

/-- `renorm5`'s error past `u^4 |x|` exceeds `2^{a-203}` -/
example : ¬ ozRqd (2 ^ (-53 : ℤ)) (2 ^ 47 + 2 ^ 23) ≤ (2 ^ 203)⁻¹ := by norm_num [ozRqd]

/-- a pair of digits of at most `2^{23}` reaches past `2^{47}` -/
example : ¬ (2 : ℤ) ^ 23 * 2 ^ 24 + 2 ^ 23 ≤ 2 ^ 47 := by norm_num

/-- a VecSum partial sum one level up needs `K + 1 ≤ 2^{48}`: `2^{47}` is too small -/
example : ¬ (2 : ℝ) ^ 47 + 2 ^ 23 + 1 ≤ 2 ^ 47 := by norm_num

/-- the guard's `2^{206} / D ≤ 2^{-219}(1 + 2^{-40}) S` without its `1 + 2^{-40}` -/
example : ¬ (2 : ℝ) ^ 206 * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) ≤
    2 ^ (-219 : ℤ) * (2 * (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) ^ 2 * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2)) := by
  norm_num

/-- the total with `6784/2048` for `6785/2048` -/
example : ¬ 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) +
      2 ^ (-212 : ℤ) * (1 + 13 / 4 * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ)) + 2 ^ (-219 : ℤ) * (1 + 2 ^ (-40 : ℤ)) ≤
    (6784 / 2048 : ℝ) * (1 + 2 ^ (-20 : ℤ)) * 2 ^ (-208 : ℤ) := by
  norm_num

/-- the total exceeds `2^{-206.3} S`: `(6785/2048)(1 + 2^{-20}) > 2^{17/10}` -/
example : ¬ (6785 / 2048 : ℝ) * (1 + 2 ^ (-20 : ℤ)) ≤ 2 ^ (17 / 10 : ℝ) := by
  intro h
  have h10 : ((2 : ℝ) ^ (17 / 10 : ℝ)) ^ (10 : ℕ) = 2 ^ (17 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have := pow_le_pow_left₀ (by positivity) h (10 : ℕ)
  rw [h10] at this
  norm_num at this

end ExpansionBounds
