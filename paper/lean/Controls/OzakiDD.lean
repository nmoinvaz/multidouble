import ExpansionBounds.OzakiDDRound
import ExpansionBounds.RoundEval

/-!
# Controls of `ozaki` at double-double

Each size and constant fails when made smaller. 33 products of residues between two reductions pass `2^{53}`, which 32
and a reduced sum do not. `|X|` can exceed `2^{388}` at the inner dimension `2^{16}`. A pair's integer reaches past
`2^{45}`. An entry of two parts can lose more than `1/2` to its digits, where quad-double's argument would give `1/2`.
The bound of the loss of the parts and of the digits left out is above `(9/8) 2^{-185} T` at the largest inner
dimension.
-/

namespace ExpansionBounds

set_option exponentiation.threshold 1000

/-- 33 products of residues of at most `2^{24} - 7` on a reduced sum pass `2^{53}` -/
example : ¬ (2 : ℤ) ^ 24 - 7 + 33 * (2 ^ 24 - 7) ^ 2 ≤ 2 ^ 53 := by norm_num

/-- `|X| ≤ 2^{388}` fails for `2^{16}` products of entries of `2^{186}` -/
example : ¬ (2 : ℤ) ^ 16 * (2 ^ 186 + 2 ^ 136) ^ 2 ≤ 2 ^ 388 := by norm_num

/-- a pair of digits of at most `2^{22}` reaches past `2^{45}` -/
example : ¬ (2 : ℤ) ^ 22 * 2 ^ 23 + 2 ^ 22 ≤ 2 ^ 45 := by norm_num

/-- the double word of `2^{51} + 1/2` and `1/4 - 2^{-55}`, whose digits give the integers `2^{51}`, by a tie to even,
and 0, loses more than `1/2` -/
example : rnQ 53 (2 ^ 51 + 1 / 2) = 2 ^ 51 + 1 / 2 ∧ rnQ 53 (1 / 4 - 1 / 2 ^ 55) = 1 / 4 - 1 / 2 ^ 55 ∧
    rnQ 53 (2 ^ 51 + 1 / 2 + (1 / 4 - 1 / 2 ^ 55)) = 2 ^ 51 + 1 / 2 ∧
    ¬ |(2 ^ 51 + 1 / 2 + (1 / 4 - 1 / 2 ^ 55) - 2 ^ 51 : ℚ)| ≤ 1 / 2 := by
  decide +kernel

/-- the constant of the T form is above `(9/8) 2^{-185}`, which says nothing of a loss that is reached -/
example : ¬ (1 : ℝ) / (2 ^ 185 * (1 - 1 / 2 ^ 51)) + (ozDDD + 2 ^ 16) / (2 * (2 ^ 185 * (1 - 1 / 2 ^ 51)) ^ 2) ≤
    9 / 8 / 2 ^ 185 := by
  norm_num [ozDDD]

end ExpansionBounds
