import ExpansionBounds.OzakiRes

/-!
# Controls of the bounds of `ozaki`

Each kernel check of the scheme fails on a wrong number. The 36 largest odd numbers at most `2^{25} - 17` are not
pairwise coprime, as the primes are. 17 and 35 moduli give products below `2^{449}` and `2^{899}`. Octo-double's slots
with 24-bit limbs, as quad-double's, exceed `2^{53}`, and a carry bound of `2^{28}` is too small for either format.
One pair of digits fewer leaves `|X|` above the kept digits. Octo-double's join loses more than `2^{436}(1 +
1/57900)`. The T constant with `P - 2` for `P - 1`, and the S constant without its `1 + 2^{-20}`, are too small. And
an entry of four parts on the ladder can lose `3/2`: the bound `(P - 1)/2` is attained, so `(P - 2)/2` fails. Digits one
bit wider, or 33 products of residues, exceed the `2^{53} - 2^{25}` of an exact residue, and 32 products of entries'
integers can exceed `2^{2B+5}`.
-/

namespace ExpansionBounds

open Finset

set_option exponentiation.threshold 1000

/-- the 36 largest odd numbers at most `2^{25} - 17` are not pairwise coprime -/
example : ¬ ∀ i < 36, ∀ j < 36, i ≠ j → Nat.gcd (2 ^ 25 - 17 - 2 * i) (2 ^ 25 - 17 - 2 * j) = 1 := by
  decide +kernel

/-- 17 moduli are too few for quad-double -/
example : ¬ 2 ^ 449 < (ozModOD.take 17).prod := by decide +kernel

/-- 35 moduli are too few for octo-double -/
example : ¬ 2 ^ 899 < (ozModOD.take 35).prod := by decide +kernel

/-- octo-double's slots with 24-bit limbs exceed `2^{53}` -/
example : ¬ (36 * (2 ^ 24 - 7) + 4 * 36) * (2 ^ 24 - 1) + 2 ^ 30 ≤ (2 : ℤ) ^ 53 := by norm_num

/-- a carry bound of `2^{28}` is too small for quad-double's slots -/
example : ¬ 2 * ((18 * (2 ^ 24 - 7) + 72) * (2 ^ 24 - 1) + 2 ^ 28) + 2 ^ 24 ≤ (2 : ℤ) ^ 25 * 2 ^ 28 := by norm_num

/-- and for octo-double's -/
example : ¬ 2 * ((36 * (2 ^ 24 - 7) + 144) * (2 ^ 23 - 1) + 2 ^ 28) + 2 ^ 23 ≤ (2 : ℤ) ^ 24 * 2 ^ 28 := by norm_num

/-- four pairs of quad-double's digits do not reach `|X| ≤ 2^{442}` -/
example : ¬ (2 ^ 24 - 1) * (2 ^ 442 + (18 * (2 ^ 24 - 7) + 4 * 18) * (2 ^ (24 * 7) - 1)) +
    2 ^ (24 * 7) * (2 ^ 23 * (2 ^ (24 * (2 + 2 * 4)) - 1)) <
      (2 : ℤ) ^ (24 * 7) * ((2 ^ 24 - 1) * 2 ^ (24 * (2 + 2 * 4))) := by
  norm_num

/-- nine pairs of octo-double's digits do not reach `|X| ≤ 2^{884}` -/
example : ¬ (2 ^ 23 - 1) * (2 ^ 884 + (36 * (2 ^ 24 - 7) + 4 * 36) * (2 ^ (23 * 17) - 1)) +
    2 ^ (23 * 17) * (2 ^ 22 * (2 ^ (23 * (2 + 2 * 9)) - 1)) <
      (2 : ℤ) ^ (23 * 17) * ((2 ^ 23 - 1) * 2 ^ (23 * (2 + 2 * 9))) := by
  norm_num

/-- octo-double's join loses more than `2^{436}(1 + 1/57900)` -/
example : ¬ (ozDOD : ℝ) ≤ 2 ^ 436 * (1 + 1 / 57900) := by norm_num [ozDOD]

/-- quad-double's T constant with `P - 2 = 2` for `P - 1` -/
example : ¬ (3 / 2) / (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) + ((ozDQD : ℝ) + 32 * (3 / 2) ^ 2) /
    (2 * (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) ^ 2) ≤ 2 * 2 ^ (-218 : ℤ) + 2 ^ (-220 : ℤ) * (1 + 1 / 57100) := by
  norm_num [ozDQD]

/-- octo-double's T constant with `P - 2 = 6` for `P - 1` -/
example : ¬ (7 / 2) / (2 ^ 438 * (1 - 2 ^ (-51 : ℤ))) + ((ozDOD : ℝ) + 32 * (7 / 2) ^ 2) /
    (2 * (2 ^ 438 * (1 - 2 ^ (-51 : ℤ))) ^ 2) ≤ 6 * 2 ^ (-439 : ℤ) + 2 ^ (-441 : ℤ) * (1 + 1 / 57100) := by
  norm_num [ozDOD]

/-- quad-double's S constant without its `1 + 2^{-20}` -/
example : ¬ ((3 / 2) / (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) + ((ozDQD : ℝ) + 32 * (3 / 2) ^ 2) /
    (2 * (2 ^ 217 * (1 - 2 ^ (-51 : ℤ))) ^ 2)) * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) ≤
      13 / 4 * 2 ^ (-208 : ℤ) * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2) := by
  norm_num [ozDQD]

/-- octo-double's S constant without its `1 + 2^{-20}` -/
example : ¬ ((7 / 2) / (2 ^ 438 * (1 - 2 ^ (-51 : ℤ))) + ((ozDOD : ℝ) + 32 * (7 / 2) ^ 2) /
    (2 * (2 ^ 438 * (1 - 2 ^ (-51 : ℤ))) ^ 2)) * (2 ^ 10 * (1 + 2 ^ (-51 : ℤ)) ^ 2 * (1 + 2 ^ (-53 : ℤ)) ^ 33) ≤
      29 / 4 * 2 ^ (-429 : ℤ) * ((1 - 2 ^ (-53 : ℤ)) ^ 34 * (1 - 2 ^ (-51 : ℤ)) ^ 2) := by
  norm_num [ozDOD]

/-- quad-double's digits one bit wider: an operand's 10 products exceed `2^{53} - 2^{25}` -/
example : ¬ (10 : ℤ) * (4 * 2 ^ 24 * 2 ^ 24) ≤ 2 ^ 53 - 2 ^ 25 := by norm_num

/-- and octo-double's -/
example : ¬ (20 : ℤ) * (8 * 2 ^ 22 * 2 ^ 24) ≤ 2 ^ 53 - 2 ^ 25 := by norm_num

/-- 33 products of residues exceed `2^{53} - 2^{25}` -/
example : ¬ (33 : ℤ) * ((2 ^ 24 - 7) * (2 ^ 24 - 7)) ≤ 2 ^ 53 - 2 ^ 25 := by norm_num

/-- quad-double's `|X|` bound is not `2^{441}` -/
example : ¬ 32 * ((2 : ℤ) ^ 218 + 2 ^ 168) ^ 2 ≤ 2 ^ 441 := by norm_num

/-- nor octo-double's `2^{883}` -/
example : ¬ 32 * ((2 : ℤ) ^ 439 + 2 ^ 389) ^ 2 ≤ 2 ^ 883 := by norm_num

/-- a part `1/2` may lose itself -/
theorem oz_half_loss : OzLoss (1 / 2 : ℝ) (1 / 2) := by
  refine ⟨by norm_num, le_refl _, fun ⟨z, hz⟩ => ?_⟩
  exfalso
  have h1 : (0 : ℝ) < z := by rw [← hz]; norm_num
  have h2 : (z : ℝ) < 1 := by rw [← hz]; norm_num
  have h3 : (0 : ℤ) < z := by exact_mod_cast h1
  have h4 : z < 1 := by exact_mod_cast h2
  omega

/-- the parts `(2^{215}, 1/2, 1/2, 1/2)` on the ladder lose `3/2`: the ladder's loss bound with `(P - 2)/2` fails -/
example : ¬ ∀ y e : ℕ → ℝ, (∀ q < 4, |y q| ≤ (2 ^ 52 : ℝ)⁻¹ ^ q * |y 0|) →
    (2 ^ 52 ≤ |y 0| → ∃ z : ℤ, y 0 = z) → (∀ q < 4, OzLoss (y q) (e q)) →
      |∑ q ∈ range 4, e q| ≤ ((4 : ℝ) - 2) / 2 := by
  intro h
  have := h (fun q => if q = 0 then 2 ^ 215 else 1 / 2) (fun q => if q = 0 then 0 else 1 / 2)
    (by
      intro q hq
      interval_cases q <;> norm_num)
    (fun _ => ⟨2 ^ 215, by norm_num⟩)
    (by
      intro q hq
      interval_cases q
      · exact ⟨by norm_num, by norm_num, fun _ => by norm_num⟩
      · exact oz_half_loss
      · exact oz_half_loss
      · exact oz_half_loss)
  norm_num [sum_range_succ] at this

end ExpansionBounds
