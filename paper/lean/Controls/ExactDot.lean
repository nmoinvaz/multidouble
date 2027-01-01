import ExpansionBounds.ExactDotBound
import ExpansionBounds.ExactDotEval

/-!
# Controls of the bound of the default double-double dot product

`nearest_dd` need not return a double word. For `t = (1 + 2^{-52}, 2^{-53}, -2^{-110}, 0)` the nearest float is the
odd `h = 1 + 2^{-52}`, and what is left lies just below half a gap, to which `ℓ` rounds. So `RN(h + ℓ)` is the even
neighbor of `h` (`nearestDD_not_dw`), and `|ℓ| ≤ u|h|` is what holds.

The sums before the rounding are not exact: on one lane of 32 products the kernel runs `exLaneQ` and finds a loss
above `178u³ ∑|x_i y_i|`, more than `2^{-152} ∑|x_i y_i|` (`exLane_lossy`).
-/

namespace ExpansionBounds

/-- the sum of the four floats -/
def tieT : ℚ := 1 + 1 / 2 ^ 52 + 1 / 2 ^ 53 - 1 / 2 ^ 110

/-- a nearest float is `RN(z)`, unless its mirror `2z - RN(z)` is a float too -/
theorem nearest_eq {z : ℚ} {c : ℝ} (h : Nearest 53 z c) (hm : rnQ 53 (2 * z - rnQ 53 z) ≠ 2 * z - rnQ 53 z) :
    c = rnQ 53 z := by
  have h1 := h.abs_eq
  rw [← cast_rn] at h1
  rcases abs_eq_abs.mp h1 with h2 | h2
  · linarith
  · exfalso
    have h3 : c = ((2 * z - rnQ 53 z : ℚ) : ℝ) := by
      push_cast
      linarith
    have h4 := h.1
    rw [h3] at h4
    exact hm ((F_iff_rn 53 _).mp h4)

/-- the numbers of the example: `h`, `ℓ`, no ties, and `RN(h + ℓ) ≠ h` -/
theorem tie_facts : rnQ 53 tieT = 1 + 1 / 2 ^ 52 ∧ rnQ 53 (2 * tieT - rnQ 53 tieT) ≠ 2 * tieT - rnQ 53 tieT ∧
    rnQ 53 (tieT - (1 + 1 / 2 ^ 52)) = 1 / 2 ^ 53 ∧
    rnQ 53 (2 * (tieT - (1 + 1 / 2 ^ 52)) - rnQ 53 (tieT - (1 + 1 / 2 ^ 52))) ≠
      2 * (tieT - (1 + 1 / 2 ^ 52)) - rnQ 53 (tieT - (1 + 1 / 2 ^ 52)) ∧
    rnQ 53 (1 + 1 / 2 ^ 52 + 1 / 2 ^ 53) ≠ 1 + 1 / 2 ^ 52 ∧ rnQ 53 (1 + 1 / 2 ^ 52) = 1 + 1 / 2 ^ 52 ∧
    rnQ 53 (1 / 2 ^ 53) = 1 / 2 ^ 53 ∧ rnQ 53 (-(1 / 2 ^ 110)) = -(1 / 2 ^ 110) := by
  decide +kernel

/-- `nearest_dd` returns a pair that is no double word, whatever it does at a tie -/
theorem nearestDD_not_dw (even : ℝ → Prop) : ¬ ∀ t : ℝ × ℝ × ℝ × ℝ,
    F 53 t.1 ∧ F 53 t.2.1 ∧ F 53 t.2.2.1 ∧ F 53 t.2.2.2 → DW 53 (nearestDD 53 even t) := by
  intro h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := tie_facts
  set t : ℝ × ℝ × ℝ × ℝ := (((1 + 1 / 2 ^ 52 : ℚ) : ℝ), ((1 / 2 ^ 53 : ℚ) : ℝ), ((-(1 / 2 ^ 110) : ℚ) : ℝ), 0) with ht
  have hF : F 53 t.1 ∧ F 53 t.2.1 ∧ F 53 t.2.2.1 ∧ F 53 t.2.2.2 :=
    ⟨(F_iff_rn 53 _).mpr f6, (F_iff_rn 53 _).mpr f7, (F_iff_rn 53 _).mpr f8, F_zero 53⟩
  obtain ⟨h1, h2⟩ := nearestDD_spec 53 le_rfl even t hF
  have hT : t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = (tieT : ℝ) := by
    simp only [ht, tieT]
    push_cast
    ring
  rw [hT] at h1 h2
  have e1 := nearest_eq h1 f2
  rw [f1] at e1
  rw [e1, ← Rat.cast_sub] at h2
  have e2 := nearest_eq h2 f4
  rw [f3] at e2
  have h3 := (h t hF).2.2
  rw [e1, e2, ← Rat.cast_add, ← cast_rn] at h3
  exact f5 (by exact_mod_cast h3)

/-! ### The sums lose more than `2^{-152}` -/

/-- the pairs `(m, k)`, `m/2^k`, of the high and the low parts of 32 elements of `x` -/
def lossX : List ((ℤ × ℕ) × (ℤ × ℕ)) :=
  [((456806216772763, 48), (8630160377710621, 106)), ((6489995179165271, 102), (-7293763836626569, 156)),
    ((8752100586521557, 53), (-994878198383091, 105)), ((6178008044939729, 105), (-1473357095585623, 158)),
    ((3544200473728035, 104), (819361438527843, 156)), ((-5762276306794757, 158), (7845818328248063, 212)),
    ((-2413775682766403, 52), (901064314828195, 104)), ((4441308741440609, 104), (3845623621964153, 158)),
    ((8827627678138343, 104), (-2432245059293865, 157)), ((739519976278235, 103), (7425673924836343, 163)),
    ((6651957635323845, 102), (-2781007902019957, 155)), ((-1347566004058209, 70), (4338323854259385, 126)),
    ((6372173339228209, 106), (-6020125062668017, 160)), ((5860800361300555, 106), (9000215488474187, 162)),
    ((3012675903743705, 71), (-1743117921486463, 125)), ((6668683470737699, 106), (-8408589933157493, 160)),
    ((7677147277306985, 158), (-467956988587599, 208)), ((1003124596824659, 155), (-2537488305371185, 215)),
    ((-6976372816958063, 105), (7468375881790713, 160)), ((-8292181186225643, 102), (-1489957537639139, 155)),
    ((2436413538220907, 101), (7686357513596739, 157)), ((-2172598744573223, 102), (5409534041500597, 158)),
    ((8524012968519097, 106), (-2154355955913301, 158)), ((7159657726422537, 105), (-3856622831697689, 158)),
    ((1613388316217339, 103), (-7525271802214291, 159)), ((1813630575078019, 100), (-4644068732181245, 156)),
    ((498245643977717, 98), (1374823452318529, 154)), ((-4198094932563829, 103), (4393351829823257, 158)),
    ((1396995689665641, 156), (6914579305471091, 212)), ((1449715232280543, 102), (7204225531181089, 160)),
    ((3691751481447935, 157), (3530031933867301, 211)), ((5812701100030163, 105), (1628324854923351, 157))]

/-- those of `y` -/
def lossY : List ((ℤ × ℕ) × (ℤ × ℕ)) :=
  [((4503601062685403, 52), (-1319284965713329, 104)), ((4503603842023991, 52), (288444800977919, 104)),
    ((1125900049410829, 50), (3571318643944441, 105)), ((4503601404724227, 52), (-2982996491830263, 105)),
    ((1314400141693047, 50), (1196223514473245, 105)), ((1414955618270023, 50), (-469003830639055, 104)),
    ((70368806052261, 46), (271121167035707, 103)), ((4503600354465119, 52), (199908947684553, 105)),
    ((281475234443951, 48), (1700910915584861, 105)), ((4503600991891279, 52), (-2035307001544235, 105)),
    ((4503601646352269, 52), (3619637318518211, 105)), ((2346063994063153, 51), (-255935022152143, 105)),
    ((4503601911227327, 52), (-1443871011569267, 104)), ((281475228273467, 48), (3312838287989293, 105)),
    ((4503600400981283, 52), (-73300376627081, 105)), ((7010825838228303, 52), (-74936079754785, 105)),
    ((7092120801929841, 52), (1875629902009747, 105)), ((3963591125353305, 51), (385484079316511, 105)),
    ((4374567898776429, 51), (-2860030763911359, 105)), ((1125900235084515, 50), (66781999410191, 102)),
    ((4503602497729545, 52), (3019505788868471, 105)), ((1948278385631155, 50), (-2993767659950127, 105)),
    ((4503602702503913, 52), (2057629038026447, 104)), ((1281535719850241, 50), (-1848959654249377, 105)),
    ((140737602684941, 47), (-231450382164383, 105)), ((562950368807473, 49), (-1568108956368087, 105)),
    ((295460336615457, 48), (-943038739406579, 103)), ((2839917516794773, 51), (-1014907493531227, 105)),
    ((4503601158829707, 52), (-2036747066964667, 105)), ((7306760645143097, 52), (3402410712122061, 105)),
    ((7455779754266419, 52), (2130927629567323, 105)), ((4555990448441885, 52), (-1908897822798309, 104))]

/-- an element as a pair of rationals -/
def lossP (l : List ((ℤ × ℕ) × (ℤ × ℕ))) (i : ℕ) : ℚ × ℚ :=
  let z := l.getD i ((0, 0), (0, 0))
  (z.1.1 / 2 ^ z.1.2, z.2.1 / 2 ^ z.2.2)

/-- the elements are pairs of floats with `|x_ℓ| ≤ u|x_h|` -/
theorem loss_pairs : ∀ i < 32, (rnQ 53 (lossP lossX i).1 = (lossP lossX i).1 ∧
    rnQ 53 (lossP lossX i).2 = (lossP lossX i).2 ∧ |(lossP lossX i).2| ≤ 1 / 2 ^ 53 * |(lossP lossX i).1|) ∧
    rnQ 53 (lossP lossY i).1 = (lossP lossY i).1 ∧ rnQ 53 (lossP lossY i).2 = (lossP lossY i).2 ∧
    |(lossP lossY i).2| ≤ 1 / 2 ^ 53 * |(lossP lossY i).1| := by
  decide +kernel

/-- the four floats of the lane miss the sum by more than `178u³ ∑|x_i y_i|` -/
theorem exLane_lossy : 178 / 2 ^ 159 *
    ∑ i ∈ Finset.range 32, |((lossP lossX i).1 + (lossP lossX i).2) * ((lossP lossY i).1 + (lossP lossY i).2)| <
    |(exLaneQ 53 (lossP lossX) (lossP lossY) 32).1 + (exLaneQ 53 (lossP lossX) (lossP lossY) 32).2.1 +
      (exLaneQ 53 (lossP lossX) (lossP lossY) 32).2.2.1 + (exLaneQ 53 (lossP lossX) (lossP lossY) 32).2.2.2 -
      ∑ i ∈ Finset.range 32, ((lossP lossX i).1 + (lossP lossX i).2) * ((lossP lossY i).1 + (lossP lossY i).2)| := by
  decide +kernel

end ExpansionBounds
