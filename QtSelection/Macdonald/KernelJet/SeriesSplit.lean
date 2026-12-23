import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Collecting first-order coefficients of a formal power series

The projection to the two coefficients of each dual number commutes with the
Cauchy product. This lets us differentiate a finite product of series using the
ordinary product rule in a square-zero extension.
-/

namespace QtSelection.Macdonald.KernelJet

open Finset TrivSqZeroExt

variable {A : Type*} [CommRing A]

private noncomputable def seriesPair (F : PowerSeries (DualNumber A)) :
    DualNumber (PowerSeries A) :=
  ⟨PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).fst,
    PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).snd⟩

private theorem seriesPair_fst (F : PowerSeries (DualNumber A)) :
    (seriesPair F).fst = PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).fst :=
  rfl

private theorem seriesPair_snd (F : PowerSeries (DualNumber A)) :
    (seriesPair F).snd = PowerSeries.mk fun n ↦ (PowerSeries.coeff n F).snd :=
  rfl

/-- View a series with dual-number coefficients as a dual number of series. -/
noncomputable def splitDualSeries : PowerSeries (DualNumber A) →+* DualNumber (PowerSeries A) where
  toFun := seriesPair
  map_zero' := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n <;>
      simp [seriesPair_fst, seriesPair_snd]
  map_one' := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
    · by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn, seriesPair_fst]
    · by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn, seriesPair_snd]
  map_add' F G := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
    · simp only [fst_add, seriesPair_fst, PowerSeries.coeff_mk, map_add]
    · simp only [snd_add, seriesPair_snd, PowerSeries.coeff_mk, map_add]
  map_mul' F G := by
    apply TrivSqZeroExt.ext <;> apply PowerSeries.ext <;> intro n
    · simp only [fst_mul, seriesPair_fst, PowerSeries.coeff_mk, PowerSeries.coeff_mul, fst_sum]
    · simp only [DualNumber.snd_mul, seriesPair_fst, seriesPair_snd, PowerSeries.coeff_mk,
        PowerSeries.coeff_mul, snd_sum, sum_add_distrib, map_add]

@[simp]
theorem coeff_splitDualSeries_fst (F : PowerSeries (DualNumber A)) (n : ℕ) :
    PowerSeries.coeff n (splitDualSeries F).fst = (PowerSeries.coeff n F).fst := by
  change PowerSeries.coeff n (seriesPair F).fst = _
  rw [seriesPair_fst, PowerSeries.coeff_mk]

@[simp]
theorem coeff_splitDualSeries_snd (F : PowerSeries (DualNumber A)) (n : ℕ) :
    PowerSeries.coeff n (splitDualSeries F).snd = (PowerSeries.coeff n F).snd := by
  change PowerSeries.coeff n (seriesPair F).snd = _
  rw [seriesPair_snd, PowerSeries.coeff_mk]

end QtSelection.Macdonald.KernelJet
