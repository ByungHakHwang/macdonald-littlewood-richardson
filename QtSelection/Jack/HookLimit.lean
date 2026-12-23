module

public import QtSelection.Jack.Embedding
public import QtSelection.Jack.LocalPairing
import Mathlib.Tactic.Positivity

/-!
# The Jack limit of Macdonald hook products

After canceling the common factor of the deformation parameter, both normalized
hook factors have nonzero residues for indeterminate α. Their ratio is therefore
a unit of the local ring, so specialization works for signed products.
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace QtSelection.Jack

/-- The lower Jack hook length at an indeterminate parameter. -/
def jackLowerFactor (h : Hook) : JackField :=
  (RatFunc.X : JackField) * (h.1 : JackField) + (h.2 : JackField) + 1

/-- The upper Jack hook length at an indeterminate parameter. -/
def jackUpperFactor (h : Hook) : JackField :=
  (RatFunc.X : JackField) * ((h.1 : JackField) + 1) + (h.2 : JackField)

theorem jackLowerFactor_ne_zero (h : Hook) : jackLowerFactor h ≠ 0 := by
  let p : ℚ[X] := Polynomial.X * Polynomial.C (h.1 : ℚ) + Polynomial.C ((h.2 : ℚ) + 1)
  have hmap : algebraMap ℚ[X] JackField p = jackLowerFactor h := by
    simp [p, jackLowerFactor, add_assoc]
  rw [← hmap]
  apply RatFunc.algebraMap_ne_zero
  intro he
  have hc := congrArg (fun f : ℚ[X] => f.coeff 0) he
  have hn : (h.2 : ℚ) + 1 ≠ 0 := by positivity
  exact hn (by simpa [p] using hc)

theorem jackUpperFactor_ne_zero (h : Hook) : jackUpperFactor h ≠ 0 := by
  let p : ℚ[X] := Polynomial.C ((h.1 : ℚ) + 1) * Polynomial.X + Polynomial.C (h.2 : ℚ)
  have hmap : algebraMap ℚ[X] JackField p = jackUpperFactor h := by
    simp [p, jackUpperFactor, mul_comm]
  rw [← hmap]
  apply RatFunc.algebraMap_ne_zero
  intro he
  have hc := congrArg (fun f : ℚ[X] => f.coeff 1) he
  have hn : (h.1 : ℚ) + 1 ≠ 0 := by positivity
  exact hn (by simpa [p, Polynomial.coeff_C_mul] using hc)

/-- The lower-to-upper Jack hook ratio. -/
def jackHookRatio (h : Hook) : JackField :=
  jackLowerFactor h / jackUpperFactor h

/-- The polynomial denominator of the normalized hook ratio is regular at zero. -/
theorem upperDeformation_mem_regularDenominators (h : Hook) :
    upperDeformation (RatFunc.X : JackField) h ∈ regularDenominators JackField := by
  rw [mem_regularDenominators, upperDeformation_coeff_zero]
  exact jackUpperFactor_ne_zero h

/-- The hook ratio along the Jack deformation, after canceling the common parameter. -/
def regularHookRatio (h : Hook) : LocalRing JackField :=
  IsLocalization.mk' (LocalRing JackField) (lowerDeformation RatFunc.X h)
    ⟨upperDeformation RatFunc.X h, upperDeformation_mem_regularDenominators h⟩

@[simp]
theorem residue_regularHookRatio (h : Hook) : residue (regularHookRatio h) = jackHookRatio h := by
  rw [regularHookRatio, residue_fraction]
  simp [jackHookRatio, jackLowerFactor, jackUpperFactor]

theorem toRatFunc_regularHookRatio (h : Hook) :
    toRatFunc (regularHookRatio h) = jackFieldMap (hookRatio h) := by
  rw [regularHookRatio, toRatFunc_fraction, hookRatio, map_div₀, hookLower, hookUpper,
    jackFieldMap_algebraMap, jackFieldMap_algebraMap, deformation_lower, deformation_upper]
  simp only [map_neg, map_mul, ← neg_mul]
  exact (mul_div_mul_left _ _
    (neg_ne_zero.mpr (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero))).symm

/-- The normalized hook ratio is a unit, including for negative exponents. -/
def localHookRatio (h : Hook) : (LocalRing JackField)ˣ :=
  (isUnit_of_residue_ne_zero (regularHookRatio h) (by
    rw [residue_regularHookRatio]
    exact div_ne_zero (jackLowerFactor_ne_zero h) (jackUpperFactor_ne_zero h))).unit

@[simp]
theorem coe_localHookRatio (h : Hook) :
    (localHookRatio h : LocalRing JackField) = regularHookRatio h :=
  IsUnit.unit_spec _

/-- A signed hook product over the local deformation ring. -/
def localHookProduct (β : Hook →₀ ℤ) : (LocalRing JackField)ˣ :=
  β.prod fun h n ↦ localHookRatio h ^ n

/-- The corresponding signed product of the Jack hook ratios. -/
def jackHookProduct (β : Hook →₀ ℤ) : JackField :=
  β.prod fun h n ↦ jackHookRatio h ^ n

private theorem map_localHookProduct {K : Type*} [Field K]
    (f : LocalRing JackField →+* K) (β : Hook →₀ ℤ) :
    f (localHookProduct β : LocalRing JackField) =
      β.prod (fun h n ↦ f (regularHookRatio h) ^ n) := by
  let F := Units.map f.toMonoidHom
  change ((F (localHookProduct β) : Kˣ) : K) = _
  simp only [localHookProduct, Finsupp.prod, map_prod, map_zpow, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro h _
  rw [Units.val_zpow_eq_zpow_val]
  change f (localHookRatio h : LocalRing JackField) ^ β h = _
  rw [coe_localHookRatio]

/-- The regular hook product represents the image of the original rational hook product. -/
theorem toRatFunc_localHookProduct (β : Hook →₀ ℤ) :
    toRatFunc (localHookProduct β : LocalRing JackField) = jackFieldMap (hookProduct β) := by
  rw [map_localHookProduct]
  simp [hookProduct, Finsupp.prod, map_prod, map_zpow₀, toRatFunc_regularHookRatio]

/-- The residue of the normalized Macdonald hook product is the Jack hook product. -/
theorem residue_localHookProduct (β : Hook →₀ ℤ) :
    residue (localHookProduct β : LocalRing JackField) = jackHookProduct β := by
  rw [map_localHookProduct]
  simp [jackHookProduct, Finsupp.prod]

theorem jackHookProduct_ne_zero (β : Hook →₀ ℤ) : jackHookProduct β ≠ 0 := by
  rw [← residue_localHookProduct]
  exact ((localHookProduct β).isUnit.map residue).ne_zero

@[simp]
theorem jackHookProduct_zero : jackHookProduct 0 = 1 := by
  simp [jackHookProduct]

@[simp]
theorem jackHookProduct_single (h : Hook) (n : ℤ) :
    jackHookProduct (Finsupp.single h n) = jackHookRatio h ^ n := by
  simp [jackHookProduct, Finsupp.prod_single_index]

theorem jackHookProduct_add (left right : Hook →₀ ℤ) :
    jackHookProduct (left + right) = jackHookProduct left * jackHookProduct right :=
  Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) fun h a b ↦
    zpow_add₀ (div_ne_zero (jackLowerFactor_ne_zero h) (jackUpperFactor_ne_zero h)) a b

theorem jackHookProduct_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Hook →₀ ℤ) :
    jackHookProduct (∑ i ∈ s, f i) = ∏ i ∈ s, jackHookProduct (f i) :=
  (Finsupp.prod_finsetSum_index (fun _ ↦ zpow_zero _) fun h a b ↦
    zpow_add₀ (div_ne_zero (jackLowerFactor_ne_zero h) (jackUpperFactor_ne_zero h)) a b).symm

theorem jackHookProduct_sub (left right : Hook →₀ ℤ) :
    jackHookProduct (left - right) = jackHookProduct left / jackHookProduct right := by
  apply (eq_div_iff_mul_eq (jackHookProduct_ne_zero right)).2
  rw [← jackHookProduct_add, sub_add_cancel]

/-- A regular rational function equal to a Macdonald hook product specializes to the
corresponding Jack hook product. -/
theorem residue_eq_jackHookProduct {f : LocalRing JackField} {β : Hook →₀ ℤ}
    (hf : toRatFunc f = jackFieldMap (hookProduct β)) : residue f = jackHookProduct β := by
  have h := toRatFunc_injective (hf.trans (toRatFunc_localHookProduct β).symm)
  rw [h, residue_localHookProduct]

end QtSelection.Jack
