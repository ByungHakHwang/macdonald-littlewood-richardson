import QtSelection.Jack.Basis
import QtSelection.Jack.BaseChange
import QtSelection.Macdonald.Dominance
import QtSelection.Macdonald.OrthogonalTriangular
import QtSelection.Macdonald.Pairing
import QtSelection.Macdonald

/-!
# Macdonald polynomial regularity on the Jack path

The actual generic Macdonald basis satisfies the Gram equations of the local
orthogonalization. Comparing the two after their coefficient-field embeddings
proves regularity of each polynomial and identifies its Jack specialization.
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial _root_.QtSelection.Macdonald
open Macdonald.KernelJet (genericPairing)

variable {N d : ℕ}

local instance : LinearOrder (MonomialIndex N d) := MvPolynomial.lexLinearOrder N d

noncomputable local instance (i : MonomialIndex N d) : Fintype (LowerMonomial i) :=
  Fintype.ofFinite _

private def genericPolynomialCoordinates (h : d ≤ N) :
    MvPolynomial.symmetricHomogeneousSubmodule QTField (Fin N) d ≃ₗ[QTField]
      (d.Partition → QTField) :=
  (finiteHomogeneousEquiv N d).trans (parameterFreePowerBasis N d h QTField).equivFun

private theorem genericPolynomialCoordinates_monomial (h : d ≤ N) (i : MonomialIndex N d) :
    genericPolynomialCoordinates h (msymmVecBasis QTField N d i) =
      monomialCoordinates (algebraMap ℚ QTField) h i := by
  have hx : finiteHomogeneousEquiv N d (msymmVecBasis QTField N d i) =
      monomialBasis N d QTField i := by
    apply Subtype.ext
    exact (coe_msymmVecBasis QTField N d i).trans (coe_monomialBasis QTField i).symm
  funext rho
  change (parameterFreePowerBasis N d h QTField).equivFun
    (finiteHomogeneousEquiv N d (msymmVecBasis QTField N d i)) rho = _
  rw [hx, equivFun_monomialBasis]
  rfl

private theorem macdonaldPBasis_mem_span (i : MonomialIndex N d) :
    macdonaldPBasis N d i - msymmVecBasis QTField N d i ∈
      Submodule.span QTField (msymmVecBasis QTField N d '' Set.Iio i) := by
  rw [mem_span_msymmVecBasis_image_iff]
  change (↑(macdonaldPBasis N d i - msymmVecBasis QTField N d i) : MvPolynomial (Fin N) QTField) ∈
    Submodule.span QTField ((fun j : MonomialIndex N d ↦ msymmVec QTField j.1) ''
      {j | toLex (partitionVectorFinsupp j.1) < toLex (partitionVectorFinsupp i.1)})
  rw [image_msymmVec_lexLower, Submodule.coe_sub, coe_macdonaldPBasis, coe_msymmVecBasis]
  simpa only [i.2] using macdonaldP_sub_msymmVec_mem_span i.1

private theorem genericPairing_monomial_macdonaldP_zero (i : MonomialIndex N d)
    (j : LowerMonomial i) :
    finitePairing N d (msymmVecBasis QTField N d j.1) (macdonaldPBasis N d i) = 0 := by
  have hspan := span_Iio_le_of_triangular (msymmVecBasis QTField N d)
    (macdonaldPBasis N d) macdonaldPBasis_mem_span i
  have hmem : msymmVecBasis QTField N d j.1 ∈
      Submodule.span QTField (macdonaldPBasis N d '' Set.Iio i) :=
    hspan (Submodule.subset_span ⟨j.1, j.2, rfl⟩)
  have hle : Submodule.span QTField (macdonaldPBasis N d '' Set.Iio i) ≤
      LinearMap.ker ((finitePairing N d).flip (macdonaldPBasis N d i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change finitePairing N d (macdonaldPBasis N d k) (macdonaldPBasis N d i) = 0
    exact finitePairing_macdonaldPBasis_eq_zero_of_ne N d (ne_of_lt hk)
  simpa only [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply] using hle hmem

private def mapCoordinates {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (d.Partition → R) →ₛₗ[f] (d.Partition → S) where
  toFun := (f ∘ ·)
  map_add' x y := funext (fun k ↦ f.map_add (x k) (y k))
  map_smul' c x := funext (fun k ↦ f.map_mul c (x k))

private abbrev fieldMonomialCoordinates (h : d ≤ N) :=
  monomialCoordinates (algebraMap ℚ (RatFunc AlphaField)) h

private theorem toRatFunc_localMonomialCoordinates (h : d ≤ N) (i : MonomialIndex N d) :
    toRatFunc ∘ localMonomialCoordinates h i = fieldMonomialCoordinates h i := by
  change ((toRatFunc.comp coefficientInLocal).comp (algebraMap ℚ AlphaField)) ∘
    rationalMonomialCoordinates N d h i = _
  rw [Subsingleton.elim (((toRatFunc.comp coefficientInLocal).comp (algebraMap ℚ AlphaField)))
    (algebraMap ℚ (RatFunc AlphaField))]
  rfl

private theorem jackFieldMap_genericMonomial (h : d ≤ N) (i : MonomialIndex N d) :
    jackFieldMap ∘ genericPolynomialCoordinates h (msymmVecBasis QTField N d i) =
      fieldMonomialCoordinates h i := by
  rw [genericPolynomialCoordinates_monomial]
  change (jackFieldMap.comp (algebraMap ℚ QTField)) ∘ rationalMonomialCoordinates N d h i = _
  rw [Subsingleton.elim (jackFieldMap.comp (algebraMap ℚ QTField))
    (algebraMap ℚ (RatFunc AlphaField))]
  rfl

private def fieldPairing (d : ℕ) :
    LinearMap.BilinForm (RatFunc AlphaField) (d.Partition → RatFunc AlphaField) :=
  weightedPairing (powerSumPartNorm (deformedQ alpha) (deformedT AlphaField))

private theorem fieldPairing_map_generic (h : d ≤ N)
    (x y : MvPolynomial.symmetricHomogeneousSubmodule QTField (Fin N) d) :
    fieldPairing d (jackFieldMap ∘ genericPolynomialCoordinates h x)
      (jackFieldMap ∘ genericPolynomialCoordinates h y) =
        jackFieldMap (finitePairing N d x y) := by
  rw [finitePairing_apply]
  change _ = jackFieldMap (genericPairing N d (finiteHomogeneousEquiv N d x)
    (finiteHomogeneousEquiv N d y))
  rw [genericPairing_eq_weightedPairing_coordinates N d h, map_weightedPairing]
  have hf : jackFieldMap ∘ powerSumPartNorm (d := d) qParameter tParameter =
      powerSumPartNorm (deformedQ alpha) (deformedT AlphaField) :=
    funext jackFieldMap_powerSumPartNorm
  rw [hf]
  rfl

private theorem field_lowerGram_isUnit (h : d ≤ N) (i : MonomialIndex N d) :
    IsUnit (gramBlock (fieldPairing d)
      (fun j : LowerMonomial i ↦ fieldMonomialCoordinates h j.1)).det := by
  classical
  have hm : toRatFunc.mapMatrix
      (gramBlock (deformedPairing alpha d)
        (fun j : LowerMonomial i ↦ localMonomialCoordinates h j.1)) =
    gramBlock (fieldPairing d) (fun j : LowerMonomial i ↦ fieldMonomialCoordinates h j.1) := by
    ext j k
    change toRatFunc (deformedPairing alpha d (localMonomialCoordinates h j.1)
      (localMonomialCoordinates h k.1)) = _
    rw [toRatFunc_deformedPairing, toRatFunc_localMonomialCoordinates,
      toRatFunc_localMonomialCoordinates]
    rfl
  rw [← hm, ← RingHom.map_det]
  exact (isUnit_deformed_lowerGram h i).map toRatFunc

/-- The power coordinates of the local vector represent those of the actual generic
Macdonald polynomial under the parameter substitution. -/
private theorem toRatFunc_deformedCoordinates (h : d ≤ N) (i : MonomialIndex N d) :
    toRatFunc ∘ deformedCoordinates h i =
      jackFieldMap ∘ genericPolynomialCoordinates h (macdonaldPBasis N d i) := by
  classical
  let e := mapCoordinates (d := d) (toRatFunc (K := AlphaField))
  have hloc := map_orthogonalMonic toRatFunc e (deformedPairing alpha d) (fieldPairing d)
    (fun j : LowerMonomial i ↦ localMonomialCoordinates h j.1) (localMonomialCoordinates h i)
    (isUnit_deformed_lowerGram h i) (fun x y ↦ (toRatFunc_deformedPairing alpha x y).symm)
  change toRatFunc ∘ deformedCoordinates h i = orthogonalMonic (fieldPairing d)
    (fun j : LowerMonomial i ↦ toRatFunc ∘ localMonomialCoordinates h j.1)
    (toRatFunc ∘ localMonomialCoordinates h i) at hloc
  simp only [toRatFunc_localMonomialCoordinates] at hloc
  rw [hloc]
  symm
  apply eq_orthogonalMonic_of_sub_mem_span _ _ _ _ (field_lowerGram_isUnit h i)
  · let f := (mapCoordinates (d := d) jackFieldMap).comp (genericPolynomialCoordinates h).toLinearMap
    have hsubset : f '' Submodule.span QTField (msymmVecBasis QTField N d '' Set.Iio i) ⊆
      Submodule.span (RatFunc AlphaField)
        (Set.range (fun j : LowerMonomial i ↦ fieldMonomialCoordinates h j.1)) := by
      apply (Submodule.image_span_subset f _ _).mpr
      rintro _ ⟨j, hj, rfl⟩
      refine Submodule.subset_span ⟨⟨j, hj⟩, ?_⟩
      exact (jackFieldMap_genericMonomial h j).symm
    have hf := hsubset ⟨_, macdonaldPBasis_mem_span i, rfl⟩
    have hsub : f (macdonaldPBasis N d i - msymmVecBasis QTField N d i) =
        f (macdonaldPBasis N d i) - f (msymmVecBasis QTField N d i) := by
      apply eq_sub_of_add_eq
      rw [← f.map_add]
      congr 1
      apply Subtype.ext
      exact sub_add_cancel (_ : MvPolynomial (Fin N) QTField) _
    rw [hsub] at hf
    change jackFieldMap ∘ genericPolynomialCoordinates h (macdonaldPBasis N d i) -
      jackFieldMap ∘ genericPolynomialCoordinates h (msymmVecBasis QTField N d i) ∈ _ at hf
    rw [jackFieldMap_genericMonomial] at hf
    exact hf
  · intro j
    rw [← jackFieldMap_genericMonomial h j.1, fieldPairing_map_generic,
      genericPairing_monomial_macdonaldP_zero i j, map_zero]

/-- The actual Macdonald polynomial has a lift with coefficients regular at
the Jack point of the infinitesimal parameter. -/
theorem map_deformedP_toRatFunc (h : d ≤ N) (i : MonomialIndex N d) :
    MvPolynomial.map toRatFunc (deformedP h i) =
      MvPolynomial.map jackFieldMap (macdonaldP i.1) := by
  rw [deformedP, map_realizePower, toRatFunc_deformedCoordinates, ← map_realizePower]
  congr 1
  exact (realizePower_equivFun h (finiteHomogeneousEquiv N d (macdonaldPBasis N d i))).trans
    (coe_macdonaldPBasis N d i)

/-- The Jack and local lifts inherit monicity and lexicographic triangularity. -/
theorem isLexUnitriangular_deformedP (h : d ≤ N) (i : MonomialIndex N d) :
    PartitionDivision.Macdonald.IsLexUnitriangular (deformedP h i) i.1 := by
  let hf := PartitionDivision.Macdonald.isLexUnitriangular_macdonaldP i.1
  have hmap := map_deformedP_toRatFunc h i
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    apply MvPolynomial.map_injective _ toRatFunc_injective
    rw [map_rename, hmap, ← map_rename, hf.isSymmetric σ]
  · apply toRatFunc_injective
    rw [← coeff_map, hmap, coeff_map, hf.coeff_self, map_one, map_one]
  · intro j hj
    apply toRatFunc_injective
    rw [← coeff_map, hmap, coeff_map, hf.coeff_eq_zero_of_lt j hj, map_zero, map_zero]

theorem isLexUnitriangular_jackP (h : d ≤ N) (i : MonomialIndex N d) :
    PartitionDivision.Macdonald.IsLexUnitriangular (jackP h i) i.1 := by
  rw [← map_deformedP_residue]
  let hp := isLexUnitriangular_deformedP h i
  refine ⟨hp.isSymmetric.map residue, ?_, ?_⟩
  · rw [coeff_map, hp.coeff_self, map_one]
  · intro j hj
    rw [coeff_map, hp.coeff_eq_zero_of_lt j hj, map_zero]

/-- The specialized basis is orthogonal for the Jack power-sum scalar product. -/
theorem jackCoordinates_orthogonal (h : d ≤ N) (i j : MonomialIndex N d) (hij : i ≠ j) :
    jackPairing alpha d (jackCoordinates h i) (jackCoordinates h j) = 0 := by
  have hd : deformedPairing alpha d (deformedCoordinates h i) (deformedCoordinates h j) = 0 := by
    apply toRatFunc_injective
    rw [toRatFunc_deformedPairing, toRatFunc_deformedCoordinates h i,
      toRatFunc_deformedCoordinates h j]
    change fieldPairing d (jackFieldMap ∘ genericPolynomialCoordinates h (macdonaldPBasis N d i))
      (jackFieldMap ∘ genericPolynomialCoordinates h (macdonaldPBasis N d j)) = _
    rw [fieldPairing_map_generic h, finitePairing_macdonaldPBasis_eq_zero_of_ne N d hij,
      map_zero, map_zero]
  rw [← residue_deformedCoordinates h i, ← residue_deformedCoordinates h j,
    ← residue_deformedPairing, hd, map_zero]

end QtSelection.Jack
