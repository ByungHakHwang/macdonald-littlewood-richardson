import QtSelection.Jack.MacdonaldBasis
import QtSelection.Macdonald.KernelJet.SchurMatrix
import QtSelection.Macdonald.StructureDerivative.BasisJet

/-!
# Regularity of the Jack basis at α = 1

The power-sum weights are polynomials in α. The lower monomial Gram
determinants do not vanish at α = 1, so the same projection that
defines the generic Jack polynomials specializes to the Hall projection.
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Jack

open Finset MvPolynomial TauCeti _root_.QtSelection.Macdonald
open QtSelection.Macdonald.KernelJet
open PartitionDivision.Macdonald (IsLexUnitriangular lexKey_lt_iff schurVec)

private def alphaOneDenominators : Submonoid ℚ[X] :=
  (nonZeroDivisors ℚ).comap (Polynomial.evalRingHom 1)

/-- Coefficients rational in α and regular at α = 1. -/
abbrev AlphaOneLocal := Localization alphaOneDenominators

private theorem mem_alphaOneDenominators (p : ℚ[X]) :
    p ∈ alphaOneDenominators ↔ p.eval 1 ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero

/-- Residue of a coefficient regular at α = 1. -/
def alphaOneResidue : AlphaOneLocal →+* ℚ :=
  IsLocalization.lift (M := alphaOneDenominators) (g := Polynomial.evalRingHom 1) fun s ↦
    isUnit_iff_ne_zero.mpr ((mem_alphaOneDenominators s.1).mp s.2)

@[simp] theorem alphaOneResidue_algebraMap (p : ℚ[X]) :
    alphaOneResidue (algebraMap ℚ[X] AlphaOneLocal p) = p.eval 1 := by
  rw [alphaOneResidue, IsLocalization.lift_eq]
  rfl

private theorem alphaOneField_unit (s : alphaOneDenominators) :
    IsUnit (algebraMap ℚ[X] AlphaField s.1) :=
  isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero fun h ↦
    (mem_alphaOneDenominators s.1).mp s.2 (by simp [h]))

/-- The inclusion of regular coefficients into the generic Jack coefficient field. -/
def alphaOneToField : AlphaOneLocal →+* AlphaField :=
  IsLocalization.lift alphaOneField_unit

@[simp] theorem alphaOneToField_algebraMap (p : ℚ[X]) :
    alphaOneToField (algebraMap ℚ[X] AlphaOneLocal p) = algebraMap ℚ[X] AlphaField p :=
  IsLocalization.lift_eq alphaOneField_unit p

theorem alphaOneToField_injective : Function.Injective alphaOneToField := by
  apply (IsLocalization.lift_injective_iff alphaOneField_unit).mpr
  intro x y
  have h := IsLocalization.injective (S := AlphaOneLocal)
    (show alphaOneDenominators ≤ nonZeroDivisors ℚ[X] from fun p hp ↦
      mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦
        (mem_alphaOneDenominators p).mp hp (by simp [h]))
  rw [h.eq_iff, (RatFunc.algebraMap_injective ℚ).eq_iff]

private theorem alphaOne_isUnit_of_residue_ne_zero (x : AlphaOneLocal)
    (hx : alphaOneResidue x ≠ 0) : IsUnit x := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj alphaOneDenominators x
  have hne : a.eval 1 ≠ 0 := by
    intro ha
    have h := congrArg alphaOneResidue hab
    simp only [map_mul, alphaOneResidue_algebraMap, ha] at h
    exact mul_ne_zero hx ((mem_alphaOneDenominators _).mp b.2) h
  have hu := IsLocalization.map_units AlphaOneLocal
    (⟨a, (mem_alphaOneDenominators _).mpr hne⟩ : alphaOneDenominators)
  exact isUnit_of_mul_isUnit_left (hab ▸ hu)

variable {N d : ℕ}

local instance : LinearOrder (MonomialIndex N d) := MvPolynomial.lexLinearOrder N d

noncomputable local instance (i : MonomialIndex N d) : Fintype (LowerMonomial i) :=
  Fintype.ofFinite _

private def alphaOneConstant : ℚ →+* AlphaOneLocal :=
  (algebraMap ℚ[X] AlphaOneLocal).comp Polynomial.C

private def alphaOneParameter : AlphaOneLocal :=
  algebraMap ℚ[X] AlphaOneLocal Polynomial.X

private abbrev alphaOneMonomial (h : d ≤ N) :=
  monomialCoordinates alphaOneConstant h

private abbrev rationalMonomial (h : d ≤ N) := rationalMonomialCoordinates N d h

private def alphaOneWeight (rho : d.Partition) : AlphaOneLocal :=
  (partitionMultiplicityFactor rho : AlphaOneLocal) * alphaOneParameter ^ rho.parts.card

private abbrev alphaOnePairing (d : ℕ) :
    LinearMap.BilinForm AlphaOneLocal (d.Partition → AlphaOneLocal) :=
  weightedPairing alphaOneWeight

private theorem alphaOneResidue_monomial (h : d ≤ N) (i : MonomialIndex N d) :
    alphaOneResidue ∘ alphaOneMonomial h i = rationalMonomial h i := by
  funext rho
  simp [monomialCoordinates, alphaOneConstant]

private theorem alphaOneToField_monomial (h : d ≤ N) (i : MonomialIndex N d) :
    alphaOneToField ∘ alphaOneMonomial h i = jackMonomialCoordinates h i := by
  change ((alphaOneToField.comp alphaOneConstant) ∘ rationalMonomial h i) =
    ((algebraMap ℚ AlphaField) ∘ rationalMonomial h i)
  rw [Subsingleton.elim (alphaOneToField.comp alphaOneConstant) (algebraMap ℚ AlphaField)]

private theorem alphaOneResidue_pairing (x y : d.Partition → AlphaOneLocal) :
    alphaOneResidue (alphaOnePairing d x y) =
      jackPairing (1 : ℚ) d (alphaOneResidue ∘ x) (alphaOneResidue ∘ y) := by
  have hw : alphaOneResidue ∘ (alphaOneWeight (d := d)) = jackPartNorm (1 : ℚ) := by
    funext rho
    simp [alphaOneWeight, alphaOneParameter, jackPartNorm]
  rw [map_weightedPairing, hw, jackPairing]

private theorem alphaOneToField_pairing (x y : d.Partition → AlphaOneLocal) :
    alphaOneToField (alphaOnePairing d x y) =
      jackPairing alpha d (alphaOneToField ∘ x) (alphaOneToField ∘ y) := by
  have hw : alphaOneToField ∘ (alphaOneWeight (d := d)) = jackPartNorm alpha := by
    funext rho
    simp [alphaOneWeight, alphaOneParameter, jackPartNorm, alpha, RatFunc.algebraMap_X]
  rw [map_weightedPairing, hw, jackPairing]

private theorem isUnit_one_lowerGram (h : d ≤ N) (i : MonomialIndex N d) :
    IsUnit (gramBlock (jackPairing (1 : ℚ) d)
      (fun j : LowerMonomial i ↦ rationalMonomial h j.1)).det := by
  classical
  let c := fun j : LowerMonomial i ↦ rationalMonomial h j.1
  have hc : LinearIndependent ℚ c :=
    (linearIndependent_rationalMonomialCoordinates h).comp Subtype.val Subtype.val_injective
  have hp (rho : d.Partition) : 0 < jackPartNorm (1 : ℚ) rho := by
    simp only [jackPartNorm, one_pow, mul_one, Nat.cast_pos]
    unfold partitionMultiplicityFactor
    refine Finset.prod_pos fun r hr ↦ mul_pos ?_ (Nat.factorial_pos _)
    exact pow_pos (Finset.mem_Icc.mp hr).1 _
  have hG := weightedGram_det_ne_zero_of_pos c hc _ hp
  apply isUnit_iff_ne_zero.mpr
  convert hG using 1
  congr 1
  ext j k
  simp only [gramBlock, jackPairing, weightedPairing_apply, weightedGram, c]
  ac_rfl

private theorem isUnit_alphaOne_lowerGram (h : d ≤ N) (i : MonomialIndex N d) :
    IsUnit (gramBlock (alphaOnePairing d)
      (fun j : LowerMonomial i ↦ alphaOneMonomial h j.1)).det := by
  classical
  apply alphaOne_isUnit_of_residue_ne_zero
  rw [RingHom.map_det]
  have hm : alphaOneResidue.mapMatrix
      (gramBlock (alphaOnePairing d) (fun j : LowerMonomial i ↦ alphaOneMonomial h j.1)) =
    gramBlock (jackPairing (1 : ℚ) d) (fun j : LowerMonomial i ↦ rationalMonomial h j.1) := by
    ext j k
    change alphaOneResidue (alphaOnePairing d (alphaOneMonomial h j.1)
      (alphaOneMonomial h k.1)) = _
    rw [alphaOneResidue_pairing, alphaOneResidue_monomial, alphaOneResidue_monomial]
    rfl
  rw [hm]
  exact (isUnit_one_lowerGram h i).ne_zero

private def alphaOneCoordinates (h : d ≤ N) (i : MonomialIndex N d) :
    d.Partition → AlphaOneLocal := by
  classical
  exact orthogonalMonic (alphaOnePairing d)
    (fun j : LowerMonomial i ↦ alphaOneMonomial h j.1) (alphaOneMonomial h i)

private def mapPowerCoordinates {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (d.Partition → R) →ₛₗ[f] (d.Partition → S) where
  toFun := (f ∘ ·)
  map_add' x y := funext (fun k ↦ f.map_add (x k) (y k))
  map_smul' c x := funext (fun k ↦ f.map_mul c (x k))

private theorem alphaOneToField_coordinates (h : d ≤ N) (i : MonomialIndex N d) :
    alphaOneToField ∘ alphaOneCoordinates h i = jackCoordinates h i := by
  classical
  have hm := map_orthogonalMonic alphaOneToField (mapPowerCoordinates alphaOneToField)
    (alphaOnePairing d) (jackPairing alpha d) (fun j : LowerMonomial i ↦ alphaOneMonomial h j.1)
    (alphaOneMonomial h i) (isUnit_alphaOne_lowerGram h i)
    (fun x y ↦ (alphaOneToField_pairing x y).symm)
  change alphaOneToField ∘ alphaOneCoordinates h i = orthogonalMonic (jackPairing alpha d)
    (fun j : LowerMonomial i ↦ alphaOneToField ∘ alphaOneMonomial h j.1)
    (alphaOneToField ∘ alphaOneMonomial h i) at hm
  simpa only [alphaOneToField_monomial, jackCoordinates] using hm

/-- The Jack polynomial lifted to coefficients regular at α = 1. -/
def jackPAtOne (h : d ≤ N) (i : MonomialIndex N d) : MvPolynomial (Fin N) AlphaOneLocal :=
  realizePower N (alphaOneCoordinates h i)

theorem map_jackPAtOne_toField (h : d ≤ N) (i : MonomialIndex N d) :
    MvPolynomial.map alphaOneToField (jackPAtOne h i) = jackP h i := by
  rw [jackPAtOne, map_realizePower, alphaOneToField_coordinates, jackP]

theorem isLexUnitriangular_jackPAtOne (h : d ≤ N) (i : MonomialIndex N d) :
    IsLexUnitriangular (jackPAtOne h i) i.1 := by
  let hf := isLexUnitriangular_jackP h i
  have hmap := map_jackPAtOne_toField h i
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    apply MvPolynomial.map_injective _ alphaOneToField_injective
    rw [map_rename, hmap, hf.isSymmetric σ]
  · apply alphaOneToField_injective
    rw [← coeff_map, hmap, hf.coeff_self, map_one]
  · intro j hj
    apply alphaOneToField_injective
    rw [← coeff_map, hmap, hf.coeff_eq_zero_of_lt j hj, map_zero]

private theorem originKernelCoordinates_eq_one (N d : ℕ) :
    kernelCoordinates (0 : ℚ) 0 N d = 1 := by
  classical
  apply polynomialOfMatrix_injective
  rw [polynomialOfMatrix_kernelCoordinates, ← sumAlgEquiv_symm_macdonaldKernel,
    macdonaldKernel_zero_zero_eq_schur]
  simp only [map_sum, map_mul, sumAlgEquiv_symm_map_C, sumAlgEquiv_symm_C_eq_rename]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun μ : d.Partition ↦
    μ.parts.card ≤ Fintype.card (Fin N))]
  have hz : ∑ μ : {μ : d.Partition // ¬μ.parts.card ≤ Fintype.card (Fin N)},
      rename Sum.inl (schurPoly (Fin N) ℚ μ.1) *
        rename Sum.inr (schurPoly (Fin N) ℚ μ.1) = 0 := by
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hh : schurPoly (Fin N) ℚ μ.1 = 0 :=
      (schurPoly_eq_zero_iff μ.1).mpr (by
        rw [YoungDiagram.colLen_zero_ofPartition]
        exact not_le.mp μ.2)
    rw [hh, map_zero, map_zero, zero_mul]
  rw [hz, add_zero]
  simp only [polynomialOfMatrix, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true]

private theorem powerSumPartNorm_zero_zero_eq_jackPartNorm_one {d : ℕ} (p : d.Partition) :
    powerSumPartNorm (0 : ℚ) 0 p = jackPartNorm 1 p := by
  rw [powerSumPartNorm_eq_multiplicityFactor_mul, jackPartNorm, one_pow, mul_one]
  have hf : p.parts.map (fun r ↦ (1 - (0 : ℚ) ^ r) / (1 - (0 : ℚ) ^ r)) =
      p.parts.map (fun _ ↦ (1 : ℚ)) := by
    apply Multiset.map_congr rfl
    intro r hr
    have hpos : r ≠ 0 := (p.parts_pos hr).ne'
    simp [zero_pow hpos]
  rw [hf]
  simp

private theorem originMacdonaldPairing_schurBasis {N d : ℕ} (i j : SchurIndex N d) :
    MvPolynomial.macdonaldPairing
      (isUnit_det_macdonaldGFamily_zero_zero (σ := Fin N) (R := ℚ) (n := d))
      (schurPolyBasis (Fin N) ℚ d i) (schurPolyBasis (Fin N) ℚ d j) =
        (1 : Matrix (SchurIndex N d) (SchurIndex N d) ℚ) i j := by
  have h := schurGram_mul_kernelCoordinates
    (isUnit_det_macdonaldGFamily_zero_zero (σ := Fin N) (R := ℚ) (n := d))
  rw [originKernelCoordinates_eq_one, mul_one] at h
  exact congrArg (fun g : Matrix (SchurIndex N d) (SchurIndex N d) ℚ ↦ g i j) h

/-- At α = 1 the Schur basis is orthonormal for the Jack pairing in power coordinates. -/
private theorem jackPairing_one_schurBasis {N d : ℕ} (h : d ≤ N) (i j : SchurIndex N d) :
    jackPairing (1 : ℚ) d
      ((parameterFreePowerBasis N d h ℚ).equivFun (schurPolyBasis (Fin N) ℚ d i))
      ((parameterFreePowerBasis N d h ℚ).equivFun (schurPolyBasis (Fin N) ℚ d j)) =
        (1 : Matrix (SchurIndex N d) (SchurIndex N d) ℚ) i j := by
  have hpair := macdonaldPairing_eq_weightedPairing_repr N d h (0 : ℚ) 0
    (fun r ↦ by simp [zero_pow (Nat.succ_ne_zero r)])
    (fun r ↦ by simp [zero_pow (Nat.succ_ne_zero r)])
    isUnit_det_macdonaldGFamily_zero_zero
    (schurPolyBasis (Fin N) ℚ d i) (schurPolyBasis (Fin N) ℚ d j)
  have hnorm : (powerSumPartNorm (0 : ℚ) 0 : d.Partition → ℚ) = jackPartNorm 1 :=
    funext powerSumPartNorm_zero_zero_eq_jackPartNorm_one
  rw [hnorm, originMacdonaldPairing_schurBasis] at hpair
  exact hpair.symm

private def schurIndexOfMonomial {N d : ℕ} (i : MonomialIndex N d) : SchurIndex N d :=
  ⟨(PartitionDivision.Macdonald.youngDiagram i.1).toPartition
      ((card_youngDiagram_eq_partitionVectorDegree i.1).trans i.2), by
    rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_toPartition,
      Fintype.card_fin]
    exact PartitionDivision.Macdonald.colLen_zero_youngDiagram_le i.1⟩

private theorem schurIndexOfMonomial_injective {N d : ℕ} :
    Function.Injective (schurIndexOfMonomial (N := N) (d := d)) := by
  intro i j h
  have h' := congrArg (fun v : SchurIndex N d ↦
    partitionVectorOfDiagram N (YoungDiagram.ofPartition v.1)) h
  change partitionVectorOfDiagram N (YoungDiagram.ofPartition
      ((PartitionDivision.Macdonald.youngDiagram i.1).toPartition
        ((card_youngDiagram_eq_partitionVectorDegree i.1).trans i.2))) =
    partitionVectorOfDiagram N (YoungDiagram.ofPartition
      ((PartitionDivision.Macdonald.youngDiagram j.1).toPartition
        ((card_youngDiagram_eq_partitionVectorDegree j.1).trans j.2))) at h'
  simp only [YoungDiagram.ofPartition_toPartition, partitionIndex_youngDiagram] at h'
  exact Subtype.ext h'

private theorem coe_schurPolyBasis_schurIndexOfMonomial {N d : ℕ} (i : MonomialIndex N d) :
    (schurPolyBasis (Fin N) ℚ d (schurIndexOfMonomial i) : MvPolynomial (Fin N) ℚ) =
      PartitionDivision.Macdonald.schurVec ℚ i.1 := by
  rw [coe_schurPolyBasis, schurPoly_eq_rename, rename_diagramSchurPoly]
  change diagramSchurPoly N ℚ (YoungDiagram.ofPartition
    ((PartitionDivision.Macdonald.youngDiagram i.1).toPartition
      ((card_youngDiagram_eq_partitionVectorDegree i.1).trans i.2))) = _
  rw [YoungDiagram.ofPartition_toPartition, PartitionDivision.Macdonald.schurVec]

private theorem repr_monomialBasis_eq_coeff
    (x : TauCeti.symmetricHomogeneousSubmodule (Fin N) ℚ d) (j : MonomialIndex N d) :
    (monomialBasis N d ℚ).repr x j = x.1.coeff (partitionVectorFinsupp j.1) := by
  classical
  let b := monomialBasis N d ℚ
  let φ := (MvPolynomial.lcoeff ℚ (partitionVectorFinsupp j.1)).comp
    (TauCeti.symmetricHomogeneousSubmodule (Fin N) ℚ d).subtype
  have hφ : b.coord j = φ := by
    apply b.ext
    intro k
    change b.repr (b k) j = (↑(b k) : MvPolynomial (Fin N) ℚ).coeff _
    rw [Module.Basis.repr_self_apply, coe_monomialBasis, coeff_msymmVec_partitionVectorFinsupp]
    simp only [Subtype.ext_iff, eq_comm]
  exact DFunLike.congr_fun hφ x

private def schurOneCoordinates (h : d ≤ N) (i : MonomialIndex N d) : d.Partition → ℚ :=
  (parameterFreePowerBasis N d h ℚ).equivFun (schurPolyBasis (Fin N) ℚ d (schurIndexOfMonomial i))

private theorem schurOne_sub_mem_span (h : d ≤ N) (i : MonomialIndex N d) :
    schurOneCoordinates h i - rationalMonomial h i ∈
      Submodule.span ℚ (rationalMonomial h '' Set.Iio i) := by
  let s := schurPolyBasis (Fin N) ℚ d (schurIndexOfMonomial i)
  let b := monomialBasis N d ℚ
  have hs : s - b i ∈ Submodule.span ℚ (b '' Set.Iio i) := by
    rw [b.mem_span_image]
    intro j hj
    by_contra! hji
    change ¬ j < i at hji
    have hcoeff : (b.repr (s - b i)) j ≠ 0 := Finsupp.mem_support_iff.mp hj
    apply hcoeff
    rw [repr_monomialBasis_eq_coeff, Submodule.coe_sub,
      coe_schurPolyBasis_schurIndexOfMonomial, coe_monomialBasis,
      MvPolynomial.coeff_sub, coeff_msymmVec_partitionVectorFinsupp]
    by_cases he : j = i
    · subst j
      simp [(isLexUnitriangular_schurVec_rat i.1).coeff_self]
    · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt hji) (Ne.symm he)
      have hlex := (lexKey_lt_iff i.1 j.1).mpr hlt
      have hne : j.1 ≠ i.1 := fun e ↦ he (Subtype.ext e)
      simp [(isLexUnitriangular_schurVec_rat i.1).coeff_eq_zero_of_lt j.1 hlex, hne]
  let e := (parameterFreePowerBasis N d h ℚ).equivFun
  have hm := Submodule.mem_map_of_mem (f := e.toLinearMap) hs
  rw [Submodule.map_span, Set.image_image] at hm
  simpa only [LinearEquiv.coe_coe, b, s, e, map_sub, schurOneCoordinates,
    rationalMonomialCoordinates] using hm

private theorem jackPairing_one_monomial_schur_zero (h : d ≤ N) (i : MonomialIndex N d)
    (j : LowerMonomial i) :
    jackPairing (1 : ℚ) d (rationalMonomial h j.1) (schurOneCoordinates h i) = 0 := by
  have hspan := span_Iio_le_of_triangular (rationalMonomial h) (schurOneCoordinates h)
    (schurOne_sub_mem_span h) i
  have hle : Submodule.span ℚ (schurOneCoordinates h '' Set.Iio i) ≤
      LinearMap.ker ((jackPairing (1 : ℚ) d).flip (schurOneCoordinates h i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change jackPairing (1 : ℚ) d (schurOneCoordinates h k) (schurOneCoordinates h i) = 0
    rw [schurOneCoordinates, schurOneCoordinates, jackPairing_one_schurBasis]
    exact Matrix.one_apply_ne ((schurIndexOfMonomial_injective).ne (ne_of_lt hk))
  exact hle (hspan (Submodule.subset_span ⟨j.1, j.2, rfl⟩))

private theorem alphaOneResidue_coordinates (h : d ≤ N) (i : MonomialIndex N d) :
    alphaOneResidue ∘ alphaOneCoordinates h i = schurOneCoordinates h i := by
  classical
  have hm := map_orthogonalMonic alphaOneResidue (mapPowerCoordinates alphaOneResidue)
    (alphaOnePairing d) (jackPairing (1 : ℚ) d) (fun j : LowerMonomial i ↦ alphaOneMonomial h j.1)
    (alphaOneMonomial h i) (isUnit_alphaOne_lowerGram h i)
    (fun x y ↦ (alphaOneResidue_pairing x y).symm)
  change alphaOneResidue ∘ alphaOneCoordinates h i = orthogonalMonic (jackPairing (1 : ℚ) d)
    (fun j : LowerMonomial i ↦ alphaOneResidue ∘ alphaOneMonomial h j.1)
    (alphaOneResidue ∘ alphaOneMonomial h i) at hm
  simp only [alphaOneResidue_monomial] at hm
  rw [hm]
  symm
  apply eq_orthogonalMonic_of_sub_mem_span _ _ _ _ (isUnit_one_lowerGram h i)
  · have heq : Set.range (fun j : LowerMonomial i ↦ rationalMonomial h j.1) =
        rationalMonomial h '' Set.Iio i := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, j.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, hj⟩, rfl⟩
    rw [heq]
    exact schurOne_sub_mem_span h i
  · exact jackPairing_one_monomial_schur_zero h i

/-- At α = 1 the regular Jack family specializes to the actual Schur polynomials. -/
theorem map_jackPAtOne_residue (h : d ≤ N) (i : MonomialIndex N d) :
    MvPolynomial.map alphaOneResidue (jackPAtOne h i) = schurVec ℚ i.1 := by
  rw [jackPAtOne, map_realizePower, alphaOneResidue_coordinates, schurOneCoordinates,
    realizePower_equivFun, coe_schurPolyBasis_schurIndexOfMonomial]

end QtSelection.Jack
