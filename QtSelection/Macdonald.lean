import PartitionDivision.Division.Main
import PartitionDivision.Division.SchurSpecialization

/-!
# Specializations of finite-variable Macdonald structure coefficients

The generic basis is the monic eigenbasis from PartitionDivisionLean. We lift its coordinate
expansion to the local ring of each specialization and identify the specializations at the
diagonal and the origin with Schur structure coefficients.
-/

noncomputable section

open scoped Polynomial

namespace QtSelection.Macdonald

open MvPolynomial PartitionDivision PartitionDivision.Macdonald
open Nat.PartitionVector.Pieri

attribute [local instance] RingHom.ker_isPrime

/-- Polynomial ring in the two Macdonald parameters, in the order (q,t). -/
abbrev Parameters := MvPolynomial (Fin 2) ℚ

/-- The rational function field in the two Macdonald parameters. -/
abbrev CoefficientField := FractionRing Parameters

variable {N : ℕ}

/-- The generic vertical Pieri identity, with the upstream hypotheses discharged. -/
theorem verticalPieri :
    SatisfiesPolynomialPieri (macdonaldP (N := N)) macdonaldParamQ macdonaldParamT :=
  satisfiesPolynomialPieri_macdonaldP _root_.Macdonald.macdonaldJointEigen
    (macdonaldBaseEvalNeZero N)

/-- The basis of finite-variable symmetric polynomials consisting of the generic (P)'s. -/
def basis (N : ℕ) :
    Module.Basis (Nat.PartitionVector N) CoefficientField
      (symmetricSubalgebra (Fin N) CoefficientField) :=
  lexUnitriangularBasis isLexUnitriangular_macdonaldP

@[simp]
theorem coe_basis (lam : Nat.PartitionVector N) :
    ((basis N lam : symmetricSubalgebra (Fin N) CoefficientField) :
      MvPolynomial (Fin N) CoefficientField) = macdonaldP lam := by
  rw [basis, coe_lexUnitriangularBasis]

/-- The coefficient of the basis vector indexed by `nu` in the product of two basis vectors. -/
def productCoeff {R : Type*} [CommRing R]
    (b : Module.Basis (Nat.PartitionVector N) R (symmetricSubalgebra (Fin N) R))
    (lam mu nu : Nat.PartitionVector N) : R :=
  b.repr (b lam * b mu) nu

/-- The generic Macdonald structure coefficient in (N) variables. -/
def structureCoeff (lam mu nu : Nat.PartitionVector N) : CoefficientField :=
  productCoeff (basis N) lam mu nu

/-- The product of two Macdonald polynomials in its homogeneous component. -/
def homogeneousProduct (lam mu : Nat.PartitionVector N) :
    MvPolynomial.symmetricHomogeneousSubmodule CoefficientField (Fin N)
      (partitionVectorDegree lam + partitionVectorDegree mu) :=
  ⟨macdonaldP lam * macdonaldP mu, mem_symmetricHomogeneousSubmodule.mpr
    ⟨(macdonaldP_isSymmetric lam).mul (macdonaldP_isSymmetric mu),
      (isHomogeneous_macdonaldP lam).mul (isHomogeneous_macdonaldP mu)⟩⟩

/-- The homogeneous expansion computes the coordinates of the product in the full basis. -/
theorem structureCoeff_eq_homogeneous_sum (lam mu nu : Nat.PartitionVector N) :
    structureCoeff lam mu nu =
      ∑ i ∈ ((macdonaldPBasis N _).repr (homogeneousProduct lam mu)).support,
        if i.1 = nu then (macdonaldPBasis N _).repr (homogeneousProduct lam mu) i else 0 := by
  classical
  let d := partitionVectorDegree lam + partitionVectorDegree mu
  let b := macdonaldPBasis N d
  let p := homogeneousProduct lam mu
  have hexp : (∑ i ∈ (b.repr p).support, b.repr p i • basis N i.1) =
      basis N lam * basis N mu := by
    apply Subtype.val_injective
    have hBase : ∑ i ∈ (b.repr p).support, b.repr p i • b i = p :=
      b.linearCombination_repr p
    have h := congrArg (fun f : MvPolynomial.symmetricHomogeneousSubmodule
        CoefficientField (Fin N) d ↦ (f : MvPolynomial (Fin N) CoefficientField)) hBase
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] at h
    change (∑ i ∈ (b.repr p).support, b.repr p i • ((b i : MvPolynomial.symmetricHomogeneousSubmodule
      CoefficientField (Fin N) d) : MvPolynomial (Fin N) CoefficientField)) =
      macdonaldP lam * macdonaldP mu at h
    simpa only [b, coe_macdonaldPBasis, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      coe_basis, MulMemClass.coe_mul] using h
  have h := congrArg (fun f ↦ (basis N).repr f nu) hexp.symm
  simpa only [structureCoeff, productCoeff, d, p, b, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] using h

/-- The full and degree-specific Macdonald bases give the same structure coefficient. -/
theorem structureCoeff_eq_homogeneous_coord (lam mu : Nat.PartitionVector N)
    (nu : {i : Nat.PartitionVector N //
      partitionVectorDegree i = partitionVectorDegree lam + partitionVectorDegree mu}) :
    structureCoeff lam mu nu.1 = (macdonaldPBasis N _).repr (homogeneousProduct lam mu) nu := by
  classical
  rw [structureCoeff_eq_homogeneous_sum,
    Finset.sum_eq_single nu (fun i _ hi ↦ ite_eq_right fun h ↦ hi (Subtype.ext h))
      (fun h ↦ by rw [ite_eq_left rfl, Finsupp.notMem_support_iff.mp h]), ite_eq_left rfl]

/-- Structure coefficients vanish outside the total degree of the product. -/
theorem structureCoeff_eq_zero_of_degree_ne {lam mu nu : Nat.PartitionVector N}
    (hdeg : partitionVectorDegree nu ≠ partitionVectorDegree lam + partitionVectorDegree mu) :
    structureCoeff lam mu nu = 0 := by
  classical
  rw [structureCoeff_eq_homogeneous_sum]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦
    hdeg ((congrArg partitionVectorDegree h).symm.trans i.2)

section ChangeCoefficients

variable {R S : Type*} [CommRing R] [CommRing S]
  (f : R →+* S)
  (b : Module.Basis (Nat.PartitionVector N) R (symmetricSubalgebra (Fin N) R))
  (c : Module.Basis (Nat.PartitionVector N) S (symmetricSubalgebra (Fin N) S))
  (hbc : ∀ la, MvPolynomial.map f (b la : MvPolynomial (Fin N) R) =
    (c la : MvPolynomial (Fin N) S))

include hbc in
/-- If a coefficient map sends each vector of one basis to the corresponding vector of another,
it sends their structure coefficients to one another. -/
theorem map_productCoeff (lam mu nu : Nat.PartitionVector N) :
    f (productCoeff b lam mu nu) = productCoeff c lam mu nu := by
  classical
  let v := b.repr (b lam * b mu)
  have hb : ∑ i ∈ v.support, v i • b i = b lam * b mu :=
    b.linearCombination_repr (b lam * b mu)
  have hc : ∑ i ∈ v.support, f (v i) • c i = c lam * c mu := by
    apply Subtype.val_injective
    have hm := congrArg (fun p : symmetricSubalgebra (Fin N) R ↦
      MvPolynomial.map f (p : MvPolynomial (Fin N) R)) hb
    simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SetLike.val_smul,
      map_sum, map_mul, map_smul_eq_smul_map, hbc] using hm
  have hr := congrArg (fun p ↦ c.repr p nu) hc
  change f (v nu) = c.repr (c lam * c mu) nu
  rw [← hr]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hnu
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hnu, map_zero]

end ChangeCoefficients

/-- A coefficient map fixing every monic Macdonald polynomial fixes its structure coefficients. -/
theorem map_structureCoeff_of_map_macdonaldP (f : CoefficientField →+* CoefficientField)
    (hf : ∀ la : Nat.PartitionVector N, MvPolynomial.map f (macdonaldP la) = macdonaldP la)
    (lam mu nu : Nat.PartitionVector N) :
    f (structureCoeff lam mu nu) = structureCoeff lam mu nu := by
  apply map_productCoeff
  intro la
  simpa only [coe_basis] using hf la

/-- The monic Macdonald polynomial of a single column is elementary symmetric. -/
theorem macdonaldP_prefixOnes {r : ℕ} (hr : r ≤ N) :
    macdonaldP (prefixOnes (N := N) r) = esymm (Fin N) CoefficientField r := by
  have hEmpty :
      lexLowerPartitionVectors (partitionVectorDegree (prefixOnes (N := N) r))
        (prefixOnes (N := N) r) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro la hla
    exact not_lexKey_lt_prefixOnes_of_degree (hla.1.trans (partitionVectorDegree_prefixOnes hr))
      ((lexKey_lt_iff la _).mpr hla.2)
  have hLower := macdonaldP_sub_msymmVec_mem_span (prefixOnes (N := N) r)
  rw [hEmpty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hLower
  have hElem := congrArg Subtype.val
    (symmetricMsymmVec_smul_prefixOnes_eq_symmetricExpandedEsymm
      (F := CoefficientField) (k := 1) Nat.one_pos hr)
  have hOne : (1 : ℕ) • prefixOnes (N := N) r = prefixOnes r := by
    apply Nat.PartitionVector.ext
    intro i
    simp [Nat.PartitionVector.smul_apply]
  rw [sub_eq_zero.mp hLower]
  simpa only [hOne, symmetricMsymmVec, symmetricExpandedEsymm, expandedEsymm,
    expand_one_apply] using hElem

/-- The structure coefficient for an allowed vertical-strip step is its Pieri coefficient. -/
theorem structureCoeff_verticalStrip {r : ℕ} (hr : r ≤ N)
    (lam : Nat.PartitionVector N) (δ : Strip N) (hδ : IsLegal lam δ)
    (hweight : stripWeight δ = r) :
    structureCoeff lam (prefixOnes r) (addStrip lam δ) =
      pieriCoefficient macdonaldParamQ macdonaldParamT lam δ := by
  classical
  have hPieri := verticalPieri (N := N) r lam
  have hb : basis N lam * basis N (prefixOnes r) =
      ∑ e : Strip N, if IsLegal lam e ∧ stripWeight e = r then
        pieriCoefficient macdonaldParamQ macdonaldParamT lam e • basis N (addStrip lam e)
        else 0 := by
    apply Subtype.val_injective
    rw [MulMemClass.coe_mul, coe_basis, coe_basis, macdonaldP_prefixOnes hr, mul_comm, hPieri,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> simp only [SetLike.val_smul, coe_basis, ZeroMemClass.coe_zero]
  unfold structureCoeff productCoeff
  rw [hb, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine (Finset.sum_eq_single δ ?_ ?_).trans ?_
  · intro e _ hne
    split_ifs with he
    · have htarget : addStrip lam e ≠ addStrip lam δ := by
        intro hc
        apply hne
        funext i
        apply Fin.ext
        have ht := congrArg (fun p : Nat.PartitionVector N ↦ p i) hc
        rw [addStrip_apply_of_legal he.1, addStrip_apply_of_legal hδ] at ht
        exact Nat.add_left_cancel ht
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right htarget, smul_zero]
    · simp
  · intro ha
    exact (ha (Finset.mem_univ δ)).elim
  · simp [hδ, hweight, Module.Basis.repr_self]

section Specialization

variable {F : Type*} [Field F]
  (φ : Parameters →+* F)
  (hden : ∀ (lam : Nat.PartitionVector N) (δ : Strip N),
    pieriDen lam δ (φ (X 0)) (φ (X 1)) ≠ 0)

/-- The generic basis lifted to the local ring of a specialization at which the vertical
Pieri denominators remain nonzero. -/
def liftBasis :
    Module.Basis (Nat.PartitionVector N) (Localization.AtPrime (RingHom.ker φ))
      (symmetricSubalgebra (Fin N) (Localization.AtPrime (RingHom.ker φ))) :=
  lexUnitriangularBasis (isLexUnitriangular_regularLift
    (algebraMap_localization_fractionRing_injective φ) isLexUnitriangular_macdonaldP
    (esymm_mul_mem_span φ (X 0) (X 1) hden verticalPieri))

theorem map_liftBasis (lam : Nat.PartitionVector N) :
    MvPolynomial.map (algebraMap (Localization.AtPrime (RingHom.ker φ)) CoefficientField)
      (liftBasis φ hden lam : MvPolynomial (Fin N) (Localization.AtPrime (RingHom.ker φ))) =
      (basis N lam : MvPolynomial (Fin N) CoefficientField) := by
  rw [liftBasis, coe_lexUnitriangularBasis, map_regularLift, coe_basis]

theorem specialize_liftBasis (lam : Nat.PartitionVector N) :
    MvPolynomial.map (specializationHom φ)
      (liftBasis φ hden lam : MvPolynomial (Fin N) (Localization.AtPrime (RingHom.ker φ))) =
      (specializedBasis φ (X 0) (X 1) hden isLexUnitriangular_macdonaldP verticalPieri lam :
        MvPolynomial (Fin N) F) := by
  rw [liftBasis, coe_lexUnitriangularBasis, coe_specializedBasis]

/-- A regular lift of a generic structure coefficient. -/
def liftCoeff (lam mu nu : Nat.PartitionVector N) : Localization.AtPrime (RingHom.ker φ) :=
  productCoeff (liftBasis φ hden) lam mu nu

/-- A generic structure coefficient lies in the local ring of the specialization. -/
theorem algebraMap_liftCoeff (lam mu nu : Nat.PartitionVector N) :
    algebraMap (Localization.AtPrime (RingHom.ker φ)) CoefficientField
      (liftCoeff φ hden lam mu nu) = structureCoeff lam mu nu :=
  map_productCoeff _ _ _ (map_liftBasis φ hden) lam mu nu

theorem specializationHom_liftCoeff (lam mu nu : Nat.PartitionVector N) :
    specializationHom φ (liftCoeff φ hden lam mu nu) =
      productCoeff (specializedBasis φ (X 0) (X 1) hden isLexUnitriangular_macdonaldP
        verticalPieri) lam mu nu :=
  map_productCoeff _ _ _ (specialize_liftBasis φ hden) lam mu nu

end Specialization

/-- Specialization at the diagonal gives the Schur basis. -/
theorem specialize_liftBasis_diagonal (lam : Nat.PartitionVector N) :
    MvPolynomial.map (specializationHom diagonalSpecialization)
      (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero lam :
        MvPolynomial (Fin N) DiagonalLocalRing) =
      schurVec (FractionRing ℚ[X]) lam :=
  (specialize_liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero lam).trans
    (coe_specializedBasis_diagonal isLexUnitriangular_macdonaldP verticalPieri lam)

/-- The diagonal specialization of the original monic eigenbasis is the Schur polynomial. -/
theorem macdonaldPDiagonal_eq_schurVec (lam : Nat.PartitionVector N) :
    macdonaldPDiagonal lam = schurVec (FractionRing ℚ[X]) lam := by
  have hLift :
      macdonaldPDiagonalLift lam =
        (liftBasis diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero lam :
          MvPolynomial (Fin N) DiagonalLocalRing) := by
    apply MvPolynomial.map_injective _
      (algebraMap_localization_fractionRing_injective diagonalSpecialization)
    rw [map_macdonaldPDiagonalLift, map_liftBasis, coe_basis]
  rw [macdonaldPDiagonal, hLift, specialize_liftBasis_diagonal]

/-- Specialization (q=t=0) of the parameter polynomials. -/
def originSpecialization : Parameters →+* ℚ :=
  eval fun _ ↦ 0

@[simp]
theorem originSpecialization_X (i : Fin 2) : originSpecialization (X i) = 0 := by
  simp [originSpecialization]

/-- Every row-pair denominator evaluates to one at the origin. -/
theorem pieriDen_originSpecialization_ne_zero (lam : Nat.PartitionVector N) (δ : Strip N) :
    pieriDen lam δ (originSpecialization (X 0)) (originSpecialization (X 1)) ≠ 0 := by
  simp only [originSpecialization_X, pieriDen]
  rw [Finset.prod_eq_one]
  · exact one_ne_zero
  · intro ij hij
    simp [pairDen, binomial, zero_pow (rowDistance_pos hij).ne']

/-- Specialization at the origin gives the Schur basis. -/
theorem specialize_liftBasis_origin (lam : Nat.PartitionVector N) :
    MvPolynomial.map (specializationHom originSpecialization)
      (liftBasis originSpecialization pieriDen_originSpecialization_ne_zero lam :
        MvPolynomial (Fin N) (Localization.AtPrime (RingHom.ker originSpecialization))) =
      schurVec ℚ lam := by
  rw [specialize_liftBasis]
  let b := specializedBasis originSpecialization (X 0) (X 1)
    pieriDen_originSpecialization_ne_zero isLexUnitriangular_macdonaldP (verticalPieri (N := N))
  have hB := (satisfiesPieri_specializedBasis originSpecialization (X 0) (X 1)
    pieriDen_originSpecialization_ne_zero isLexUnitriangular_macdonaldP
    (verticalPieri (N := N))).satisfiesPolynomialPieri
  rw [originSpecialization_X, originSpecialization_X] at hB
  have hS := satisfiesPolynomialPieri_schurVec (N := N) (t := (0 : ℚ))
    (fun _ hn ↦ by rw [zero_pow hn]; exact zero_ne_one)
  have h0 : (b 0 : MvPolynomial (Fin N) ℚ) = schurVec ℚ 0 := by
    dsimp only [b]
    rw [specializedBasis_zero, schurVec_zero]
    rfl
  exact congrFun (eq_of_satisfiesPolynomialPieri hB hS h0) lam

/-- Finite Schur polynomials are lex-unitriangular over `ℚ`. -/
theorem isLexUnitriangular_schurVec_rat (lam : Nat.PartitionVector N) :
    IsLexUnitriangular (schurVec ℚ lam) lam := by
  rw [← specialize_liftBasis_origin lam, liftBasis, coe_lexUnitriangularBasis]
  exact (isLexUnitriangular_regularLift
    (algebraMap_localization_fractionRing_injective originSpecialization)
    isLexUnitriangular_macdonaldP
    (esymm_mul_mem_span originSpecialization (X 0) (X 1)
      pieriDen_originSpecialization_ne_zero verticalPieri) lam).map _

/-- The Schur basis after extension of coefficients to a field of characteristic zero. -/
def schurBasis (N : ℕ) (F : Type*) [Field F] [CharZero F] :
    Module.Basis (Nat.PartitionVector N) F (symmetricSubalgebra (Fin N) F) :=
  lexUnitriangularBasis (P := schurVec F) fun lam ↦ by
    rw [← map_schurVec (Rat.castHom F) lam]
    exact (isLexUnitriangular_schurVec_rat lam).map _

@[simp]
theorem coe_schurBasis (F : Type*) [Field F] [CharZero F] (lam : Nat.PartitionVector N) :
    (schurBasis N F lam : MvPolynomial (Fin N) F) = schurVec F lam := by
  rw [schurBasis, coe_lexUnitriangularBasis]

/-- The coefficient in the product of finite-variable Schur polynomials. -/
def schurStructureCoeff (lam mu nu : Nat.PartitionVector N) : ℚ :=
  productCoeff (schurBasis N ℚ) lam mu nu

/-- The value at the origin of the regular Macdonald structure coefficient is the rational
Schur structure coefficient. -/
theorem origin_liftCoeff (lam mu nu : Nat.PartitionVector N) :
    specializationHom originSpecialization
      (liftCoeff originSpecialization pieriDen_originSpecialization_ne_zero lam mu nu) =
      schurStructureCoeff lam mu nu := by
  apply map_productCoeff
  intro la
  rw [coe_schurBasis, specialize_liftBasis_origin]

/-- The diagonal value of the regular Macdonald structure coefficient is the scalar extension
of the rational Schur structure coefficient. -/
theorem diagonal_liftCoeff (lam mu nu : Nat.PartitionVector N) :
    specializationHom diagonalSpecialization
      (liftCoeff diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero lam mu nu) =
      Rat.castHom (FractionRing ℚ[X]) (schurStructureCoeff lam mu nu) := by
  let F := FractionRing ℚ[X]
  calc
    _ = productCoeff (schurBasis N F) lam mu nu := by
      apply map_productCoeff
      intro la
      rw [coe_schurBasis, specialize_liftBasis_diagonal]
    _ = _ := by
      symm
      apply map_productCoeff
      intro la
      rw [coe_schurBasis, coe_schurBasis, map_schurVec]

/-- A finite-variable Macdonald structure coefficient is regular at the origin and along the
diagonal, and both specializations are the Schur structure coefficient. -/
theorem structureCoeff_regular_origin_and_diagonal (lam mu nu : Nat.PartitionVector N) :
    ∃ o : Localization.AtPrime (RingHom.ker originSpecialization), ∃ d : DiagonalLocalRing,
      algebraMap _ CoefficientField o = structureCoeff lam mu nu ∧
      algebraMap _ CoefficientField d = structureCoeff lam mu nu ∧
      specializationHom originSpecialization o = schurStructureCoeff lam mu nu ∧
      specializationHom diagonalSpecialization d =
        Rat.castHom (FractionRing ℚ[X]) (schurStructureCoeff lam mu nu) := by
  exact ⟨liftCoeff originSpecialization pieriDen_originSpecialization_ne_zero lam mu nu,
    liftCoeff diagonalSpecialization pieriDen_diagonalSpecialization_ne_zero lam mu nu,
    algebraMap_liftCoeff _ _ _ _ _, algebraMap_liftCoeff _ _ _ _ _,
    origin_liftCoeff _ _ _, diagonal_liftCoeff _ _ _⟩

end QtSelection.Macdonald
