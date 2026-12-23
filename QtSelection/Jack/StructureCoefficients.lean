import QtSelection.Jack.LocalPairing
import QtSelection.Jack.Embedding
import QtSelection.Macdonald

/-!
# Specializing structure constants in the stable range

A regular lex-unitriangular family in degrees at most the number of
variables suffices to specialize the structure constants of all products
in that range. The rest of the symmetric algebra can be completed by the
monomial symmetric functions.
-/

noncomputable section

namespace QtSelection.Jack

open MvPolynomial
open PartitionDivision.Macdonald
open _root_.QtSelection.Macdonald (homogeneousProduct structureCoeff
  structureCoeff_eq_homogeneous_sum productCoeff map_productCoeff)

variable {N : ℕ}

/-- A family given only in the stable homogeneous degrees of the chosen alphabet. -/
abbrev StableFamily (N : ℕ) (R : Type*) [CommSemiring R] :=
  (lam : Nat.PartitionVector N) → partitionVectorDegree lam ≤ N →
    MvPolynomial (Fin N) R

/-- Complete a stable-range family to the remaining degrees by the monomial functions. -/
def completeStableFamily {R : Type*} [CommRing R] (P : StableFamily N R)
    (lam : Nat.PartitionVector N) : MvPolynomial (Fin N) R :=
  if h : partitionVectorDegree lam ≤ N then P lam h else msymmVec R lam

@[simp]
theorem completeStableFamily_apply {R : Type*} [CommRing R] (P : StableFamily N R)
    (lam : Nat.PartitionVector N) (h : partitionVectorDegree lam ≤ N) :
    completeStableFamily P lam = P lam h := by
  simp [completeStableFamily, h]

/-- Coefficientwise images of a stable family. -/
def mapStableFamily {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : StableFamily N R) : StableFamily N S :=
  fun lam h ↦ MvPolynomial.map f (P lam h)

theorem isLexUnitriangular_completeStableFamily {R : Type*} [CommRing R]
    (P : StableFamily N R) (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam)
    (lam : Nat.PartitionVector N) : IsLexUnitriangular (completeStableFamily P lam) lam := by
  by_cases h : partitionVectorDegree lam ≤ N
  · rw [completeStableFamily_apply P lam h]
    exact hP lam h
  · rw [completeStableFamily, dite_eq_right h]
    refine ⟨msymmVec_isSymmetric R lam, ?_, fun mu hmu ↦ ?_⟩
    · simp [coeff_msymmVec_partitionVectorFinsupp]
    · have hne : mu ≠ lam := by
        intro heq
        exact (lt_irrefl _) (heq ▸ hmu)
      simp [coeff_msymmVec_partitionVectorFinsupp, hne]

/-- The bases in degrees outside the stable range play no role in a stable-degree product. -/
def stableBasis {R : Type*} [CommRing R] (P : StableFamily N R)
    (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam) :
    Module.Basis (Nat.PartitionVector N) R (symmetricSubalgebra (Fin N) R) :=
  lexUnitriangularBasis (isLexUnitriangular_completeStableFamily P hP)

@[simp]
theorem coe_stableBasis {R : Type*} [CommRing R] (P : StableFamily N R)
    (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam) (lam : Nat.PartitionVector N) :
    ((stableBasis P hP lam : symmetricSubalgebra (Fin N) R) : MvPolynomial (Fin N) R) =
      completeStableFamily P lam :=
  coe_lexUnitriangularBasis _ _

/-- Coefficients in the completed bases commute with any coefficient map between their
stable families. -/
theorem map_stableProductCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P : StableFamily N R) (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam)
    (Q : StableFamily N S) (hQ : ∀ lam h, IsLexUnitriangular (Q lam h) lam)
    (hmap : ∀ lam h, MvPolynomial.map f (P lam h) = Q lam h)
    (lam mu nu : Nat.PartitionVector N) :
    f (productCoeff (stableBasis P hP) lam mu nu) = productCoeff (stableBasis Q hQ) lam mu nu := by
  apply map_productCoeff
  intro la
  rw [coe_stableBasis, coe_stableBasis]
  by_cases h : partitionVectorDegree la ≤ N
  · simp only [completeStableFamily_apply _ _ h, hmap]
  · simp only [completeStableFamily, dite_eq_right h, map_msymmVec]

/-- A coordinate basis agreeing with the generic Macdonald basis in the stable degrees
computes the generic product coordinates in those degrees. -/
theorem map_structureCoeff_eq_productCoeff_of_stable_agreement {R : Type*} [CommRing R]
    (f : QTField →+* R)
    (b : Module.Basis (Nat.PartitionVector N) R (symmetricSubalgebra (Fin N) R))
    (hb : ∀ la, partitionVectorDegree la ≤ N →
      (b la : MvPolynomial (Fin N) R) = MvPolynomial.map f (macdonaldP la))
    (lam mu nu : Nat.PartitionVector N)
    (hstable : partitionVectorDegree lam + partitionVectorDegree mu ≤ N) :
    f (structureCoeff lam mu nu) = productCoeff b lam mu nu := by
  classical
  let d := partitionVectorDegree lam + partitionVectorDegree mu
  let p := homogeneousProduct lam mu
  let bp := macdonaldPBasis N d
  let c := bp.repr p
  have hExpansion : (∑ i ∈ c.support, f (c i) • b i.1) = b lam * b mu := by
    apply Subtype.val_injective
    rw [MulMemClass.coe_mul, hb lam (by omega), hb mu (by omega), ← map_mul]
    have h := congrArg (fun x : MvPolynomial.symmetricHomogeneousSubmodule QTField (Fin N) d ↦
      MvPolynomial.map f (x : MvPolynomial (Fin N) QTField)) (bp.linearCombination_repr p)
    have hbi (i : {v : Nat.PartitionVector N // partitionVectorDegree v = d}) :
        MvPolynomial.map f ((bp i : MvPolynomial.symmetricHomogeneousSubmodule QTField (Fin N) d) :
          MvPolynomial (Fin N) QTField) = (b i.1 : MvPolynomial (Fin N) R) := by
      rw [coe_macdonaldPBasis, hb]
      simpa only [i.2, d] using hstable
    simpa only [c, Finsupp.linearCombination_apply, Finsupp.sum, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, map_sum, map_smul_eq_smul_map, hbi, SetLike.val_smul, p,
      homogeneousProduct] using h
  rw [structureCoeff_eq_homogeneous_sum, map_sum, productCoeff, ← hExpansion]
  change ∑ i ∈ c.support, f (if i.1 = nu then c i else 0) =
    b.repr (∑ i ∈ c.support, f (c i) • b i.1) nu
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- The structure coefficients defined over the regular Jack deformation ring. -/
def deformedStructureCoeff
    (P : StableFamily N (LocalRing JackField))
    (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam)
    (lam mu nu : Nat.PartitionVector N) : LocalRing JackField :=
  productCoeff (stableBasis P hP) lam mu nu

/-- The coefficients in the specialized stable Jack family. -/
def specializedStructureCoeff
    (P : StableFamily N (LocalRing JackField))
    (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam)
    (lam mu nu : Nat.PartitionVector N) : JackField :=
  productCoeff (stableBasis (mapStableFamily residue P) (fun la h ↦ (hP la h).map residue))
    lam mu nu

/-- The Jack structure coefficients are the residues of the regular deformed coefficients. -/
theorem residue_deformedStructureCoeff
    (P : StableFamily N (LocalRing JackField))
    (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam)
    (lam mu nu : Nat.PartitionVector N) :
    residue (deformedStructureCoeff P hP lam mu nu) = specializedStructureCoeff P hP lam mu nu :=
  map_stableProductCoeff residue P hP _ _ (fun _ _ ↦ rfl) lam mu nu

/-- The regular deformed structure coefficients recover the generic Macdonald
coefficients under the embedding associated with the Jack path. -/
theorem toRatFunc_deformedStructureCoeff
    (P : StableFamily N (LocalRing JackField))
    (hP : ∀ lam h, IsLexUnitriangular (P lam h) lam)
    (hmap : ∀ lam h, MvPolynomial.map toRatFunc (P lam h) =
      MvPolynomial.map jackFieldMap (macdonaldP lam))
    (lam mu nu : Nat.PartitionVector N)
    (hstable : partitionVectorDegree lam + partitionVectorDegree mu ≤ N) :
    toRatFunc (deformedStructureCoeff P hP lam mu nu) =
      jackFieldMap (structureCoeff lam mu nu) := by
  let Q : StableFamily N (RatFunc JackField) := fun la _ ↦ MvPolynomial.map jackFieldMap (macdonaldP la)
  let hQ : ∀ la h, IsLexUnitriangular (Q la h) la :=
    fun la _ ↦ (isLexUnitriangular_macdonaldP la).map jackFieldMap
  rw [deformedStructureCoeff, map_stableProductCoeff toRatFunc P hP Q hQ hmap]
  symm
  apply map_structureCoeff_eq_productCoeff_of_stable_agreement jackFieldMap _ _ lam mu nu hstable
  intro la h
  rw [coe_stableBasis, completeStableFamily_apply _ _ h]

end QtSelection.Jack
