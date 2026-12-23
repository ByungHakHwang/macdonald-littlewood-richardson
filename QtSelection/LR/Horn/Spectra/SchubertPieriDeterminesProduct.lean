import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import QtSelection.LR.Schur

/-!
# Recovering the product from elementary Pieri operators

A linear realization of symmetric polynomials that preserves multiplication
by the elementary generators on a spanning family preserves all products.
In a Schubert comparison it is thus enough to verify the geometric Pieri
operators on the Schubert classes.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.LR.Horn

/-- Preserving all elementary Pieri products on a spanning family and
preserving the unit determines the full symmetric polynomial algebra map. -/
theorem exists_algHom_of_elementary_products_on_spanning_family
    {R σ ι B : Type*} [CommRing R] [Fintype σ] [CommSemiring B] [Algebra R B]
    (s : ι → symmetricSubalgebra σ R)
    (hSpan : Submodule.span R (Set.range s) = ⊤)
    (φ : symmetricSubalgebra σ R →ₗ[R] B)
    (hOne : φ 1 = 1)
    (hPieri : ∀ (i : Fin (Fintype.card σ)) j,
      φ (esymmAlgHom σ R (Fintype.card σ) (X i) * s j) =
        φ (esymmAlgHom σ R (Fintype.card σ) (X i)) * φ (s j)) :
    ∃ ψ : symmetricSubalgebra σ R →ₐ[R] B, ψ.toLinearMap = φ := by
  let A := symmetricSubalgebra σ R
  let g := esymmAlgHom σ R (Fintype.card σ)
  have hStep (i : Fin (Fintype.card σ)) (b : A) :
      φ (g (X i) * b) = φ (g (X i)) * φ b := by
    let L := φ.comp (LinearMap.mulLeft R (g (X i)))
    let M := (LinearMap.mulLeft R (φ (g (X i)))).comp φ
    have hEq : L = M := LinearMap.ext_on_range hSpan (hPieri i)
    exact DFunLike.congr_fun hEq b
  have hCommutes (r : R) : φ (algebraMap R A r) = algebraMap R B r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hOne, Algebra.algebraMap_eq_smul_one]
  have hProduct (p : MvPolynomial (Fin (Fintype.card σ)) R) :
      ∀ b : A, φ (g p * b) = φ (g p) * φ b := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      intro b
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hCommutes,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    | add p q hp hq =>
      intro b
      rw [map_add g, add_mul, map_add φ, map_add φ, hp, hq, add_mul]
    | mul_X p i hp =>
      intro b
      rw [map_mul g, mul_assoc, hp, hStep, hp, mul_assoc]
  have hMul (a b : A) : φ (a * b) = φ a * φ b := by
    obtain ⟨q, rfl⟩ := esymmAlgHom_surjective R (le_rfl : Fintype.card σ ≤ Fintype.card σ) a
    exact hProduct q b
  exact ⟨{ toFun := φ
           map_one' := hOne
           map_mul' := hMul
           map_zero' := φ.map_zero
           map_add' := φ.map_add
           commutes' := hCommutes }, rfl⟩

/-- The partitions of all degrees whose column lengths fit the alphabet. -/
abbrev FiniteSchurIndex (σ : Type*) [Fintype σ] :=
  Sigma fun d : ℕ ↦ {a : d.Partition // a.parts.card ≤ Fintype.card σ}

/-- The finite-alphabet Schur polynomial as an element of the symmetric
subalgebra. -/
def finiteSchurElement (σ R : Type*) [Fintype σ] [CommRing R] (a : FiniteSchurIndex σ) :
    symmetricSubalgebra σ R :=
  ⟨TauCeti.schurPoly σ R a.2.val, TauCeti.schurPoly_isSymmetric a.2.val⟩

private def symmetricHomogeneousComponent (σ R : Type*) [Fintype σ] [CommRing R] (d : ℕ) :
    symmetricSubalgebra σ R →ₗ[R] TauCeti.symmetricHomogeneousSubmodule σ R d :=
  ((homogeneousComponent d).comp (symmetricSubalgebra σ R).val.toLinearMap).codRestrict _
    fun p ↦ TauCeti.mem_symmetricHomogeneousSubmodule.mpr ⟨by
      change (homogeneousComponent d p.val).IsSymmetric
      intro e
      rw [rename_homogeneousComponent, p.property e], homogeneousComponent_isHomogeneous _ _⟩

/-- The fixed-degree Schur bases together span the full symmetric algebra. -/
theorem span_finiteSchurElement_eq_top (σ R : Type*) [Fintype σ] [CommRing R] :
    Submodule.span R (Set.range (finiteSchurElement σ R)) = ⊤ := by
  classical
  let S := Submodule.span R (Set.range (finiteSchurElement σ R))
  apply top_unique
  intro p _
  let inc (d : ℕ) : TauCeti.symmetricHomogeneousSubmodule σ R d →ₗ[R] symmetricSubalgebra σ R :=
    Submodule.inclusion inf_le_left
  let part (d : ℕ) : TauCeti.symmetricHomogeneousSubmodule σ R d :=
    symmetricHomogeneousComponent σ R d p
  have hPart (d : ℕ) : inc d (part d) ∈ S := by
    let b := TauCeti.schurPolyBasis σ R d
    rw [← b.sum_repr (part d), map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨⟨d, j⟩, Subtype.ext ?_⟩
    exact (TauCeti.coe_schurPolyBasis (R := R) j).symm
  have hSum : (∑ d ∈ Finset.range (p.val.totalDegree + 1), inc d (part d)) = p := by
    apply Subtype.ext
    change ((symmetricSubalgebra σ R).val) _ = _
    rw [map_sum]
    exact sum_homogeneousComponent p.val
  rw [← hSum]
  exact Submodule.sum_mem S fun d _ ↦ hPart d

/-- The fixed-degree Schur bases are linearly independent across degrees. -/
theorem linearIndependent_finiteSchurElement (σ R : Type*) [Fintype σ] [CommRing R] :
    LinearIndependent R (finiteSchurElement σ R) := by
  classical
  rw [linearIndependent_iff']
  intro S c h a ha
  let coefficient : symmetricSubalgebra σ R →ₗ[R] R :=
    ((TauCeti.schurPolyBasis σ R a.1).coord a.2).comp
      (symmetricHomogeneousComponent σ R a.1)
  have hCoefficient (b : FiniteSchurIndex σ) :
      coefficient (finiteSchurElement σ R b) = if a = b then 1 else 0 := by
    rcases a with ⟨d, i⟩
    rcases b with ⟨e, j⟩
    have hHom : (TauCeti.schurPoly σ R j.val).IsHomogeneous e :=
      TauCeti.isHomogeneous_schurPoly j.val
    by_cases hde : d = e
    · subst e
      have hPart : symmetricHomogeneousComponent σ R d (finiteSchurElement σ R ⟨d, j⟩) =
          TauCeti.schurPolyBasis σ R d j := by
        apply Subtype.ext
        change homogeneousComponent d (TauCeti.schurPoly σ R j.val) = _
        rw [homogeneousComponent_eq_self hHom, TauCeti.coe_schurPolyBasis]
      change (TauCeti.schurPolyBasis σ R d).coord i
        (symmetricHomogeneousComponent σ R d (finiteSchurElement σ R ⟨d, j⟩)) = _
      rw [hPart, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    · have hPart : symmetricHomogeneousComponent σ R d (finiteSchurElement σ R ⟨e, j⟩) =
          0 := by
        apply Subtype.ext
        change homogeneousComponent d (TauCeti.schurPoly σ R j.val) = 0
        rw [homogeneousComponent_of_mem hHom, ite_eq_right hde]
      change (TauCeti.schurPolyBasis σ R d).coord i
        (symmetricHomogeneousComponent σ R d (finiteSchurElement σ R ⟨e, j⟩)) = _
      rw [hPart, map_zero, ite_eq_right (fun hEq ↦ hde (congrArg Sigma.fst hEq))]
  have hZero := congrArg coefficient h
  simpa [map_sum, map_smul, hCoefficient, smul_eq_mul, mul_ite, ha, eq_comm] using hZero

/-- The Schur basis of all symmetric polynomials in a fixed finite alphabet. -/
def finiteSchurBasis (σ R : Type*) [Fintype σ] [CommRing R] :
    Module.Basis (FiniteSchurIndex σ) R (symmetricSubalgebra σ R) :=
  Module.Basis.mk (linearIndependent_finiteSchurElement σ R)
    (span_finiteSchurElement_eq_top σ R).ge

@[simp]
theorem finiteSchurBasis_apply (σ R : Type*) [Fintype σ] [CommRing R] (a : FiniteSchurIndex σ) :
    finiteSchurBasis σ R a = finiteSchurElement σ R a :=
  Module.Basis.mk_apply _ _ a

/-- A linear realization preserving the unit and the elementary Pieri
operators on Schur elements preserves every Schur product. -/
theorem exists_algHom_of_elementary_products_on_schur
    {R σ B : Type*} [CommRing R] [Fintype σ] [CommSemiring B] [Algebra R B]
    (φ : symmetricSubalgebra σ R →ₗ[R] B) (hOne : φ 1 = 1)
    (hPieri : ∀ (i : Fin (Fintype.card σ)) (a : FiniteSchurIndex σ),
      φ (esymmAlgHom σ R (Fintype.card σ) (X i) * finiteSchurElement σ R a) =
        φ (esymmAlgHom σ R (Fintype.card σ) (X i)) * φ (finiteSchurElement σ R a)) :
    ∃ ψ : symmetricSubalgebra σ R →ₐ[R] B, ψ.toLinearMap = φ :=
  exists_algHom_of_elementary_products_on_spanning_family
    (finiteSchurElement σ R) (span_finiteSchurElement_eq_top σ R) φ hOne hPieri

/-- The all-degree Schur basis lets a product-preserving realization be
constructed directly from the proposed classes of its basis elements. -/
theorem exists_algHom_of_schur_classes
    {R σ B : Type*} [CommRing R] [Fintype σ] [CommSemiring B] [Algebra R B]
    (cls : FiniteSchurIndex σ → B)
    (hOne : (finiteSchurBasis σ R).constr R cls 1 = 1)
    (hPieri : ∀ (i : Fin (Fintype.card σ)) (a : FiniteSchurIndex σ),
      let φ := (finiteSchurBasis σ R).constr R cls
      φ (esymmAlgHom σ R (Fintype.card σ) (X i) * finiteSchurElement σ R a) =
        φ (esymmAlgHom σ R (Fintype.card σ) (X i)) * cls a) :
    ∃ ψ : symmetricSubalgebra σ R →ₐ[R] B,
      ∀ a, ψ (finiteSchurElement σ R a) = cls a := by
  let φ := (finiteSchurBasis σ R).constr R cls
  have hBasis (a : FiniteSchurIndex σ) : φ (finiteSchurElement σ R a) = cls a := by
    rw [← finiteSchurBasis_apply]
    exact (finiteSchurBasis σ R).constr_basis R cls a
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_elementary_products_on_schur φ hOne (fun i a ↦ by
    rw [hBasis]
    exact hPieri i a)
  refine ⟨ψ, fun a ↦ ?_⟩
  rw [← hBasis]
  exact DFunLike.congr_fun hψ _

/-- Every algebra realization of the Schur elements satisfies the actual
Littlewood–Richardson product formula for its realized classes. -/
theorem map_finiteSchurElement_mul_eq_sum
    {R σ B : Type*} [CommRing R] [Fintype σ] [CommSemiring B] [Algebra R B]
    (ψ : symmetricSubalgebra σ R →ₐ[R] B) (a b : FiniteSchurIndex σ) :
    ψ (finiteSchurElement σ R a) * ψ (finiteSchurElement σ R b) =
      ∑ c : {p : (a.1 + b.1).Partition // p.parts.card ≤ Fintype.card σ},
        coefficient (YoungDiagram.ofPartition a.2.val) (YoungDiagram.ofPartition b.2.val)
          (YoungDiagram.ofPartition c.val) • ψ (finiteSchurElement σ R ⟨a.1 + b.1, c⟩) := by
  classical
  rw [← map_mul]
  simp_rw [← map_nsmul ψ, ← map_sum]
  refine congrArg ψ (Subtype.ext ?_)
  simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
    AddSubmonoidClass.coe_nsmul, finiteSchurElement]
  rw [schurPoly_mul_eq_sum, ← Fintype.sum_subtype_add_sum_subtype
    (fun p : (a.1 + b.1).Partition ↦ p.parts.card ≤ Fintype.card σ)]
  suffices (∑ c : {p : (a.1 + b.1).Partition // ¬p.parts.card ≤ Fintype.card σ},
      coefficient (YoungDiagram.ofPartition a.2.val) (YoungDiagram.ofPartition b.2.val)
        (YoungDiagram.ofPartition c.val) • TauCeti.schurPoly σ R c.val) = 0 by
    rw [this, add_zero]
  apply Fintype.sum_eq_zero _
  intro c
  have hTooMany : Fintype.card σ < (YoungDiagram.ofPartition c.val).colLen 0 := by
    simpa only [YoungDiagram.colLen_zero_ofPartition] using lt_of_not_ge c.property
  rw [TauCeti.schurPoly_eq_rename, TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hTooMany,
    map_zero, smul_zero]

/-- Pairing the realized product with a complementary class isolates the
corresponding Littlewood–Richardson coefficient. -/
theorem degree_finiteSchurElement_product_of_dual
    {σ B : Type*} [Fintype σ] [CommRing B]
    (ψ : symmetricSubalgebra σ ℤ →ₐ[ℤ] B)
    (a b : FiniteSchurIndex σ) (degree : B →ₗ[ℤ] ℤ) (dual : B)
    (c : {p : (a.1 + b.1).Partition // p.parts.card ≤ Fintype.card σ})
    (hDual : ∀ p : {p : (a.1 + b.1).Partition // p.parts.card ≤ Fintype.card σ},
      degree (ψ (finiteSchurElement σ ℤ ⟨a.1 + b.1, p⟩) * dual) = if p = c then 1 else 0) :
    degree (ψ (finiteSchurElement σ ℤ a) * ψ (finiteSchurElement σ ℤ b) * dual) =
      (coefficient (YoungDiagram.ofPartition a.2.val) (YoungDiagram.ofPartition b.2.val)
        (YoungDiagram.ofPartition c.val) : ℤ) := by
  classical
  rw [map_finiteSchurElement_mul_eq_sum, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_nsmul, hDual]
  simp [mul_ite]

end QtSelection.LR.Horn
