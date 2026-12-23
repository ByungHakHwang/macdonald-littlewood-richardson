import QtSelection.Geometry.GeometricPoints

/-!
# Closed factorization from geometric residue points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry

universe u

variable {T X Z : Scheme.{u}} (i : X ⟶ Z) [IsClosedImmersion i]
variable [IsReduced T] (f : T ⟶ Z)

omit [IsClosedImmersion i] [IsReduced T] in
private theorem pullbackFst_surjective_of_geometricLift
    (h : ∀ x : T, ∃ p : Spec (CommRingCat.of (AlgebraicClosure (T.residueField x))) ⟶ X,
      p ≫ i = geometricResiduePoint T x ≫ f) :
    Surjective (pullback.fst f i) := by
  constructor
  intro x
  obtain ⟨p, hp⟩ := h x
  let q : Spec (CommRingCat.of (AlgebraicClosure (T.residueField x))) := ⟨⊥, Ideal.isPrime_bot⟩
  let l := pullback.lift (geometricResiduePoint T x) p hp.symm
  refine ⟨l q, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.lift_fst, geometricResiduePoint_apply]

/-- A map from a reduced scheme factors through a closed immersion if
its geometric residue points factor through it. -/
def liftClosedOfGeometricPoints
    (h : ∀ x : T, ∃ p : Spec (CommRingCat.of (AlgebraicClosure (T.residueField x))) ⟶ X,
      p ≫ i = geometricResiduePoint T x ≫ f) : T ⟶ X := by
  let : Surjective (pullback.fst f i) := pullbackFst_surjective_of_geometricLift i f h
  let : IsIso (pullback.fst f i) := isIso_of_isClosedImmersion_of_surjective _
  exact inv (pullback.fst f i) ≫ pullback.snd f i

@[reassoc (attr := simp)]
theorem liftClosedOfGeometricPoints_comp
    (h : ∀ x : T, ∃ p : Spec (CommRingCat.of (AlgebraicClosure (T.residueField x))) ⟶ X,
      p ≫ i = geometricResiduePoint T x ≫ f) :
    liftClosedOfGeometricPoints i f h ≫ i = f := by
  let : Surjective (pullback.fst f i) := pullbackFst_surjective_of_geometricLift i f h
  let : IsIso (pullback.fst f i) := isIso_of_isClosedImmersion_of_surjective _
  change (inv (pullback.fst f i) ≫ pullback.snd f i) ≫ i = f
  rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]

end QtSelection.Geometry
