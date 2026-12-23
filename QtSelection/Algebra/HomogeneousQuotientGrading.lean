import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotient grading by a homogeneous ideal

The image of each graded component in the quotient is a graded component,
and the quotient homomorphism is surjective on every component.
-/

noncomputable section

open scoped DirectSum

namespace QtSelection.Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

local notation "q" => Ideal.Quotient.mkₐ R I.toIdeal
local notation "Q" => A ⧸ I.toIdeal

/-- The degree pieces of the quotient are the images of those of the source. -/
def homogeneousQuotientComponent (d : ℕ) : Submodule R Q :=
  (𝒜 d).map (q).toLinearMap

local notation "ℬ" => homogeneousQuotientComponent I

@[simp]
theorem mem_homogeneousQuotientComponent_iff {d : ℕ} {x : Q} :
    x ∈ ℬ d ↔ ∃ y ∈ 𝒜 d, q y = x :=
  Iff.rfl

private def mapQuotientPiece (d : ℕ) : 𝒜 d →ₗ[R] ℬ d :=
  ((q).toLinearMap.comp (𝒜 d).subtype).codRestrict (ℬ d) fun p => ⟨p, p.property, rfl⟩

private theorem mapQuotientPiece_surjective (d : ℕ) :
    Function.Surjective (mapQuotientPiece I d) := by
  rintro ⟨a, p, hp, rfl⟩
  exact ⟨⟨p, hp⟩, rfl⟩

private def mapQuotientDecomposition : A →ₗ[R] ⨁ d, ℬ d :=
  (DirectSum.lmap (mapQuotientPiece I)).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

private theorem mapQuotientDecomposition_apply (p : A) (d : ℕ) :
    ((mapQuotientDecomposition I p d : ℬ d) : Q) = q (DirectSum.decompose 𝒜 p d : A) :=
  rfl

private theorem mapQuotientDecomposition_eq_zero {p : A} (hp : p ∈ I.toIdeal) :
    mapQuotientDecomposition I p = 0 := by
  apply DFinsupp.ext
  intro d
  apply Subtype.ext
  rw [mapQuotientDecomposition_apply]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.isHomogeneous d hp)

private theorem quotientLinearMap_surjective : Function.Surjective (q).toLinearMap :=
  Ideal.Quotient.mkₐ_surjective R I.toIdeal

/- The lift is built on the quotient type directly. `LinearMap.liftOfSurjective`
and `Submodule.liftQ` need an additive group structure on the target, and the
comparison of that structure with the monoid structure of the direct sum costs
about one minute of elaboration. -/
private def liftQuotientDecomposition : Q →ₗ[R] ⨁ d, ℬ d where
  toFun x := Quotient.liftOn' x (mapQuotientDecomposition I) fun a b h => by
    have h' : a - b ∈ I.toIdeal := (Submodule.quotientRel_def _).mp h
    calc mapQuotientDecomposition I a
        = mapQuotientDecomposition I (b + (a - b)) := by rw [add_sub_cancel]
      _ = mapQuotientDecomposition I b := by
        rw [map_add, mapQuotientDecomposition_eq_zero I h', add_zero]
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    exact map_add (mapQuotientDecomposition I) a b
  map_smul' := by
    rintro r ⟨a⟩
    exact map_smul (mapQuotientDecomposition I) r a

private theorem liftQuotientDecomposition_apply (p : A) :
    liftQuotientDecomposition I (q p) = mapQuotientDecomposition I p :=
  rfl

private theorem coeLinearMap_mapQuotientDecomposition (p : A) :
    DirectSum.coeLinearMap ℬ (mapQuotientDecomposition I p) = q p := by
  have h : (DirectSum.coeLinearMap ℬ).comp (DirectSum.lmap (mapQuotientPiece I)) =
      (q).toLinearMap.comp (DirectSum.coeLinearMap 𝒜) := by
    apply DirectSum.linearMap_ext
    intro d
    ext a
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    rfl
  change ((DirectSum.coeLinearMap ℬ).comp (DirectSum.lmap (mapQuotientPiece I)))
      (DirectSum.decomposeLinearEquiv 𝒜 p) = _
  rw [h, LinearMap.comp_apply]
  change q ((DirectSum.decomposeLinearEquiv 𝒜).symm (DirectSum.decomposeLinearEquiv 𝒜 p)) = q p
  rw [LinearEquiv.symm_apply_apply]

@[instance_reducible]
private def homogeneousQuotientDecomposition : DirectSum.Decomposition ℬ :=
  DirectSum.Decomposition.ofLinearMap ℬ (liftQuotientDecomposition I)
    (by
      refine LinearMap.ext fun a ↦ ?_
      obtain ⟨p, rfl⟩ := quotientLinearMap_surjective I a
      change DirectSum.coeLinearMap ℬ (liftQuotientDecomposition I (q p)) = q p
      rw [liftQuotientDecomposition_apply, coeLinearMap_mapQuotientDecomposition])
    (by
      apply DirectSum.linearMap_ext
      intro d
      apply LinearMap.ext
      intro a
      obtain ⟨p, rfl⟩ := mapQuotientPiece_surjective I d a
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change liftQuotientDecomposition I (q (p : A)) =
        DirectSum.of (fun j => ↥(ℬ j)) d (mapQuotientPiece I d p)
      rw [liftQuotientDecomposition_apply]
      change DirectSum.lmap (mapQuotientPiece I) (DirectSum.decompose 𝒜 (p : A)) = _
      rw [DirectSum.decompose_coe, DirectSum.lmap_of])

/-- The native ring quotient by a homogeneous ideal is graded by the quotient
images of the original graded components. -/
instance homogeneousQuotientGradedAlgebra : GradedAlgebra ℬ where
  toDecomposition := homogeneousQuotientDecomposition I
  one_mem := ⟨1, SetLike.one_mem_graded 𝒜, map_one q⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩
    exact ⟨p * p', SetLike.mul_mem_graded hp hp', map_mul q p p'⟩

/-- The usual quotient homomorphism, bundled as a graded ring homomorphism. -/
def homogeneousQuotientMk : 𝒜 →+*ᵍ ℬ where
  toRingHom := Ideal.Quotient.mk I.toIdeal
  map_mem hp := ⟨_, hp, rfl⟩

@[simp]
theorem homogeneousQuotientMk_apply (p : A) :
    homogeneousQuotientMk I p = Ideal.Quotient.mk I.toIdeal p := rfl

theorem homogeneousQuotientMk_gradedAddHom_surjective (d : ℕ) :
    Function.Surjective ((homogeneousQuotientMk I).gradedAddHom d) :=
  mapQuotientPiece_surjective I d

end QtSelection.Algebra
