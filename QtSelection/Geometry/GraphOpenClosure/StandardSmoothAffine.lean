import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Standard smooth affine neighborhoods over a field

A smooth point admits a standard smooth affine chart inside any of its open
neighborhoods. The chart's structural map is the spectrum map of its
coefficient algebra structure.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

/-- Choose a standard smooth affine chart around a smooth point, with image
inside a prescribed open neighborhood. -/
theorem exists_standardSmoothAffine_neighborhood {K : Type u} [Field K]
    {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation π]
    (x : X) (hx : x ∈ π.smoothLocus) (W : X.Opens) (hxW : x ∈ W) :
    ∃ (R : CommRingCat.{u}) (A : Algebra K R) (a : Spec R ⟶ X),
      letI := A
      Algebra.IsStandardSmooth K R ∧ IsOpenImmersion a ∧ a ≫ π = Spec.algebraMap K R ∧
        x ∈ Set.range a ∧ Set.range a ⊆ W := by
  let U := W ⊓ π.smoothLocus
  let y : U := ⟨x, hxW, hx⟩
  let f := U.ι ≫ π
  have hsmooth : f.smoothLocus = ⊤ := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq U.ι π]
    exact top_unique fun p _ ↦ p.property.2
  let : Smooth f := Scheme.Hom.smoothLocus_eq_top_iff.mp hsmooth
  obtain ⟨B, hB, V, hV, hy, hVB, hStd⟩ := Smooth.exists_isStandardSmooth f y
  have hfBy : f y ∈ B := hVB hy
  have hBtop : B = ⊤ := by
    apply top_unique
    intro p _
    exact Subsingleton.elim (f y) p ▸ hfBy
  subst B
  let R := Γ((U : Scheme), V)
  let τ := f.appLE ⊤ V hVB
  let ε := (Scheme.ΓSpecIso (CommRingCat.of K)).symm
  let φ := ε.hom ≫ τ
  let A : Algebra K R := φ.hom.toAlgebra
  let a := hV.fromSpec ≫ U.ι
  refine ⟨R, A, a, ?_, inferInstance, ?_, ?_, ?_⟩
  · change φ.hom.IsStandardSmooth
    exact RingHom.isStandardSmooth_respectsIso.2 τ.hom ε.commRingCatIsoToRingEquiv hStd
  · change (hV.fromSpec ≫ U.ι) ≫ π = Spec.map φ
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hB hV hVB,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  · have hy' : y ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hy
    obtain ⟨z, hz⟩ := hy'
    exact ⟨z, (Scheme.Hom.comp_apply _ _ _).trans (congrArg U.ι hz)⟩
  · rintro _ ⟨z, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (hV.fromSpec z).property.1

end QtSelection.Geometry
