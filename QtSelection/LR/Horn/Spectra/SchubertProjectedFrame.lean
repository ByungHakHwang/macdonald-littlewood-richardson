import QtSelection.LR.Horn.Spectra.SchubertGrassmannianTopology

/-!
# Continuity of the plane spanned by an injective frame

The projector onto the range of an injective frame `A` is the Gram
formula `A (A† A)⁻¹ A†`. Its continuity gives the forward maps of the
usual Grassmannian charts.
-/

noncomputable section

open scoped InnerProductSpace

namespace QtSelection.LR.Horn

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
private theorem isUnit_adjoint_comp_of_injective [CompleteSpace D] [CompleteSpace E]
    (A : D →L[ℂ] E) (hA : Function.Injective A) :
    IsUnit (A.adjoint.comp A) := by
  let G := A.adjoint.comp A
  have hInj : Function.Injective G.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    change (A.adjoint.comp A).ker = ⊥
    rw [ContinuousLinearMap.ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hA
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩

omit [FiniteDimensional ℂ E] in
/-- The orthogonal projection onto an injective frame is expressed by
the inverse Gram operator on its coordinate space. -/
theorem starProjection_range_eq_gram [CompleteSpace D] [CompleteSpace E]
    (A : D →L[ℂ] E) (hA : Function.Injective A) :
    A.toLinearMap.range.starProjection = A.comp ((Ring.inverse (A.adjoint.comp A)).comp A.adjoint) := by
  let G := A.adjoint.comp A
  let R := Ring.inverse G
  have hG := isUnit_adjoint_comp_of_injective A hA
  have hInv (x : D) : A.adjoint (A (R x)) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel G hG) x
  apply ContinuousLinearMap.ext
  intro x
  let y := A (R (A.adjoint x))
  change A.toLinearMap.range.starProjection x = y
  apply Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ _)
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  change ⟪A v, x - y⟫_ℂ = 0
  rw [← A.adjoint_inner_right, map_sub]
  change ⟪v, A.adjoint x - A.adjoint (A (R (A.adjoint x)))⟫_ℂ = 0
  rw [hInv, sub_self, inner_zero_right]

/-- The span of an injective continuous linear map has the rank of its
coordinate space. -/
def GrassmannianSpace.ofInjectiveFrame (A : {A : D →L[ℂ] E // Function.Injective A}) :
    GrassmannianSpace E (Module.finrank ℂ D) :=
  ⟨A.val.toLinearMap.range, LinearMap.finrank_range_of_inj A.property⟩

/-- The plane spanned by an injective frame varies continuously. -/
theorem GrassmannianSpace.continuous_ofInjectiveFrame :
    Continuous (GrassmannianSpace.ofInjectiveFrame (D := D) (E := E)) := by
  let _ : CompleteSpace D := FiniteDimensional.complete ℂ D
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  apply continuous_induced_rng.mpr
  have hEq : GrassmannianSpace.projector ∘ GrassmannianSpace.ofInjectiveFrame =
      (fun A : {A : D →L[ℂ] E // Function.Injective A} ↦
        A.val.comp ((Ring.inverse (A.val.adjoint.comp A.val)).comp A.val.adjoint)) := by
    funext A
    exact starProjection_range_eq_gram A.val A.property
  rw [hEq]
  let G (A : {A : D →L[ℂ] E // Function.Injective A}) := A.val.adjoint.comp A.val
  have hFrame : Continuous (fun A : {A : D →L[ℂ] E // Function.Injective A} ↦ A.val) := continuous_subtype_val
  have hAdj : Continuous (fun A : {A : D →L[ℂ] E // Function.Injective A} ↦ A.val.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hFrame
  have hG : Continuous G := hAdj.clm_comp hFrame
  have hInv : Continuous (fun A ↦ Ring.inverse (G A)) := by
    rw [continuous_iff_continuousAt]
    intro A
    have hUnit := isUnit_adjoint_comp_of_injective A.val A.property
    obtain ⟨u, hu⟩ := hUnit
    have hR : ContinuousAt Ring.inverse (G A) := by
      change ContinuousAt Ring.inverse (A.val.adjoint.comp A.val)
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hR.comp' hG.continuousAt
  exact hFrame.clm_comp (hInv.clm_comp hAdj)

end QtSelection.LR.Horn
