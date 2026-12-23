import QtSelection.Geometry.AffineFamily.ResidualSocleFrame

/-!
# Scalar extension of a residual line in fixed coordinates
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open MvPolynomial

set_option backward.isDefEq.respectTransparency false

variable {R σ : Type*} [CommRing R] {n : ℕ}
variable {G : AffineFamily σ R (n + 1)} {c : σ → R}

/-- The quotient of the smaller family recovers the original difference line
as the kernel of the nested restriction map. -/
theorem ResidualSubline.containmentKernel_smallerFamily (W : ResidualSubline G c) :
    containmentKernel W.smallerFamily G W.le_smallerIdeal = W.line := by
  ext z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [LinearMap.mem_ker]
  change containmentQuotient W.smallerFamily G W.le_smallerIdeal
    (Ideal.Quotient.mk G.ideal p) = 0 ↔ _
  rw [containmentQuotient_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact W.mem_smallerIdeal p

section Coordinates

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "H₁" => H.baseChange (algebraMap K R₁)
local notation "H₂" => H.baseChange (algebraMap K R₂)
set_option hygiene true

variable {K R₁ R₂ : Type u} [Field K] [CommRing R₁] [CommRing R₂]
  [Algebra K R₁] [Algebra K R₂] [Algebra R₁ R₂] [IsScalarTower K R₁ R₂]
  {τ ι : Type*} [Finite τ] [Fintype ι]
variable (H : AffineFamily τ K (n + 1)) (d : τ → K)
  (b : Module.Basis ι K (residualPointSocle H d))

variable (W₁ : ResidualSubline (H.baseChange (algebraMap K R₁)) ((algebraMap K R₁) ∘ d))
variable (W₂ : ResidualSubline (H.baseChange (algebraMap K R₂)) ((algebraMap K R₂) ∘ d))

/-- The two smaller families agree after changing coefficients when the
chosen residual generators agree in the fixed socle coordinates. -/
theorem ResidualSubline.smallerFamily_baseChange_of_coordinateSpan
    (v : ι → R₁)
    (h₁ : W₁.line = Submodule.span R₁ {fixedResidualSocleCoordinates H d b R₁ v})
    (h₂ : W₂.line =
      Submodule.span R₂ {fixedResidualSocleCoordinates H d b R₂ (fun j ↦ algebraMap R₁ R₂ (v j))}) :
    W₁.smallerFamily.baseChange (algebraMap R₁ R₂) = W₂.smallerFamily := by
  let q := fixedFamilyBaseChangeTowerQuotientEquiv (R := R₁) (T := R₂) H
  let J := (H₁).baseChange (algebraMap R₁ R₂)
  let F := W₁.smallerFamily.baseChange (algebraMap R₁ R₂)
  let hF : J.ideal ≤ F.ideal := baseChange_ideal_le _ _ W₁.le_smallerIdeal _
  have hTransport : (containmentKernel F J hF).map q.toLinearMap = W₂.line := by
    rw [containmentKernel_baseChange_of_span R₂ W₁.smallerFamily H₁ W₁.le_smallerIdeal
        (fixedResidualSocleCoordinates H d b R₁ v) (W₁.containmentKernel_smallerFamily.trans h₁),
      Submodule.map_span, Set.image_singleton, h₂]
    change Submodule.span R₂ {(fixedFamilyBaseChangeTowerQuotientEquiv H
      (quotientBaseChangeEquiv (S := R₂) (AffineFamily.ideal H₁)
        (1 ⊗ₜ[R₁] fixedResidualSocleCoordinates H d b R₁ v)))} = _
    rw [fixedResidualSocleCoordinates_baseChange]
  apply AffineFamily.ext
  ext p
  change p ∈ F.ideal ↔ p ∈ W₂.smallerIdeal
  have hmp : Ideal.Quotient.mk J.ideal p ∈ containmentKernel F J hF ↔ p ∈ F.ideal := by
    rw [LinearMap.mem_ker]
    change containmentQuotient F J hF (Ideal.Quotient.mk J.ideal p) = 0 ↔ _
    rw [containmentQuotient_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hp : q (Ideal.Quotient.mk J.ideal p) = Ideal.Quotient.mk (AffineFamily.ideal H₂) p :=
    Ideal.quotientEquivAlgOfEq_mk _ _ _
  rw [← hmp, W₂.mem_smallerIdeal, ← hp, ← hTransport]
  constructor
  · intro hm
    exact Submodule.mem_map.mpr ⟨_, hm, rfl⟩
  · intro hm
    obtain ⟨z, hz, he⟩ := Submodule.mem_map.mp hm
    exact q.injective he ▸ hz

end Coordinates

end QtSelection.Geometry.AffineFamily
