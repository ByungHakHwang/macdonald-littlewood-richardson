import QtSelection.Geometry.Canonical.AffineCoherentPushforward
import QtSelection.Geometry.Canonical.ProjectivePolynomialPresentation
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent

/-!
# Presentations of finite direct images on projective space
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u


variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "P" => projectiveSpace R (m + 1)
local notation "B" => projectiveTwistSheafBiproduct R m

/-- Existence of a finite homogeneous matrix presentation with all twist
exponents at least the given bound, and every relation exponent at least
each generator exponent. -/
def HasPolynomialTwistPresentation (M : (P).Modules) (D : ℕ) : Prop :=
  ∃ (I J : Type u) (_ : Fintype I) (_ : Fintype J) (a : I → ℕ) (b : J → ℕ)
    (p : ∀ i j, ProjectiveTwistMatrixEntry R m (b j) (a i)) (g : B a ⟶ M),
    (∀ i, D ≤ a i) ∧ (∀ j, D ≤ b j) ∧ (∀ i j, a i ≤ b j) ∧
    ∃ h : projectiveTwistSheafMatrixMap R m b a p ≫ g = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ g h))

/-- A presentation transfers to an isomorphic sheaf by postcomposing
its quotient map with the given isomorphism. -/
theorem HasPolynomialTwistPresentation.of_iso {M N : (P).Modules} {D : ℕ}
    (hM : HasPolynomialTwistPresentation R m M D) (e : M ≅ N) :
    HasPolynomialTwistPresentation R m N D := by
  obtain ⟨I, J, hI, hJ, a, b, p, g, ha, hb, hab, h, ⟨hi⟩⟩ := hM
  have h' : projectiveTwistSheafMatrixMap R m b a p ≫ (g ≫ e.hom) = 0 := by
    rw [← Category.assoc, h, zero_comp]
  refine ⟨I, J, hI, hJ, a, b, p, g ≫ e.hom, ha, hb, hab, h', ⟨?_⟩⟩
  exact IsColimit.ofIsoColimit hi (Cofork.ext e (by rfl))

variable [IsNoetherianRing R]

/-- For a finite morphism to projective space, quasi-coherence and finite
sections on the inverse images of the standard opens suffice for a
finite homogeneous presentation of the actual direct image. -/
theorem hasPolynomialTwistPresentation_finitePushforward {Y : Scheme.{u}}
    (f : Y ⟶ P) [IsFinite f] (M : Y.Modules) [M.IsQuasicoherent]
    (hM : ∀ i, Module.Finite Γ(Y, f ⁻¹ᵁ ProjSpace.twistingCover R (m + 1) i)
      Γ(M, f ⁻¹ᵁ ProjSpace.twistingCover R (m + 1) i)) (D : ℕ) :
    HasPolynomialTwistPresentation R m ((Scheme.Modules.pushforward f).obj M) D := by
  apply exists_projectivePolynomialPresentation R m
  · exact isQuasicoherent_affinePushforward f M
  · intro i
    exact moduleFinite_affineSections_of_finitePushforward_of_moduleFinite f M _
      (Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R (m + 1) i.down) (by decide)) (hM i)

/-- The actual structure direct image along a finite morphism to
projective space admits a finite homogeneous presentation. -/
theorem hasPolynomialTwistPresentation_finiteStructurePushforward {Y : Scheme.{u}}
    (f : Y ⟶ P) [IsFinite f] (D : ℕ) :
    HasPolynomialTwistPresentation R m ((Scheme.Modules.pushforward f).obj
      (SheafOfModules.unit Y.ringCatSheaf)) D := by
  have := Cohomology.structureUnit_isQuasicoherent Y
  apply hasPolynomialTwistPresentation_finitePushforward R m f _
  intro i
  let U := ProjSpace.twistingCover R (m + 1) i
  change Module.Finite Γ(Y, f ⁻¹ᵁ U) Γ(Y, f ⁻¹ᵁ U)
  infer_instance

/-- A finite morphism followed by a closed projective embedding gives
the corresponding presentation of the iterated direct image, whose
inner direct image is still the actual module on the closed subscheme. -/
theorem hasPolynomialTwistPresentation_closedFiniteStructurePushforward
    {Y N : Scheme.{u}} (p : Y ⟶ N) [IsFinite p] (i : N ⟶ P) [IsClosedImmersion i] (D : ℕ) :
    HasPolynomialTwistPresentation R m ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf))) D :=
  (hasPolynomialTwistPresentation_finiteStructurePushforward R m (p ≫ i) D).of_iso R m
    ((Scheme.Modules.pushforwardComp p i).symm.app _)

end QtSelection.Geometry.Canonical.ProjectiveSpace
