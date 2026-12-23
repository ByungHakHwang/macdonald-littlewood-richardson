import QtSelection.Geometry.Canonical.AffineDeterminantTensorFunctional
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantAffineRefinement
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapDeterminantGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapSections

/-!
# Larger determinant coefficients on the second ordered overlap chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

private theorem ringHomComp_eq_of_specMapComp_eq {R A T B : Type u}
    [CommRing R] [CommRing A] [CommRing T] [CommRing B]
    (f : R →+* T) (g : A →+* B) (r : R →+* A) (s : T →+* B)
    (h : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom r) =
      Spec.map (CommRingCat.ofHom s) ≫ Spec.map (CommRingCat.ofHom f)) :
    s.comp f = g.comp r := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of B ↦ φ.hom) (Spec.map_injective h.symm)

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D' E'
local notation "A" => nestedOrderedChartTensorRing K D' E'
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B" => orderedChartFiberRing K D' T
local notation "f" => orderedNestedOverlapSecondCoeffOverSmaller K k D E D' E'
local notation "g" => orderedChartFiberCoefficientHom K D' R T (f)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "q" => Spec.algebraMap A B
local notation "a" => Spec.algebraMap R T
local notation "a₁" => Spec.algebraMap (nestedChartRing K D E) T
local notation "b" => Spec.algebraMap R A
local notation "b'" => Spec.algebraMap T B
local notation "p" => orderedNestedTensorChartBasePoint K k D' E'
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)))
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "U" => (j') ⁻¹ᵁ (V)
local notation "Y" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "N[" H₀ "]" =>
  (ModuleCat.restrictScalars (algebraMap T B)).obj (ModuleCat.of B (B ⊗[T] H₀))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapSecondSmallerAlgebra

local instance orderedLargerDeterminantOverlapSecondBaseAlgebra : Algebra R T :=
  (nestedChartOverlapSecondCoeffHom K D E D' E' hn hm).toRingHom.toAlgebra

local instance orderedLargerDeterminantOverlapSecondCoefficientAlgebra : Algebra A B :=
  (g).toRingHom.toAlgebra

local instance orderedLargerDeterminantOverlapSecondRightScalarAlgebra : Algebra R B :=
  ((algebraMap T B).comp (algebraMap R T)).toAlgebra

local instance orderedLargerDeterminantOverlapSecondRightTower :
    @IsScalarTower R T B
      (orderedLargerDeterminantOverlapSecondBaseAlgebra K k D E D' E').toSMul
      (inferInstance : Algebra T B).toSMul
      (orderedLargerDeterminantOverlapSecondRightScalarAlgebra K k D E D' E').toSMul :=
  @IsScalarTower.of_algebraMap_eq R T B _ _ _
    (orderedLargerDeterminantOverlapSecondBaseAlgebra K k D E D' E') _
    (orderedLargerDeterminantOverlapSecondRightScalarAlgebra K k D E D' E') fun _ ↦ rfl

local instance orderedLargerDeterminantOverlapSecondLeftTower :
    @IsScalarTower R A B (inferInstance : Algebra R A).toSMul
      (orderedLargerDeterminantOverlapSecondCoefficientAlgebra K k D E D' E').toSMul
      (orderedLargerDeterminantOverlapSecondRightScalarAlgebra K k D E D' E').toSMul := by
  apply @IsScalarTower.of_algebraMap_eq R A B _ _ _ _
    (orderedLargerDeterminantOverlapSecondCoefficientAlgebra K k D E D' E')
    (orderedLargerDeterminantOverlapSecondRightScalarAlgebra K k D E D' E')
  intro r
  exact DFunLike.congr_fun
    (ringHomComp_eq_of_specMapComp_eq (f).toRingHom (g).toRingHom
      (algebraMap R A) (algebraMap T B)
      (orderedChartFiberCoefficientHom_specMap_algebraMap K D' R T (f))) r

omit [Algebra ℚ K] in
private theorem orderedLargerDeterminantOverlapSecondBaseMap :
    (a) = nestedChartOverlapSecondInclusion K D E D' E' hn hm :=
  nestedChartOverlapSecondCoeffHom_specMap K D E D' E' hn hm

private theorem orderedLargerDeterminantOverlapSecondPullback : IsPullback (b') (q) (a) (b) := by
  rw [orderedLargerDeterminantOverlapSecondBaseMap K k D E D' E']
  exact orderedNestedOverlapSecondCoefficient_isPullback K k D E D' E'

local instance orderedLargerDeterminantOverlapSecondBaseOpen : IsOpenImmersion (a) := by
  rw [orderedLargerDeterminantOverlapSecondBaseMap K k D E D' E']
  infer_instance

local instance orderedLargerDeterminantOverlapSecondOrderedOpen : IsOpenImmersion (q) := by
  rw [← (orderedLargerDeterminantOverlapSecondPullback K k D E D' E').isoPullback_hom_snd]
  infer_instance

private theorem orderedLargerDeterminantOverlapSecondRange :
    (q).opensRange = (b) ⁻¹ᵁ (a).opensRange := by
  simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (orderedLargerDeterminantOverlapSecondPullback K k D E D' E')
      (⊤ : (Spec (CommRingCat.of T)).Opens)

omit [Algebra ℚ K] in
/-- Both affine parametrizations give the same map to the ordinary incidence. -/
theorem orderedLargerDeterminantOverlapSecondComposite : (a) ≫ (j') = (a₁) ≫ (j) :=
  (congrArg (fun t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R) ↦ t ≫ j')
    (orderedLargerDeterminantOverlapSecondBaseMap K k D E D' E')).trans
    (nestedChartOverlapSecondInclusion_comp K D E D' E' hn hm)

omit [Algebra ℚ K] in
/-- The second parametrization has image the actual common Ferrers open. -/
theorem orderedLargerDeterminantOverlapSecondImage :
    (a ≫ j') ''ᵁ (⊤ : (Spec (CommRingCat.of T)).Opens) = (V) := by
  let h := orderedLargerDeterminantOverlapSecondComposite K k D E D' E'
  let v : (Y).Opens → Set (Y) := fun W₀ ↦ W₀
  have h₂ : v ((a ≫ j') ''ᵁ ⊤) = Set.range (a ≫ j') :=
    congrArg v ((a ≫ j').image_top_eq_opensRange)
  have h₁ : Set.range (a₁ ≫ j) = v (V) :=
    congrArg v (nestedChartOverlap_opensRange K D E D' E' hn hm)
  exact SetLike.coe_injective (h₂.trans
    ((congrArg (fun t : Spec (CommRingCat.of T) ⟶ (Y) ↦ Set.range t) h).trans h₁))

omit [Algebra ℚ K] in
private theorem orderedLargerDeterminantOverlapSecondPreimage :
    (U) = (a) ''ᵁ (⊤ : (Spec (CommRingCat.of T)).Opens) := by
  let W : (Spec (CommRingCat.of T)).Opens := ⊤
  calc
    (U) = (j') ⁻¹ᵁ ((a ≫ j') ''ᵁ W) :=
      congrArg (fun V₀ : (Y).Opens ↦ (j') ⁻¹ᵁ V₀)
        (orderedLargerDeterminantOverlapSecondImage K k D E D' E').symm
    _ = (j') ⁻¹ᵁ ((j') ''ᵁ ((a) ''ᵁ W)) :=
      congrArg (fun V₀ : (Y).Opens ↦ (j') ⁻¹ᵁ V₀) (Scheme.Hom.comp_image (a) (j') W)
    _ = (a) ''ᵁ W := (j').preimage_image_eq ((a) ''ᵁ W)

variable [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The second genuine overlap section module identifies with the native
determinant tensors over the common ordered affine algebra. -/
def orderedNestedOverlapSecondDeterminantSectionIso
    (H' : ModuleCat.{u} T) (d : T ⊗[R] (H) ≃ₗ[T] H') :
    (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj ((G).restrict (a ≫ j')) ≅ N[H'] :=
  orderedLargerDeterminantAffineRefinementSectionIso K k D' E' T B H' d
    (orderedLargerDeterminantOverlapSecondPullback K k D E D' E').w.symm
    (orderedLargerDeterminantOverlapSecondRange K k D E D' E')

/-- Read the actual determinant section on the common open in the
sections of the second affine parametrization. -/
def orderedNestedOverlapSecondDeterminantSection (x : Γ(G, V)) :
    (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj ((G).restrict (a ≫ j')) :=
  (G).presheaf.map (eqToHom (orderedLargerDeterminantOverlapSecondImage K k D E D' E')).op x

/-- The second-chart generator has the prescribed tensor coefficient
in the actual common affine section module. -/
theorem orderedNestedOverlapSecondDeterminantSectionIso_hom_generator
    (H' : ModuleCat.{u} T) (d : T ⊗[R] (H) ≃ₗ[T] H') (z : A ⊗[R] (H)) :
    (orderedNestedOverlapSecondDeterminantSectionIso K k D E D' E' H' d).hom
      (orderedNestedOverlapSecondDeterminantSection K k D E D' E'
        (orderedNestedOverlapDeterminantGenerator_second K k D E D' E' z)) =
    (show N[H'] from affineDeterminantTensorCoefficientEquiv R A T B H H' d ((1 : B) ⊗ₜ[A] z)) := by
  have hV := orderedLargerDeterminantOverlapSecondImage K k D E D' E'
  have hJ : (j') ''ᵁ (U) = (V) :=
    ((j').image_preimage_eq_opensRange_inf (V)).trans (inf_eq_right.mpr inf_le_right)
  -- Each step below compares one definition with its value, outside the large isomorphisms.
  have h₁ : orderedNestedOverlapDeterminantGenerator_second K k D E D' E' z =
      (G).presheaf.map (eqToHom hJ.symm).op
        (orderedCanonicalDualChartDeterminantGenerator K k D' E' (U) z) := rfl
  have h₂ : orderedCanonicalDualChartDeterminantGenerator K k D' E' (U) z =
      (orderedCanonicalDualTargetChartCoordinates K k D' E').inv.app (U)
        (affineDeterminantPullbackGenerator R A H (U) z) := rfl
  have h₃ (x : Γ(G, V)) : orderedNestedOverlapSecondDeterminantSection K k D E D' E' x =
      (G).presheaf.map (eqToHom hV).op x := rfl
  exact moduleIso_hom_apply_of_heq
    (r' := orderedLargerDeterminantAffineRefinementSectionIso K k D' E' T B H' d
      (orderedLargerDeterminantOverlapSecondPullback K k D E D' E').w.symm
      (orderedLargerDeterminantOverlapSecondRange K k D E D' E')) rfl (HEq.refl _)
    (((congrArg (orderedNestedOverlapSecondDeterminantSection K k D E D' E') h₁).trans (h₃ _)).trans
      ((schemeModule_presheaf_map_eqToHom_eqToHom (G) hV hJ.symm (hV.trans hJ.symm) _).trans
        (congrArg (fun x ↦ (G).presheaf.map (eqToHom (hV.trans hJ.symm)).op x) h₂)))
    (orderedLargerDeterminantAffineRefinementSectionIso_hom_nativeOn K k D' E' T B H' d
      (orderedLargerDeterminantOverlapSecondPullback K k D E D' E').w.symm
      (orderedLargerDeterminantOverlapSecondRange K k D E D' E') (U)
      (orderedLargerDeterminantOverlapSecondPreimage K k D E D' E') (hV.trans hJ.symm) z)
    HEq.rfl

/-- A simple second-chart determinant tensor goes to the coefficient
of its ordered factor and the base change of its determinant factor. -/
theorem orderedNestedOverlapSecondDeterminantSectionIso_hom_generator_tmul
    (H' : ModuleCat.{u} T) (d : T ⊗[R] (H) ≃ₗ[T] H') (x : A) (ℓ : H) :
    (orderedNestedOverlapSecondDeterminantSectionIso K k D E D' E' H' d).hom
      (orderedNestedOverlapSecondDeterminantSection K k D E D' E'
        (orderedNestedOverlapDeterminantGenerator_second K k D E D' E' (x ⊗ₜ[R] ℓ))) =
    (show N[H'] from (g) x ⊗ₜ[T] d ((1 : T) ⊗ₜ[R] ℓ)) :=
  (orderedNestedOverlapSecondDeterminantSectionIso_hom_generator K k D E D' E' H' d _).trans
    (affineDeterminantTensorCoefficientEquiv_one_tmul R A T B H H' d x ℓ)

/-- Evaluation of a second-chart determinant functional commutes with
extension to the common affine chart. -/
theorem orderedNestedOverlapSecondDeterminantSectionIso_hom_generator_functional
    (H' : ModuleCat.{u} T) (d : T ⊗[R] (H) ≃ₗ[T] H')
    (ℓ : (H) →ₗ[R] R) (ℓ' : H' →ₗ[T] T)
    (hℓ : ∀ x : (H), ℓ' (d ((1 : T) ⊗ₜ[R] x)) = algebraMap R T (ℓ x))
    (z : A ⊗[R] (H)) :
    affineDeterminantTensorFunctional T B H' ℓ'
      ((orderedNestedOverlapSecondDeterminantSectionIso K k D E D' E' H' d).hom
        (orderedNestedOverlapSecondDeterminantSection K k D E D' E'
          (orderedNestedOverlapDeterminantGenerator_second K k D E D' E' z))) =
    (g) (affineDeterminantTensorFunctional R A H ℓ z) := by
  have h := orderedNestedOverlapSecondDeterminantSectionIso_hom_generator K k D E D' E' H' d z
  exact (congrArg (fun y : N[H'] ↦ affineDeterminantTensorFunctional T B H' ℓ' y) h).trans
    (affineDeterminantTensorCoefficientEquiv_functional R A T B H H' d ℓ ℓ' hℓ z)

end QtSelection.Geometry.MonomialChart.Atlas
