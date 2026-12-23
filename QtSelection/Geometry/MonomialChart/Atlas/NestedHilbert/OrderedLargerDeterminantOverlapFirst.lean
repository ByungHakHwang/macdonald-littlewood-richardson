import QtSelection.Geometry.Canonical.AffineDeterminantTensorFunctional
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantAffineRefinement
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapDeterminantGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedOverlapSections

/-!
# Larger determinant coefficients on the first ordered overlap chart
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

set_option hygiene false
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "T" => nestedChartOverlapRing K D E D' E'
local notation "B" => orderedChartFiberRing K D T
local notation "f" => orderedNestedOverlapFirstCoeffOverSmaller K k D E D' E'
local notation "g" => orderedChartFiberCoefficientHom K D R T (f)
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "j'" => nestedChartToGlobal K D' E' hn hm
local notation "q" => Spec.algebraMap A B
local notation "a" => Spec.algebraMap R T
local notation "b" => Spec.algebraMap R A
local notation "b'" => Spec.algebraMap T B
local notation "p" => orderedNestedTensorChartBasePoint K k D E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)))
local notation "G" => orderedNestedLargerDeterminantDirectImage K k
local notation "V" => (j).opensRange ⊓ (j').opensRange
local notation "U" => (j) ⁻¹ᵁ (V)
local notation "N" => (ModuleCat.restrictScalars (algebraMap T B)).obj (ModuleCat.of B (B ⊗[T] H'))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  (D' : FerrersIndex.{u} (k + 1)) (E' : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

attribute [local instance] nestedChartOverlapAlgebra orderedNestedOverlapFirstSmallerAlgebra

local instance orderedLargerDeterminantOverlapFirstCoefficientAlgebra : Algebra A B :=
  (g).toRingHom.toAlgebra

local instance orderedLargerDeterminantOverlapFirstRightScalarAlgebra : Algebra R B :=
  ((algebraMap T B).comp (algebraMap R T)).toAlgebra

local instance orderedLargerDeterminantOverlapFirstRightTower :
    @IsScalarTower R T B (inferInstance : Algebra R T).toSMul (inferInstance : Algebra T B).toSMul
      (orderedLargerDeterminantOverlapFirstRightScalarAlgebra K k D E D' E').toSMul :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

local instance orderedLargerDeterminantOverlapFirstLeftTower :
    @IsScalarTower R A B (inferInstance : Algebra R A).toSMul
      (orderedLargerDeterminantOverlapFirstCoefficientAlgebra K k D E D' E').toSMul
      (orderedLargerDeterminantOverlapFirstRightScalarAlgebra K k D E D' E').toSMul := by
  have h := (orderedChartFiberCoefficientHom_specMap_algebraMap K D R T (f)).symm
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Spec.map_injective h))

omit [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
private theorem orderedLargerDeterminantOverlapFirstPullback : IsPullback (b') (q) (a) (b) :=
  orderedNestedOverlapFirstCoefficient_isPullback K k D E D' E'

local instance orderedLargerDeterminantOverlapFirstBaseOpen : IsOpenImmersion (a) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway («R» := CommRingCat.of R)
    (nestedChartOverlapDeterminant K D E D' E')

local instance orderedLargerDeterminantOverlapFirstOrderedOpen : IsOpenImmersion (q) := by
  rw [← (orderedLargerDeterminantOverlapFirstPullback K k D E D' E').isoPullback_hom_snd]
  infer_instance

omit [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
private theorem orderedLargerDeterminantOverlapFirstRange :
    (q).opensRange = (b) ⁻¹ᵁ (a).opensRange := by
  simpa only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (orderedLargerDeterminantOverlapFirstPullback K k D E D' E')
      (⊤ : (Spec (CommRingCat.of T)).Opens)

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
/-- The first affine parametrization has image equal to the common open. -/
theorem orderedLargerDeterminantOverlapFirstImage :
    (a ≫ j) ''ᵁ (⊤ : (Spec (CommRingCat.of T)).Opens) = (V) :=
  (a ≫ j).image_top_eq_opensRange.trans (nestedChartOverlap_opensRange K D E D' E' hn hm)

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K hn)] in
private theorem orderedLargerDeterminantOverlapFirstPreimage :
    (U) = (a) ''ᵁ (⊤ : (Spec (CommRingCat.of T)).Opens) := by
  rw [← orderedLargerDeterminantOverlapFirstImage K k D E D' E',
    Scheme.Hom.comp_image, Scheme.Hom.preimage_image_eq]

variable (H' : ModuleCat.{u} (nestedChartOverlapRing K D E D' E'))

/-- The first genuine overlap section module identifies with the native
determinant tensors over the common ordered affine algebra. -/
def orderedNestedOverlapFirstDeterminantSectionIso (d : T ⊗[R] H ≃ₗ[T] H') :
    (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj ((G).restrict (a ≫ j)) ≅ N := by
  let hC : (q) ≫ (b) = (b') ≫ (a) :=
    (orderedLargerDeterminantOverlapFirstPullback K k D E D' E').w.symm
  let hR : (q).opensRange = (b) ⁻¹ᵁ (a).opensRange :=
    orderedLargerDeterminantOverlapFirstRange K k D E D' E'
  exact orderedLargerDeterminantAffineRefinementSectionIso K k D E T B H' d hC hR

/-- Read the actual determinant section on the common open in the
sections of the first affine parametrization. -/
def orderedNestedOverlapFirstDeterminantSection (x : Γ(G, V)) :
    (moduleSpecΓFunctor («R» := CommRingCat.of T)).obj ((G).restrict (a ≫ j)) :=
  (G).presheaf.map (eqToHom (orderedLargerDeterminantOverlapFirstImage K k D E D' E')).op x

/-- The first-chart generator has the prescribed tensor coefficient
in the actual common affine section module. -/
theorem orderedNestedOverlapFirstDeterminantSectionIso_hom_generator (d : T ⊗[R] H ≃ₗ[T] H')
    (z : A ⊗[R] H) :
    (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' H' d).hom
      (orderedNestedOverlapFirstDeterminantSection K k D E D' E'
        (orderedNestedOverlapDeterminantGenerator_first K k D E D' E' z)) =
    (show N from affineDeterminantTensorCoefficientEquiv R A T B H H' d ((1 : B) ⊗ₜ[A] z)) := by
  have hV := orderedLargerDeterminantOverlapFirstImage K k D E D' E'
  have hJ : (j) ''ᵁ (U) = (V) :=
    ((j).image_preimage_eq_opensRange_inf (V)).trans (inf_eq_right.mpr inf_le_left)
  -- Each step below compares one definition with its value, outside the large isomorphisms.
  have h₁ : orderedNestedOverlapDeterminantGenerator_first K k D E D' E' z =
      (G).presheaf.map (eqToHom hJ.symm).op
        (orderedCanonicalDualChartDeterminantGenerator K k D E (U) z) := rfl
  have h₂ : orderedCanonicalDualChartDeterminantGenerator K k D E (U) z =
      (orderedCanonicalDualTargetChartCoordinates K k D E).inv.app (U)
        (affineDeterminantPullbackGenerator R A H (U) z) := rfl
  have h₃ (x : Γ(G, V)) : orderedNestedOverlapFirstDeterminantSection K k D E D' E' x =
      (G).presheaf.map (eqToHom hV).op x := rfl
  exact moduleIso_hom_apply_of_heq
    (r' := orderedLargerDeterminantAffineRefinementSectionIso K k D E T B H' d
      (orderedLargerDeterminantOverlapFirstPullback K k D E D' E').w.symm
      (orderedLargerDeterminantOverlapFirstRange K k D E D' E')) rfl (HEq.refl _)
    (((congrArg (orderedNestedOverlapFirstDeterminantSection K k D E D' E') h₁).trans (h₃ _)).trans
      ((schemeModule_presheaf_map_eqToHom_eqToHom (G) hV hJ.symm (hV.trans hJ.symm) _).trans
        (congrArg (fun x ↦ (G).presheaf.map (eqToHom (hV.trans hJ.symm)).op x) h₂)))
    (orderedLargerDeterminantAffineRefinementSectionIso_hom_nativeOn K k D E T B H' d
      (orderedLargerDeterminantOverlapFirstPullback K k D E D' E').w.symm
      (orderedLargerDeterminantOverlapFirstRange K k D E D' E') (U)
      (orderedLargerDeterminantOverlapFirstPreimage K k D E D' E') (hV.trans hJ.symm) z)
    HEq.rfl

/-- On a pure tensor the first overlap coordinate applies the ordered
coefficient homomorphism and the determinant-dual coefficient map. -/
theorem orderedNestedOverlapFirstDeterminantSectionIso_hom_generator_tmul
    (d : T ⊗[R] H ≃ₗ[T] H') (x : A) (l : H) :
    (orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' H' d).hom
      (orderedNestedOverlapFirstDeterminantSection K k D E D' E'
        (orderedNestedOverlapDeterminantGenerator_first K k D E D' E' (x ⊗ₜ[R] l))) =
    (show N from (g) x ⊗ₜ[T] d ((1 : T) ⊗ₜ[R] l)) :=
  (orderedNestedOverlapFirstDeterminantSectionIso_hom_generator K k D E D' E' H' d _).trans
    (affineDeterminantTensorCoefficientEquiv_one_tmul R A T B H H' d x l)

/-- The first overlap coordinate preserves evaluation by a
coefficient-extended determinant functional on each native generator. -/
theorem orderedNestedOverlapFirstDeterminantSectionIso_hom_generator_functional
    (d : T ⊗[R] H ≃ₗ[T] H') (v : H →ₗ[R] R) (v' : H' →ₗ[T] T)
    (hd : ∀ x : H, v' (d ((1 : T) ⊗ₜ[R] x)) = algebraMap R T (v x))
    (z : A ⊗[R] H) :
    affineDeterminantTensorFunctional T B H' v'
      ((orderedNestedOverlapFirstDeterminantSectionIso K k D E D' E' H' d).hom
        (orderedNestedOverlapFirstDeterminantSection K k D E D' E'
          (orderedNestedOverlapDeterminantGenerator_first K k D E D' E' z))) =
      (g) (affineDeterminantTensorFunctional R A H v z) :=
  (congrArg (affineDeterminantTensorFunctional T B H' v')
    (orderedNestedOverlapFirstDeterminantSectionIso_hom_generator K k D E D' E' H' d z)).trans
      (affineDeterminantTensorCoefficientEquiv_functional R A T B H H' d v v' hd z)

end QtSelection.Geometry.MonomialChart.Atlas
