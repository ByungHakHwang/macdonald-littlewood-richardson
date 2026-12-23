import QtSelection.Geometry.Canonical.AffinePushforwardFiniteProjective
import QtSelection.Geometry.Canonical.ClosedImmersionTopDualGluing
import QtSelection.Geometry.Canonical.PolynomialResolutionTwistAffineOpenProjective
import QtSelection.Geometry.Canonical.PolynomialResolutionTwistStalkConcentration
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomQuasicoherent
import QtSelection.Geometry.Canonical.SchemeModuleStalkExtTargetNaturality
import QtSelection.Geometry.Cohomology.ChainAugmentationExtension

/-!
# Adjunction for the canonical dual of a projective twist resolution
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits
open HomologicalComplex MvPolynomial QtSelection.Algebra

namespace QtSelection.Geometry.Canonical

universe u

section Resolution

set_option hygiene false
local notation "W" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "Q" => relativeExteriorCotangentSheaf κ (i ≫ f) s
local notation "Push" => Scheme.Modules.pushforward i
local notation "J" => (Push).obj (schemeModuleInternalHom M (Q))
set_option hygiene true

/-- Top duality for a resolution `K` of a closed direct image, with a coefficient line `N`
isomorphic to the absolute canonical line. The complex `L` and its maps `w t` are the reflected
dual of `K` and of the maps `v t`: a caller names them as its own statement does, so the kernel
does not compare homology objects of two spellings of one complex. -/
private theorem exists_topDualIso_of_resolution (κ : Type u) [CommRing κ] {X Y : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (f : Y ⟶ Spec (CommRingCat.of κ))
    (M : X.Modules) [M.IsQuasicoherent] (k s : ℕ) [(J).IsQuasicoherent]
    (K : CochainComplex Y.Modules ℤ) [K.IsStrictlyLE 0]
    (g : K ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj ((Push).obj M)) [QuasiIso g]
    (e : K.homology 0 ≅ (Push).obj M) {N : Y.Modules} (eN : N ≅ W)
    (hK : ∀ j : ℤ, (K.X j).IsQuasicoherent)
    (hProjective : ∀ (x : Y) (n : ℤ), Projective (schemeModuleStalk (K.X n) x))
    (hEval : ∀ (x : Y) (n : ℤ), Function.Bijective (schemeModuleInternalHomStalkEval (K.X n) N x))
    (hLine : ∀ x : Y, Nonempty (schemeModuleStalk N x ≃ₗ[Y.presheaf.stalk x] Y.presheaf.stalk x))
    (hTarget : ∀ y : X, Function.Bijective (schemeModuleInternalHomStalkEval M (Q) y))
    (hChart : ∀ y : X, ∃ U : Y.Opens, i y ∈ U ∧ Nonempty (ClosedImmersionAffineTopDualData κ i f M U k s) ∧
      (∀ n : ℤ, Module.Finite Γ(Y, U) Γ(K.X n, U)) ∧ (∀ n : ℤ, Module.Projective Γ(Y, U) Γ(K.X n, U)))
    {L : CochainComplex Y.Modules ℤ} (hL : L = schemeModuleReflectedInternalHom K N)
    (hD : ∀ j : ℤ, (L.X j).IsQuasicoherent)
    {T : Type u} (v : T → (K ⟶ K)) (w : T → (L ⟶ L)) (lifts : T → (M ⟶ M) → Prop)
    (hw : ∀ t, HEq (w t) (schemeModuleReflectedInternalHomMap (v t) N))
    (hv : ∀ t φ, lifts t φ → homologyMap (v t) 0 ≫ e.hom = e.hom ≫ (Push).map φ) :
    ∃ E : L.homology ((k + 1 : ℕ) : ℤ) ≅ (J), ∀ (t : T) (φ : M ⟶ M), lifts t φ →
      homologyMap (w t) ((k + 1 : ℕ) : ℤ) ≫ E.hom =
        E.hom ≫ (Push).map (schemeModuleInternalHomPrecomp (N := Q) φ) := by
  subst hL
  have h0 (p : ℤ) (hp : p ≠ 0) : IsZero (K.homology p) :=
    (isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ p hp).of_iso (asIso (homologyMap g p))
  let : K.IsGE 0 := (CochainComplex.isGE_iff K 0).mpr fun n hn ↦
    (exactAt_iff_isZero_homology K n).mpr (h0 n (ne_of_lt hn))
  let : K.IsLE 0 := (CochainComplex.isLE_iff K 0).mpr fun n hn ↦
    (exactAt_iff_isZero_homology K n).mpr (h0 n (ne_of_gt hn))
  let : (W).IsQuasicoherent := relativeExteriorCotangent_isQuasicoherent f _
  let eD := schemeModuleReflectedInternalHomPostcompIso K eN
  have hOff (x : Y) (hx : x ∉ Set.range i) : IsZero (schemeModuleStalk
      ((schemeModuleReflectedInternalHom K (W)).homology ((k + 1 : ℕ) : ℤ)) x) := by
    let S := schemeModuleStalkFunctor Y x
    let : CochainComplex.IsStrictlyLE ((S.mapHomologicalComplex (.up ℤ)).obj K) 0 :=
      (CochainComplex.isStrictlyLE_iff _ 0).mpr fun j hj ↦
        S.map_isZero (K.isZero_of_isStrictlyLE 0 j hj)
    let (j : ℤ) : Projective (schemeModuleStalk (K.X j) x) := hProjective x j
    exact (schemeModuleStalkExt_isZero_of_isZero x K _ N 0 g (hLine x).some (hEval x)
      (closedImmersionModulePushforwardStalk_isZero i M x hx) (k + 1)).of_iso
      (S.mapIso (homologyMapIso eD ((k + 1 : ℕ) : ℤ)).symm)
  obtain ⟨E, hE⟩ := exists_closedImmersionTopDualIso κ i f M k s K 0 e hK
    (fun j ↦ (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((schemeModuleInternalHomTargetFunctor (K.X (-j))).mapIso eN) (hD j))
    hProjective
    (fun x n ↦ schemeModuleInternalHomStalkEval_bijective_of_iso (Iso.refl _) eN.symm x (hEval x n))
    hTarget hOff hChart
  refine ⟨homologyMapIso eD _ ≪≫ E, fun t φ hφ ↦ ?_⟩
  rw [eq_of_heq (hw t)]
  exact schemeModuleReflectedInternalHomPostcompIso_topDual_precomp K eN _ E (v t) _
    (hE (v t) φ (hv t φ hφ))

end Resolution

namespace ProjectiveSpace

open Cohomology

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false
set_option maxHeartbeats 420000

set_option hygiene false
local notation "P" => projectiveSpace R (k + 1)
local notation "Wr" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R (k + 1)) (k + 1)
local notation "r" => ((k + 1 : ℕ) : ℤ)
local notation "O" => SheafOfModules.unit Y.ringCatSheaf
local notation "G" => (Scheme.Modules.pushforward q).obj (O)
local notation "Wa" => relativeExteriorCotangentSheaf κ f (k + 1 + s)
local notation "Q" => relativeExteriorCotangentSheaf κ (i ≫ f) s
local notation "J" => (Scheme.Modules.pushforward i).obj (schemeModuleInternalHom (G) (Q))
set_option hygiene true

variable (κ R : Type u) [CommRing κ] [CommRing R] [Nontrivial R] {k s : ℕ}

variable {X Y : Scheme.{u}} (i : X ⟶ projectiveSpace R (k + 1))
  [IsClosedImmersion i] (q : Y ⟶ X) [IsFinite q]
  (f : projectiveSpace R (k + 1) ⟶ Spec (CommRingCat.of κ)) [IsLocallyNoetherian X]

variable {lower len : ℕ} {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (k + 1 + 1))) lower}
  (C : FiniteGradedFreeResolution M len)
  (a : polynomialResolutionTwistComplex (m := k) C ⟶
    (ChainComplex.single₀ (projectiveSpace R (k + 1)).Modules).obj
      ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pushforward q).obj (SheafOfModules.unit Y.ringCatSheaf))))
  [QuasiIso a]

/-- Canonical adjunction for the finite structure direct image resolved by
negative projective twists, with its naturality in the resolution. -/
theorem exists_projectiveTwistTopDualIso (hLower : k + 2 ≤ lower) (eW : (Wr) ≅ (Wa))
    (hTarget : ∀ y : X, Function.Bijective (schemeModuleInternalHomStalkEval (G) (Q) y))
    (hCharts : ∀ y : X, ∃ (j : ULift.{u} (Fin (k + 1 + 1))) (U : (P).Opens), i y ∈ U ∧
      U ≤ twistingCover R (k + 1) j ∧ Nonempty (ClosedImmersionAffineTopDualData κ i f (G) U k s)) :
    ∃ e : (polynomialResolutionTwistDualComplex (R := R) (m := k) C).homology (r) ≅ (J),
      ∀ (u : polynomialResolutionTwistComplex (R := R) (m := k) C ⟶ polynomialResolutionTwistComplex (R := R) (m := k) C) (φ : (G) ⟶ (G)),
        u ≫ a = a ≫ (ChainComplex.single₀ (P).Modules).map ((Scheme.Modules.pushforward (i)).map φ) →
        homologyMap (polynomialResolutionTwistDualMap (R := R) (m := k) C u) (r) ≫ e.hom =
          e.hom ≫ (Scheme.Modules.pushforward (i)).map (schemeModuleInternalHomPrecomp (N := Q) φ) := by
  let : (O).IsQuasicoherent := structureUnit_isQuasicoherent Y
  let : (G).IsQuasicoherent := isQuasicoherent_affinePushforward q (O)
  let : (Q).IsQuasicoherent := relativeExteriorCotangent_isQuasicoherent (i ≫ f) s
  let : (schemeModuleInternalHom (G) (Q)).IsQuasicoherent :=
    finiteStructurePushforwardInternalHom_isQuasicoherent q (Q)
  let : (J).IsQuasicoherent := isQuasicoherent_affinePushforward i _
  exact exists_topDualIso_of_resolution κ i f (G) k s
    (polynomialResolutionTwistCochainComplex (R := R) (m := k) C)
    (extendNonpositiveCochainAugmentation a) (extendNonpositiveAugmentationHomologyZeroIso a) eW
    (polynomialResolutionTwistCochainTerm_isQuasicoherent (R := R) (m := k) C)
    (polynomialResolutionTwistCochainStalk_projective (R := R) (m := k) C)
    (polynomialResolutionTwistCochainStalkEval_bijective (R := R) (m := k) C)
    (fun x ↦ ⟨projectiveCanonicalLineStalkEquiv (R := R) (m := k) x⟩) hTarget
    (fun y ↦ by
      obtain ⟨j, U, hy, hU, hData⟩ := hCharts y
      let hP := polynomialResolutionTwistCochainSubopenSections_finiteProjective (R := R) (m := k) C j hU
      exact ⟨U, hy, hData, fun n ↦ (hP n).1, fun n ↦ (hP n).2⟩)
    (L := polynomialResolutionTwistDualComplex (R := R) (m := k) C) rfl
    (polynomialResolutionTwistDualTerm_isQuasicoherent (R := R) (m := k) C hLower)
    (polynomialResolutionTwistCochainMap (R := R) (m := k) C)
    (polynomialResolutionTwistDualMap (R := R) (m := k) C) _ (fun _ ↦ HEq.rfl)
    (fun u φ hu ↦ extendNonpositiveAugmentationHomologyZeroIso_naturality a a u
      ((Scheme.Modules.pushforward i).map φ) hu)

end ProjectiveSpace

end QtSelection.Geometry.Canonical
