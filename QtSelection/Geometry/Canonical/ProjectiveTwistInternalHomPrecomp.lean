import QtSelection.Geometry.Canonical.ProjectivePositiveMultiplication
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistInternalHom
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices

/-!
# Polynomial precomposition on projective internal Hom

Under the chart-frame comparison with positive twists, precomposing a map
into the canonical line acts by multiplication by the same polynomial.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace Opposite TopologicalSpace
open Scheme.Modules Scheme.Modules.GlueOfCocycle
open QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

universe u
variable (R : Type u) [CommRing R] (m : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "n" => (m + 1)
local notation "K" => (m + 1 + 1)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin K) R
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => twistingCover R n
local notation "C" => negativeTwistingCocycle R n
local notation "Neg" => negativeTwistingSheaf R n
local notation "Pos" => positiveTwistingSheaf R n
local notation "ω" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R n) n

private abbrev res {X : Scheme.{u}} {M : X.Modules} {T V : X.Opens}
    (h : V ≤ T) (x : Γ(M, T)) : Γ(M, V) := M.presheaf.map (homOfLE h).op x

private theorem app_res {X : Scheme.{u}} {M L : X.Modules} (φ : M ⟶ L)
    {T V : X.Opens} (h : V ≤ T) (x : Γ(M, T)) :
    φ.app V (res h x) = res h (φ.app T x) :=
  congrArg (fun f : Γ(M, T) ⟶ Γ(L, V) => f x) (φ.mapPresheaf.naturality (homOfLE h).op)

private theorem precomp_eval_smul {X : Scheme.{u}} {A B L : X.Modules} (ψ : A ⟶ B)
    (W : X.Opens) (φ : Γ(schemeModuleInternalHom B L, W)) (x : Γ(A, W))
    (y : Γ(B, W)) (r : Γ(X, W)) (h : ψ.app W x = r • y) :
    schemeModuleInternalHomSectionEval A L W ((schemeModuleInternalHomPrecomp ψ).app W φ) x =
      r • schemeModuleInternalHomSectionEval B L W φ y := by
  rw [schemeModuleInternalHomSectionEval_precomp, LinearMap.comp_apply]
  change schemeModuleInternalHomSectionEval B L W φ (ψ.app W x) = _
  rw [h, LinearMap.map_smul]

/-- Polynomial multiplication sends a restricted negative chart frame to the
corresponding frame multiplied by the restricted coordinate ratio. -/
theorem negativeTwistMultiplication_app_restrictedFrame (d e : ℕ) (p : 𝒜 e)
    (i : ULift.{u} (Fin K)) {W : (P).Opens} (h : W ≤ U i) :
    (negativeTwistMultiplication R n d e p).app W
        (res h (glueFrame ((C) (d + e)) i)) =
      rO h (homogeneousRatioSection R n e p i.down) • res h (glueFrame ((C) d) i) := by
  let φ := negativeTwistMultiplication R n d e p
  let t := glueFrame ((C) d) i
  let ratio := homogeneousRatioSection R n e p i.down
  let k : U i ⊓ U i ≤ U i := inf_le_right
  have hres : res (le_rfl : U i ≤ U i) t = t := by
    change (glueOfCocycle ((C) d)).presheaf.map (homOfLE (le_rfl : U i ≤ U i)).op t = t
    have hhom : homOfLE (le_rfl : U i ≤ U i) = 𝟙 (U i) := Subsingleton.elim _ _
    rw [hhom, op_id]
    exact congrArg (fun f : Γ(glueOfCocycle ((C) d), U i) ⟶ Γ(glueOfCocycle ((C) d), U i) => f t)
      ((glueOfCocycle ((C) d)).presheaf.map_id (op (U i)))
  obtain ⟨g, hg⟩ := ((isFrameOn_glueFrame ((C) d) i).bijective
    (le_rfl : U i ≤ U i) le_rfl).surjective (φ.app (U i) (glueFrame ((C) (d + e)) i))
  change g • res (le_rfl : U i ≤ U i) t = φ.app (U i) (glueFrame ((C) (d + e)) i) at hg
  rw [hres] at hg
  have hcoeff : rO k g = rO k ratio := by
    calc
      _ = glueComponent ((C) d) (U i) i (g • t) := by
        rw [glueComponent_smul, show glueComponent ((C) d) (U i) i t = 1 from
          glueComponent_glueFrame_self ((C) d) i, mul_one]
      _ = glueComponent ((C) d) (U i) i (φ.app (U i) (glueFrame ((C) (d + e)) i)) :=
        congrArg (glueComponent ((C) d) (U i) i) hg
      _ = rO k ratio * glueComponent ((C) (d + e)) (U i) i (glueFrame ((C) (d + e)) i) :=
        negativeTwistMultiplication_glueComponent R n d e p (U i) (glueFrame ((C) (d + e)) i) i
      _ = _ := by rw [glueComponent_glueFrame_self, mul_one]
  have hg' : g = ratio := (rO_bijective_of_le_le k (le_inf le_rfl le_rfl)).injective hcoeff
  have hframe : φ.app (U i) (glueFrame ((C) (d + e)) i) = ratio • t :=
    hg.symm.trans (congrArg (· • t) hg')
  calc
    _ = res h (φ.app (U i) (glueFrame ((C) (d + e)) i)) := app_res φ h _
    _ = res h (homogeneousRatioSection R n e p i.down • glueFrame ((C) d) i) :=
      congrArg (res h) hframe
    _ = _ := (glueOfCocycle ((C) d)).map_smul (homOfLE h) _ _

private theorem polynomialEntry_app_restrictedFrame {a b : ℕ} (e : ℕ) (hab : a = b + e) (p : 𝒜 e)
    (i : ULift.{u} (Fin K)) {W : (P).Opens} (h : W ≤ U i) :
    (projectiveTwistMatrixEntrySheaf R m (.polynomial e hab p)).app W
        (res h (glueFrame ((C) a) i)) =
      rO h (homogeneousRatioSection R n e p i.down) • res h (glueFrame ((C) b) i) := by
  subst hab
  exact negativeTwistMultiplication_app_restrictedFrame R m b e p i h

/-- The negative twist morphism in the degrees used for complementary duality. -/
def complementaryNegativeTwistMultiplication (d e : ℕ) (p : 𝒜 e) :
    Neg (K + (d + e)) ⟶ Neg (K + d) :=
  projectiveTwistMatrixEntrySheaf R m (.polynomial e (Nat.add_assoc K d e).symm p)

set_option maxHeartbeats 1400000 in
theorem complementaryNegativeTwistMultiplication_app_restrictedFrame (d e : ℕ)
    (p : 𝒜 e) (i : ULift.{u} (Fin K)) {W : (P).Opens} (h : W ≤ U i) :
    (complementaryNegativeTwistMultiplication R m d e p).app W
        (res h (glueFrame ((C) (K + (d + e))) i)) =
      rO h (homogeneousRatioSection R n e p i.down) • res h (glueFrame ((C) (K + d)) i) := by
  exact polynomialEntry_app_restrictedFrame R m e (Nat.add_assoc K d e).symm p i h

set_option maxHeartbeats 1000000 in
/-- Under the complementary twist isomorphisms, precomposition by the
actual polynomial morphism is multiplication by the same polynomial. -/
theorem projectiveTwistInternalHomIso_precomp_polynomial (d e : ℕ) (p : 𝒜 e) :
    (projectiveTwistInternalHomIso R m d).hom ≫
        schemeModuleInternalHomPrecomp (N := ω) (complementaryNegativeTwistMultiplication R m d e p) =
      positiveTwistMultiplication R n d e p ≫ (projectiveTwistInternalHomIso R m (d + e)).hom := by
  let A := Neg (K + (d + e))
  let B := Neg (K + d)
  let H := schemeModuleInternalHom A ω
  let ψ : A ⟶ B := complementaryNegativeTwistMultiplication R m d e p
  let μ : Pos d ⟶ Pos (d + e) := positiveTwistMultiplication R n d e p
  let I := projectiveTwistInternalHomIso R m d
  let J := projectiveTwistInternalHomIso R m (d + e)
  apply Scheme.Modules.hom_ext
  intro T
  ext s
  change (schemeModuleInternalHomPrecomp (N := ω) ψ).app T (I.hom.app T s) =
    J.hom.app T (μ.app T s)
  apply TopCat.Presheaf.IsSheaf.section_ext H.isSheaf
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_twistingCover R n).symm ▸ Opens.mem_top x)
  let W := T ⊓ U i
  let hT : W ≤ T := inf_le_left
  let hU : W ≤ U i := inf_le_right
  refine ⟨W, hT, ⟨hx, hi⟩, ?_⟩
  let frameA : Γ(A, W) := res hU (glueFrame ((C) (K + (d + e))) i)
  let frameB : Γ(B, W) := res hU (glueFrame ((C) (K + d)) i)
  let frameω : Γ(ω, W) := res hU (projectiveExteriorVolume R m i.down le_rfl)
  let r : Γ(P, W) := rO hU (homogeneousRatioSection R n e p i.down)
  let φ := res hT (I.hom.app T s)
  let η := res hT ((schemeModuleInternalHomPrecomp (N := ω) ψ).app T (I.hom.app T s))
  let τ := res hT (J.hom.app T (μ.app T s))
  apply schemeModuleInternalHom_evalFrame_injective (isFrameOn_glueFrame ((C) (K + (d + e))) i) hU
  change schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) η frameA =
    schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) τ frameA
  have heval (v : Γ(H, W)) : schemeModuleInternalHomSectionEval A ω W v frameA =
      schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) v frameA :=
    PresheafOfModules.InternalHom.congr_app v (Subsingleton.elim _ _) frameA
  refine (heval η).symm.trans (Eq.trans ?_ (heval τ))
  have hframe : ψ.app W frameA = r • frameB :=
    complementaryNegativeTwistMultiplication_app_restrictedFrame R m d e p i hU
  have hη : (schemeModuleInternalHomPrecomp (N := ω) ψ).app W φ = η :=
    app_res (schemeModuleInternalHomPrecomp (N := ω) ψ) hT (I.hom.app T s)
  calc
    _ = schemeModuleInternalHomSectionEval A ω W
          ((schemeModuleInternalHomPrecomp ψ).app W φ) frameA :=
      congrArg (fun v : Γ(H, W) => schemeModuleInternalHomSectionEval A ω W v frameA) hη.symm
    _ = r • schemeModuleInternalHomSectionEval B ω W φ frameB :=
      precomp_eval_smul ψ W φ frameA frameB r hframe
    _ = r • (glueComponent (positiveTwistingCocycle R n d) T i s • frameω) :=
      congrArg (r • ·) (projectiveTwistInternalHomIso_hom_app_eval R m d T s i)
    _ = (r * glueComponent (positiveTwistingCocycle R n d) T i s) • frameω :=
      (mul_smul _ _ _).symm
    _ = glueComponent (positiveTwistingCocycle R n (d + e)) T i (μ.app T s) • frameω :=
      congrArg (· • frameω) (positiveTwistMultiplication_glueComponent R n d e p T s i).symm
    _ = _ := (projectiveTwistInternalHomIso_hom_app_eval R m (d + e) T (μ.app T s) i).symm

end QtSelection.Geometry.Canonical.ProjectiveSpace
