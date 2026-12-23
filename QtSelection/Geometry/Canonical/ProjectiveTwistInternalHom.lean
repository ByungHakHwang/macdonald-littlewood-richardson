import QtSelection.Geometry.Canonical.ModuleFrameMorphisms
import QtSelection.Geometry.Canonical.ProjectiveCanonicalLine
import QtSelection.Geometry.Canonical.ProjectivePositiveSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.SchemeModuleDualHom

/-!
# Internal Hom from a negative projective twist to the canonical line

Sending a source frame to a target frame gives the local frame of
internal Hom. For a sufficiently negative projective twist and the
canonical line, its transition cocycle is that of the complementary
positive twist.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory Opposite
open Scheme.Modules Scheme.Modules.GlueOfCocycle

universe u

namespace QtSelection.Geometry.Canonical


section Frames

variable {X : Scheme.{u}} {M N : X.Modules}

private abbrev res (E : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Γ(E, U)) : Γ(E, V) :=
  E.presheaf.map (homOfLE h).op s

private theorem res_comp' (E : X.Modules) {U V W : X.Opens}
    (h : V ≤ U) (k : W ≤ V) (s : Γ(E, U)) :
    res E k (res E h s) = res E (k.trans h) s := by
  change E.presheaf.map (homOfLE k).op (E.presheaf.map (homOfLE h).op s) =
    E.presheaf.map (homOfLE (k.trans h)).op s
  rw [← ConcreteCategory.comp_apply, ← E.presheaf.map_comp]
  rfl

/-- Evaluate an internal Hom section on a module section on a smaller open. -/
def schemeModuleInternalHomSectionAt {U V : X.Opens} (h : V ≤ U)
    (φ : Γ(schemeModuleInternalHom M N, U)) : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V) :=
  φ.1 (homOfLE h).op

theorem schemeModuleInternalHomSectionAt_res {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V)
    (φ : Γ(schemeModuleInternalHom M N, U)) (x : Γ(M, W)) :
    schemeModuleInternalHomSectionAt k (res (schemeModuleInternalHom M N) h φ) x =
      schemeModuleInternalHomSectionAt (k.trans h) φ x :=
  PresheafOfModules.InternalHom.congr_app φ (Subsingleton.elim _ _) x

theorem schemeModuleInternalHomSectionAt_naturality {U V W : X.Opens}
    (h : V ≤ U) (k : W ≤ V) (φ : Γ(schemeModuleInternalHom M N, U)) (x : Γ(M, V)) :
    res N k (schemeModuleInternalHomSectionAt h φ x) =
      schemeModuleInternalHomSectionAt (k.trans h) φ (res M k x) :=
  (φ.2 (homOfLE h).op (homOfLE k).op x).trans
    (PresheafOfModules.InternalHom.congr_app φ (Subsingleton.elim _ _) _)

theorem schemeModuleInternalHomSectionAt_smul {U V : X.Opens}
    (h : V ≤ U) (a : Γ(X, U)) (φ : Γ(schemeModuleInternalHom M N, U)) (x : Γ(M, V)) :
    schemeModuleInternalHomSectionAt h (a • φ) x =
      rO h a • schemeModuleInternalHomSectionAt h φ x := rfl

/-- The local internal Hom section sending a source frame to a chosen target section. -/
def schemeModuleInternalHomFrame {U : X.Opens} {s : Γ(M, U)} (hs : IsFrameOn s U) (t : Γ(N, U)) :
    Γ(schemeModuleInternalHom M N, U) :=
  (schemeModuleInternalHomSectionsOverEquiv M N U).symm (moduleMorphismOverOfFrame hs t)

theorem schemeModuleInternalHomFrame_at {U V : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) (t : Γ(N, U)) (h : V ≤ U) :
    schemeModuleInternalHomSectionAt h (schemeModuleInternalHomFrame hs t) (res M h s) =
      res N h t := by
  let equiv := schemeModuleInternalHomSectionsOverEquiv M N U
  let φ := moduleMorphismOverOfFrame hs t
  have he := schemeModuleInternalHomSectionsOverEquiv_apply U (equiv.symm φ) h (res M h s)
  change moduleMorphismOverOnOpen U (equiv (equiv.symm φ)) h (res M h s) =
    schemeModuleInternalHomSectionAt h (schemeModuleInternalHomFrame hs t) (res M h s) at he
  rw [Equiv.apply_symm_apply] at he
  refine he.symm.trans ?_
  simpa only [one_smul] using moduleMorphismOverOfFrame_apply hs t h (1 : Γ(X, V))

/-- Evaluating at a local frame detects equality of internal Hom sections. -/
theorem schemeModuleInternalHom_evalFrame_injective {U V : X.Opens} {s : Γ(M, U)}
    (hs : IsFrameOn s U) (h : V ≤ U) :
    Function.Injective (fun φ : Γ(schemeModuleInternalHom M N, V) =>
      schemeModuleInternalHomSectionAt le_rfl φ (res M h s)) := by
  intro φ ψ hφ
  apply PresheafOfModules.InternalHom.naturalFamilies_ext
  intro W f y
  let k : W.unop ≤ V := leOfHom f.unop
  obtain ⟨a, ha⟩ := (hs (k.trans h) (k.trans h)).surjective y
  have hres : res M k (res M h s) = res M (k.trans h) s := res_comp' M h k s
  have h₁ := schemeModuleInternalHomSectionAt_naturality (le_rfl : V ≤ V) k φ (res M h s)
  have h₂ := schemeModuleInternalHomSectionAt_naturality (le_rfl : V ≤ V) k ψ (res M h s)
  rw [hres] at h₁ h₂
  have hv : schemeModuleInternalHomSectionAt k φ (res M (k.trans h) s) =
      schemeModuleInternalHomSectionAt k ψ (res M (k.trans h) s) :=
    h₁.symm.trans ((congrArg (res N k) hφ).trans h₂)
  change schemeModuleInternalHomSectionAt k φ y = schemeModuleInternalHomSectionAt k ψ y
  rw [← ha, LinearMap.map_smul, LinearMap.map_smul, hv]

/-- A choice of both local frames gives a frame of internal Hom. -/
theorem schemeModuleInternalHomFrame_isFrame {U : X.Opens} {s : Γ(M, U)} {t : Γ(N, U)}
    (hs : IsFrameOn s U) (ht : IsFrameOn t U) :
    IsFrameOn (schemeModuleInternalHomFrame hs t) U := by
  intro V h _
  let E := schemeModuleInternalHom M N
  let w := res E h (schemeModuleInternalHomFrame hs t)
  let eval (φ : Γ(E, V)) := schemeModuleInternalHomSectionAt (le_rfl : V ≤ V) φ (res M h s)
  have he : eval w = res N h t :=
    (schemeModuleInternalHomSectionAt_res h le_rfl _ _).trans (schemeModuleInternalHomFrame_at hs t h)
  have hm (a : Γ(X, V)) : eval (a • w) = a • res N h t := by
    change schemeModuleInternalHomSectionAt (le_rfl : V ≤ V) (a • w) (res M h s) = _
    rw [schemeModuleInternalHomSectionAt_smul, rO_refl]
    exact congrArg (a • ·) he
  constructor
  · intro a b hab
    exact (ht h h).injective ((hm a).symm.trans ((congrArg eval hab).trans (hm b)))
  · intro φ
    obtain ⟨a, ha⟩ := (ht h h).surjective (eval φ)
    exact ⟨a, (schemeModuleInternalHom_evalFrame_injective hs h) ((hm a).trans ha)⟩

private theorem schemeModuleInternalHomFrame_transition {U V : X.Opens}
    {sU : Γ(M, U)} {sV : Γ(M, V)} {tU : Γ(N, U)} {tV : Γ(N, V)}
    (hsU : IsFrameOn sU U) (hsV : IsFrameOn sV V)
    (a b c : Γ(X, U ⊓ V))
    (hs : res M (inf_le_right : U ⊓ V ≤ V) sV = a • res M (inf_le_left : U ⊓ V ≤ U) sU)
    (ht : res N (inf_le_right : U ⊓ V ≤ V) tV = b • res N (inf_le_left : U ⊓ V ≤ U) tU)
    (h : c * a = b) :
    res (schemeModuleInternalHom M N) (inf_le_right : U ⊓ V ≤ V)
        (schemeModuleInternalHomFrame hsV tV) =
      c • res (schemeModuleInternalHom M N) (inf_le_left : U ⊓ V ≤ U)
        (schemeModuleInternalHomFrame hsU tU) := by
  let W := U ⊓ V
  let l : W ≤ U := inf_le_left
  let r : W ≤ V := inf_le_right
  let i := res (schemeModuleInternalHom M N) l (schemeModuleInternalHomFrame hsU tU)
  let j := res (schemeModuleInternalHom M N) r (schemeModuleInternalHomFrame hsV tV)
  apply schemeModuleInternalHom_evalFrame_injective hsV r
  change schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) j (res M r sV) =
    schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) (c • i) (res M r sV)
  rw [schemeModuleInternalHomSectionAt_smul, rO_refl]
  have hi : schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) i (res M l sU) = res N l tU :=
    (schemeModuleInternalHomSectionAt_res l le_rfl _ _).trans
      (schemeModuleInternalHomFrame_at hsU tU l)
  have hj : schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) j (res M r sV) = res N r tV :=
    (schemeModuleInternalHomSectionAt_res r le_rfl _ _).trans
      (schemeModuleInternalHomFrame_at hsV tV r)
  change res M r sV = a • res M l sU at hs
  change res N r tV = b • res N l tU at ht
  rw [hj, hs, LinearMap.map_smul, hi, ← mul_smul, h]
  exact ht

/-! The next statements use a variable scheme, so the kernel does not unfold projective space. -/

section Cocycles

variable {ι : Type u} {E F : X.Modules} {U : ι → X.Opens} (D : UnitCocycle U)
  (x : ∀ i, Γ(E, U i)) (hx : ∀ i, IsFrameOn (x i) (U i))
  (t : ∀ i, Γ(F, U i)) (ht : ∀ i, IsFrameOn (t i) (U i)) (a b : ∀ i j, Γ(X, U i ⊓ U j))
  (ha : ∀ i j, E.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (x j) =
    a i j • E.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (x i))
  (hb : ∀ i j, F.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (t j) =
    b i j • F.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (t i))
  (hc : ∀ i j, D.u i j * a i j = b i j) (hU : ⨆ i, U i = ⊤)

/-- The sheaf glued from `D` is the internal Hom between two framed sheaves, if the transition
function of the target is the product of `D` and the transition function of the source. -/
def framedInternalHomIso : glueOfCocycle D ≅ schemeModuleInternalHom E F :=
  frameCocycleGlueIso D (fun i ↦ schemeModuleInternalHomFrame (hx i) (t i))
    (fun i ↦ schemeModuleInternalHomFrame_isFrame (hx i) (ht i))
    (fun i j ↦ schemeModuleInternalHomFrame_transition (hx i) (hx j) _ _ _ (ha i j) (hb i j)
      (hc i j)) hU

/-- On a cover member, evaluation on the source frame is the coefficient times the target frame. -/
theorem framedInternalHomIso_hom_app_eval (T : X.Opens) (s : Γ(glueOfCocycle D, T)) (i : ι) :
    schemeModuleInternalHomSectionEval E F (T ⊓ U i)
        ((schemeModuleInternalHom E F).presheaf.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op
          ((framedInternalHomIso D x hx t ht a b ha hb hc hU).hom.app T s))
        (E.presheaf.map (homOfLE (inf_le_right : T ⊓ U i ≤ U i)).op (x i)) =
      glueComponent D T i s • F.presheaf.map (homOfLE (inf_le_right : T ⊓ U i ≤ U i)).op (t i) := by
  let W := T ⊓ U i
  let h : W ≤ U i := inf_le_right
  let y := E.presheaf.map (homOfLE h).op (x i)
  let z := schemeModuleInternalHomFrame (hx i) (t i)
  let c := glueComponent D T i s
  have h₀ : (schemeModuleInternalHom E F).presheaf.map (homOfLE (inf_le_left : W ≤ T)).op
      ((framedInternalHomIso D x hx t ht a b ha hb hc hU).hom.app T s) =
        c • res (schemeModuleInternalHom E F) h z :=
    frameCocycleGlueIso_hom_app_restrict D _ _ _ hU T s i
  refine (congrArg (fun η : Γ(schemeModuleInternalHom E F, W) =>
    schemeModuleInternalHomSectionEval E F W η y) h₀).trans ?_
  have hi (η : Γ(schemeModuleInternalHom E F, W)) :
      schemeModuleInternalHomSectionEval E F W η y =
        schemeModuleInternalHomSectionAt (le_rfl : W ≤ W) η y :=
    PresheafOfModules.InternalHom.congr_app η (Subsingleton.elim _ _) y
  rw [hi, schemeModuleInternalHomSectionAt_smul, rO_refl]
  exact congrArg (c • ·) ((schemeModuleInternalHomSectionAt_res h le_rfl z y).trans
    (schemeModuleInternalHomFrame_at (hx i) (t i) h))

end Cocycles

end Frames

end QtSelection.Geometry.Canonical

namespace QtSelection.Geometry.Canonical.ProjectiveSpace


variable (R : Type u) [CommRing R] (m e : ℕ)
attribute [local instance] MvPolynomial.gradedAlgebra

local notation "n" => (m + 1)
local notation "k" => (m + 2)
local notation "P" => projectiveSpace R (m + 1)
local notation "U" => twistingCover R n
local notation "M" => negativeTwistingSheaf R n (k + e)
local notation "L" => relativeExteriorCotangentSheaf R (projectiveSpaceToSpec R n) n
local notation "H" => schemeModuleInternalHom M L
local notation "D" => positiveTwistingCocycle R n e
local notation "C" => negativeTwistingCocycle R n (k + e)
local notation "K" => negativeTwistingCocycle R n k

theorem projectiveTwistInternalHom_cocycle (i j : ULift.{u} (Fin (m + 1 + 1))) :
    (D).u i j * (C).u i j = (K).u i j := by
  let a := (twistingCocycle R n).u i j
  let b := rO (le_of_eq (inf_comm (U i) (U j))) ((twistingCocycle R n).u j i)
  change a ^ e * b ^ (k + e) = b ^ k
  calc
    _ = (a * b) ^ e * b ^ k := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [(twistingCocycle R n).mul_symm i j, one_pow, one_mul]

/-- The internal Hom from the negative twist to the canonical line
is the complementary positive twist. -/
def projectiveTwistInternalHomIso : positiveTwistingSheaf R n e ≅ H :=
  framedInternalHomIso (E := M) (F := L) (D) (glueFrame (C)) (isFrameOn_glueFrame (C))
    (fun i ↦ projectiveExteriorVolume R m i.down le_rfl) (projectiveExteriorVolume_isFrame R m)
    (C).u (K).u (map_glueFrame_eq_smul (C)) (projectiveExteriorVolume_transition R m)
    (projectiveTwistInternalHom_cocycle R m e) (iSup_twistingCover R n)

/-- On a standard chart, evaluation on the source frame is the
corresponding positive-twist coefficient times the canonical frame. -/
theorem projectiveTwistInternalHomIso_hom_app_eval (T : (P).Opens)
    (s : Γ(positiveTwistingSheaf R n e, T)) (i : ULift.{u} (Fin (m + 1 + 1))) :
    schemeModuleInternalHomSectionEval M L (T ⊓ U i)
        ((H).presheaf.map (homOfLE (inf_le_left : T ⊓ U i ≤ T)).op
          ((projectiveTwistInternalHomIso R m e).hom.app T s))
        ((M).presheaf.map (homOfLE (inf_le_right : T ⊓ U i ≤ U i)).op (glueFrame (C) i)) =
      glueComponent (D) T i s •
        (L).presheaf.map (homOfLE (inf_le_right : T ⊓ U i ≤ U i)).op
          (projectiveExteriorVolume R m i.down le_rfl) := by
  unfold projectiveTwistInternalHomIso
  exact framedInternalHomIso_hom_app_eval _ _ _ _ _ _ _ _ _ _ _ T s i

end QtSelection.Geometry.Canonical.ProjectiveSpace
