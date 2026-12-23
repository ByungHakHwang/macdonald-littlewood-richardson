import QtSelection.Geometry.Canonical.ModuleMorphismGluing
import QtSelection.Geometry.Canonical.ProjectiveNegativeQuasicoherence
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme
import QtSelection.Geometry.Canonical.ProjectiveTwistSheafMatrices

/-!
# Finite generators of projective sheaves from twist sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.ProjSpace Scheme.Modules Scheme.Modules.GlueOfCocycle

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

private theorem epi_of_surjective_appTop {A : CommRingCat.{u}}
    {M N : (Spec A).Modules} [N.IsQuasicoherent] (g : M ⟶ N)
    (hg : Function.Surjective (g.app ⊤)) : Epi g := by
  constructor
  intro L b c hbc
  let G := moduleSpecΓFunctor (R := A)
  let L₀ := tilde.functor A
  let t := (tilde.adjunction (R := A)).counit
  have hb : G.map b = G.map c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨y, hy⟩ := hg x
    have h := congrArg (fun f : M ⟶ L => f.app ⊤ y) hbc
    change b.app ⊤ x = c.app ⊤ x
    simpa only [Hom.comp_app, AddCommGrpCat.comp_apply, hy] using h
  let _ : IsIso (t.app N) := inferInstanceAs (IsIso N.fromTildeΓ)
  apply (cancel_epi (t.app N)).mp
  have h₁ : L₀.map (G.map b) ≫ t.app L = t.app N ≫ b := t.naturality b
  have h₂ : L₀.map (G.map c) ≫ t.app L = t.app N ≫ c := t.naturality c
  exact h₁.symm.trans (by rw [hb, h₂])

private theorem restrict_surjective_appTop {X : Scheme.{u}} {U : X.Opens}
    (haff : IsAffineOpen U) {M N : X.Modules} (g : M ⟶ N)
    (hg : Function.Surjective (g.app U)) :
    Function.Surjective (((restrictFunctor haff.fromSpec).map g).app ⊤) := by
  let j := haff.fromSpec
  have e : j ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U :=
    j.image_top_eq_opensRange.trans haff.opensRange_fromSpec
  have hh : Function.Surjective (g.app (j ''ᵁ ⊤)) := e.symm ▸ hg
  let eM := M.restrictAppIso j ⊤
  let eN := N.restrictAppIso j ⊤
  intro x
  obtain ⟨y, hy⟩ := hh (eN.hom x)
  refine ⟨eM.inv y, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso eN.hom).injective
  change g.app (j ''ᵁ ⊤) (eM.hom (eM.inv y)) = eN.hom x
  rw [Iso.inv_hom_id_apply, hy]

/-- Surjectivity on each affine chart of a cover implies epimorphy toward
a quasi-coherent module. -/
theorem schemeModule_epi_of_affineCover_surjective {X : Scheme.{u}} {ι : Type v}
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    {M N : X.Modules} [N.IsQuasicoherent] (g : M ⟶ N)
    (hg : ∀ i, Function.Surjective (g.app (U i))) : Epi g := by
  constructor
  intro L b c hbc
  apply moduleMorphism_ext_restrictCover U hU
  intro i
  let j := (haff i).fromSpec
  let G := restrictFunctor j
  let _ : Epi (G.map g) := epi_of_surjective_appTop _
    (restrict_surjective_appTop (haff i) g (hg i))
  have hh : G.map b = G.map c := (cancel_epi (G.map g)).mp (by
    rw [← G.map_comp, ← G.map_comp, hbc])
  let e := (haff i).isoSpec.inv
  let F := restrictFunctor (U i).ι
  let H := restrictFunctor e
  let t : G ≅ F ⋙ H := restrictFunctorComp e (U i).ι
  have hH : H.map (F.map b) = H.map (F.map c) := by
    apply (cancel_epi (t.hom.app N)).mp
    have h₁ : G.map b ≫ t.hom.app L = t.hom.app N ≫ H.map (F.map b) := t.hom.naturality b
    have h₂ : G.map c ≫ t.hom.app L = t.hom.app N ≫ H.map (F.map c) := t.hom.naturality c
    exact h₁.symm.trans (by rw [hh, h₂])
  let e' := (haff i).isoSpec.hom
  let H' := restrictFunctor e'
  let w : H ⋙ H' ≅ 𝟭 _ := (restrictFunctorComp e' e).symm ≪≫
    restrictFunctorCongr ((haff i).isoSpec.hom_inv_id) ≪≫ restrictFunctorId
  apply (cancel_epi (w.hom.app (F.obj N))).mp
  have w₁ : H'.map (H.map (F.map b)) ≫ w.hom.app (F.obj L) =
      w.hom.app (F.obj N) ≫ F.map b := w.hom.naturality (F.map b)
  have w₂ : H'.map (H.map (F.map c)) ≫ w.hom.app (F.obj L) =
      w.hom.app (F.obj N) ≫ F.map c := w.hom.naturality (F.map c)
  exact w₁.symm.trans (by rw [hH, w₂])

namespace ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (R : Type u) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "P" => projectiveSpace R n
local notation "U" => twistingCover R n
local notation "O₋" => negativeTwistingSheaf R n

/-- The chartwise finite type condition expressed in actual affine sections. -/
def HasFiniteChartSections (M : (P).Modules) : Prop :=
  ∀ i, Module.Finite Γ(P, U i) Γ(M, U i)

/-- A local coordinate section extends to a map from a sufficiently
negative line bundle, with its prescribed value on the local frame. -/
def HasTwistExtensions (M : (P).Modules) : Prop :=
  ∀ (i : ULift.{u} (Fin (n + 1))) (s : Γ(M, U i)) (D : ℕ),
    ∃ d : ℕ, D ≤ d ∧ ∃ φ : O₋ d ⟶ M,
      φ.app (U i) (glueFrame (negativeTwistingCocycle R n d) i) = s

/-- An extension of each affine generator gives an epimorphism from
a finite sum of twists, all with exponents above a uniform bound. -/
theorem exists_finiteTwist_epi_of_extensions
    {M : Scheme.Modules (projectiveSpace R n)}
    (hQC : SheafOfModules.IsQuasicoherent (R := (P).ringCatSheaf) M)
    (hM : HasFiniteChartSections R n M)
    (hExt : HasTwistExtensions R n M) (D : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → ℕ)
      (g : finiteSheafBiproduct (fun i => O₋ (d i)) ⟶ M),
        (∀ i, D ≤ d i) ∧ Epi g := by
  classical
  have hQ : SheafOfModules.IsQuasicoherent (R := (P).ringCatSheaf) M := hQC
  have hGen (i : ULift.{u} (Fin (n + 1))) :
      ∃ s : Finset Γ(M, U i), Submodule.span Γ(P, U i) (s : Set Γ(M, U i)) = ⊤ :=
    (hM i).fg_top
  choose s hs using hGen
  let ι := Σ i : ULift.{u} (Fin (n + 1)), ↥(s i)
  have hG (k : ι) : ∃ d : ℕ, D ≤ d ∧ ∃ φ : O₋ d ⟶ M,
      φ.app (U k.1) (glueFrame (negativeTwistingCocycle R n d) k.1) = k.2.val :=
    hExt k.1 k.2.val D
  choose d hd φ hφ using hG
  let B : ι → (P).Modules := fun k => O₋ (d k)
  let g : finiteSheafBiproduct B ⟶ M := biproduct.desc φ
  refine ⟨ι, inferInstance, d, g, hd, ?_⟩
  apply schemeModule_epi_of_affineCover_surjective U (iSup_twistingCover R n)
    (fun i => Proj.isAffineOpen_basicOpen 𝒜 _ (ProjSpace.X_mem_one R n i.down) (by decide)) g
  intro i
  let q := (g.val.app (op (U i))).hom
  change Function.Surjective q
  rw [← LinearMap.range_eq_top]
  rw [eq_top_iff, ← hs i, Submodule.span_le]
  intro z hz
  let k : ι := ⟨i, z, hz⟩
  let e := glueFrame (negativeTwistingCocycle R n (d k)) i
  refine ⟨(finiteSheafBiproductι B k).app (U i) e, ?_⟩
  change g.app (U i) ((finiteSheafBiproductι B k).app (U i) e) = z
  rw [← AddCommGrpCat.comp_apply, ← Hom.comp_app]
  change ((biproduct.ι B k) ≫ biproduct.desc φ).app (U i) e = z
  rw [biproduct.ι_desc]
  exact hφ k

end ProjectiveSpace

end QtSelection.Geometry.Canonical
