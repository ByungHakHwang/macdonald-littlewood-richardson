import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Scalar extension of semilinear module maps
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Koszul

universe u

set_option backward.isDefEq.respectTransparency false

variable {R S : Type u} [CommRing R] [CommRing S]
variable (f : R →+* S) (α : R ≃+* R) (β : S ≃+* S)
variable (h : ∀ r, f (α r) = β (f r))

/-- Restriction along `α` followed by extension along `f` is left adjoint to
restriction along `f` followed by restriction along the inverse of `α`. -/
private def twistThenExtendAdj :
    ModuleCat.restrictScalars.{u} α.toRingHom ⋙ ModuleCat.extendScalars.{u, u, u} f ⊣
      ModuleCat.restrictScalars.{u} f ⋙ ModuleCat.restrictScalars.{u} α.symm.toRingHom :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv α).toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj f)

/-- Extension along `f` followed by restriction along `β` is left adjoint to
restriction along the inverse of `β` followed by restriction along `f`. -/
private def extendThenTwistAdj :
    ModuleCat.extendScalars.{u, u, u} f ⋙ ModuleCat.restrictScalars.{u} β.toRingHom ⊣
      ModuleCat.restrictScalars.{u} β.symm.toRingHom ⋙ ModuleCat.restrictScalars.{u} f :=
  (ModuleCat.extendRestrictScalarsAdj f).comp
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv β).toAdjunction

/-- For a commuting square, the two right adjoints are the same module with
the same scalar action. -/
private def restrictScalarsSquareIso :
    ModuleCat.restrictScalars.{u} β.symm.toRingHom ⋙ ModuleCat.restrictScalars.{u} f ≅
      ModuleCat.restrictScalars.{u} f ⋙ ModuleCat.restrictScalars.{u} α.symm.toRingHom :=
  NatIso.ofComponents fun N ↦
    let X := (ModuleCat.restrictScalars.{u} β.symm.toRingHom ⋙ ModuleCat.restrictScalars.{u} f).obj N
    let Y := (ModuleCat.restrictScalars.{u} f ⋙ ModuleCat.restrictScalars.{u} α.symm.toRingHom).obj N
    LinearEquiv.toModuleIso (X₁ := X) (X₂ := Y)
      { AddEquiv.refl N with
        map_smul' := fun r x ↦ congrArg (fun s : S ↦ s • (show N from x))
          (show β.symm (f r) = f (α.symm r) by
            rw [RingEquiv.symm_apply_eq, ← h, RingEquiv.apply_symm_apply]) }

/-- A commuting square of ring maps and automorphisms gives the comparison
between twisting a module before and after extension of scalars. Both sides
are left adjoint to the same restriction of scalars. -/
def extendScalarsTwistIso :
    ModuleCat.restrictScalars.{u} α.toRingHom ⋙ ModuleCat.extendScalars f ≅
      ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars β.toRingHom :=
  (conjugateIsoEquiv (extendThenTwistAdj f β) (twistThenExtendAdj f α)).symm
    (restrictScalarsSquareIso f α β h)

/-- The scalar twist comparison is the identity on the scalar extension
generators. -/
@[simp]
theorem extendScalarsTwistIso_hom_app_one_tmul (M : ModuleCat.{u} R)
    (m : (ModuleCat.restrictScalars α.toRingHom).obj M) :
    (extendScalarsTwistIso f α β h).hom.app M ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] (show M from m) :=
  (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (unit_conjugateEquiv_symm
    (extendThenTwistAdj f β) (twistThenExtendAdj f α) (restrictScalarsSquareIso f α β h).hom M))
    (show M from m)).symm

/-- Extend a semilinear map through the commuting square of scalar maps. -/
def extendScalarsSemilinear {M : ModuleCat.{u} R}
    (g : M ⟶ (ModuleCat.restrictScalars α.toRingHom).obj M) :
    (ModuleCat.extendScalars f).obj M ⟶
      (ModuleCat.restrictScalars β.toRingHom).obj ((ModuleCat.extendScalars f).obj M) :=
  (ModuleCat.extendScalars f).map g ≫ (extendScalarsTwistIso f α β h).hom.app M

@[simp]
theorem extendScalarsSemilinear_one_tmul {M : ModuleCat.{u} R}
    (g : M ⟶ (ModuleCat.restrictScalars α.toRingHom).obj M) (m : M) :
    extendScalarsSemilinear f α β h g ((1 : S) ⊗ₜ[R,f] m) =
      (1 : S) ⊗ₜ[R,f] (show M from g m) := by
  rw [extendScalarsSemilinear, ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
  exact extendScalarsTwistIso_hom_app_one_tmul f α β h M (g m)

section Point

variable {A : Type u} [CommRing A]

/-- A point fixed by a scalar automorphism removes that twist after tensoring
with the point coefficient ring. -/
def pointCoefficientTwistIso (k : R →+* A) (a : R ≃+* R) (hk : ∀ r, k (a r) = k r) :
    ModuleCat.restrictScalars.{u} a.toRingHom ⋙ ModuleCat.extendScalars k ≅ ModuleCat.extendScalars k :=
  extendScalarsTwistIso k a (RingEquiv.refl A) hk ≪≫
    Functor.isoWhiskerLeft _ (ModuleCat.restrictScalarsId A) ≪≫ Functor.rightUnitor _

@[simp]
theorem pointCoefficientTwistIso_hom_app_one_tmul (k : R →+* A) (a : R ≃+* R)
    (hk : ∀ r, k (a r) = k r) (M : ModuleCat.{u} R)
    (x : (ModuleCat.restrictScalars a.toRingHom).obj M) :
    (pointCoefficientTwistIso k a hk).hom.app M ((1 : A) ⊗ₜ[R,k] x) =
      (1 : A) ⊗ₜ[R,k] (show M from x) := by
  exact extendScalarsTwistIso_hom_app_one_tmul k a (RingEquiv.refl A) hk M x

/-- At the level of point tensors, the flat base change comparison intertwines
the actions of the original and extended semilinear maps. -/
theorem pointTensorBaseChange_semilinear (g : S →+* A) (hS : ∀ s, g (β s) = g s)
    (hR : ∀ r, (g.comp f) (α r) = (g.comp f) r)
    {M : ModuleCat.{u} R} (v : M ⟶ (ModuleCat.restrictScalars α.toRingHom).obj M) :
    (ModuleCat.extendScalars (g.comp f)).map v ≫ (pointCoefficientTwistIso (g.comp f) α hR).hom.app M ≫
      (ModuleCat.extendScalarsComp f g).hom.app M =
    (ModuleCat.extendScalarsComp f g).hom.app M ≫
      (ModuleCat.extendScalars g).map (extendScalarsSemilinear f α β h v) ≫
        (pointCoefficientTwistIso g β hS).hom.app ((ModuleCat.extendScalars f).obj M) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  let F := ModuleCat.extendScalars.{u, u, u} f
  let G := ModuleCat.extendScalars.{u, u, u} g
  let U := ModuleCat.extendScalars.{u, u, u} (g.comp f)
  let z : M := v m
  let m₁ : F.obj M := (1 : S) ⊗ₜ[R,f] m
  let z₁ : F.obj M := (1 : S) ⊗ₜ[R,f] z
  let σ := (pointCoefficientTwistIso (g.comp f) α hR).hom.app M
  let τ := (pointCoefficientTwistIso g β hS).hom.app (F.obj M)
  let e := (ModuleCat.extendScalarsComp f g).hom.app M
  let w := extendScalarsSemilinear f α β h v
  have h₁ : U.map v ((1 : A) ⊗ₜ[R,g.comp f] m) = (1 : A) ⊗ₜ[R,g.comp f] v m :=
    ModuleCat.ExtendScalars.map_tmul _ v 1 m
  have h₂ : σ ((1 : A) ⊗ₜ[R,g.comp f] v m) = (1 : A) ⊗ₜ[R,g.comp f] z :=
    pointCoefficientTwistIso_hom_app_one_tmul (g.comp f) α hR M (v m)
  have h₃ : e ((1 : A) ⊗ₜ[R,g.comp f] z) = (1 : A) ⊗ₜ[S,g] z₁ :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g M z
  have h₄ : e ((1 : A) ⊗ₜ[R,g.comp f] m) = (1 : A) ⊗ₜ[S,g] m₁ :=
    ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m
  have h₅ : G.map w ((1 : A) ⊗ₜ[S,g] m₁) = (1 : A) ⊗ₜ[S,g] w m₁ :=
    ModuleCat.ExtendScalars.map_tmul g w 1 m₁
  have h₆ : τ ((1 : A) ⊗ₜ[S,g] w m₁) = (1 : A) ⊗ₜ[S,g] (show F.obj M from w m₁) :=
    pointCoefficientTwistIso_hom_app_one_tmul g β hS (F.obj M) (w m₁)
  have h₇ : (show F.obj M from w m₁) = z₁ := extendScalarsSemilinear_one_tmul f α β h v m
  simp only [ModuleCat.comp_apply]
  change e (σ (U.map v ((1 : A) ⊗ₜ[R,g.comp f] m))) = τ (G.map w (e ((1 : A) ⊗ₜ[R,g.comp f] m)))
  exact ((congrArg (fun t ↦ e (σ t)) h₁).trans ((congrArg e h₂).trans h₃)).trans
    (((congrArg (fun t ↦ τ (G.map w t)) h₄).trans ((congrArg τ h₅).trans
      (h₆.trans (congrArg (fun t : F.obj M ↦ (1 : A) ⊗ₜ[S,g] t) h₇)))).symm)

end Point

end QtSelection.Geometry.Koszul
