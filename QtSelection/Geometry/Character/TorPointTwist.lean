import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Restriction of scalars at an invariant point

Restriction along a ring automorphism fixing the point does not change the
tensor with the point algebra. The chain-level comparison computes the
corresponding identification of the actual Tor objects.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
variable (σ : R ≃+* R) (h : ∀ r, algebraMap R A (σ r) = algebraMap R A r)

local notation "point" => ModuleCat.of R A
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "shape" => ComplexShape.down ℕ

private def pointTensorTwistHom (M : ModuleCat.{u} R) :
    A ⊗[R] ((twist).obj M) →ₗ[R] A ⊗[R] M :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun z ↦ x ⊗ₜ[R] (show M from z)
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun r z ↦ by
            change x ⊗ₜ[R] (σ r • (show M from z)) = r • (x ⊗ₜ[R] (show M from z))
            have hr : σ r • x = r • x := by simp [Algebra.smul_def, h]
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', hr, TensorProduct.smul_tmul'] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ TensorProduct.add_tmul x y (show M from z)
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦
        (TensorProduct.smul_tmul' r x (show M from z)).symm }

private def pointTensorTwistInv (M : ModuleCat.{u} R) :
    A ⊗[R] M →ₗ[R] A ⊗[R] ((twist).obj M) :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun z ↦ x ⊗ₜ[R] (show (twist).obj M from z)
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
          map_smul' := fun r z ↦ by
            change x ⊗ₜ[R] (show (twist).obj M from r • z) =
              r • (x ⊗ₜ[R] (show (twist).obj M from z))
            have hz : (show (twist).obj M from r • z) =
                σ.symm r • (show (twist).obj M from z) := by
              change r • z = (σ (σ.symm r)) • z
              rw [RingEquiv.apply_symm_apply]
            have hr : σ.symm r • x = r • x := by
              have hr := (h (σ.symm r)).symm
              rw [RingEquiv.apply_symm_apply] at hr
              simp [Algebra.smul_def, hr]
            rw [hz, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hr, TensorProduct.smul_tmul'] }
      map_add' := fun x y ↦ LinearMap.ext fun z ↦ TensorProduct.add_tmul x y (show (twist).obj M from z)
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦
        (TensorProduct.smul_tmul' r x (show (twist).obj M from z)).symm }

/-- Tensors with an invariant point remove the restriction of scalars by an
automorphism. The isomorphism is the identity on pure tensors. -/
def pointTensorTwistIso : twist ⋙ tensorLeft point ≅ tensorLeft point :=
  NatIso.ofComponents (fun M ↦
    (LinearEquiv.ofLinearMap (pointTensorTwistHom A σ h M) (pointTensorTwistInv A σ h M)
      (TensorProduct.ext' fun _ _ ↦ rfl) (TensorProduct.ext' fun _ _ ↦ rfl)).toModuleIso)
    (fun {_ _} _ ↦ ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl))

@[simp]
theorem pointTensorTwistIso_hom_app_tmul (M : ModuleCat.{u} R)
    (x : A) (z : (twist).obj M) :
    (pointTensorTwistIso A σ h).hom.app M (x ⊗ₜ[R] z) = x ⊗ₜ[R] (show M from z) := rfl

@[simp]
theorem pointTensorTwistIso_inv_app_tmul (M : ModuleCat.{u} R)
    (x : A) (z : M) :
    (pointTensorTwistIso A σ h).inv.app M (x ⊗ₜ[R] z) = x ⊗ₜ[R] (show (twist).obj M from z) := rfl

/-- The point-tensor isomorphism is termwise compatible with differentials. -/
def pointTensorComplexTwistIso (C : ChainComplex (ModuleCat.{u} R) ℕ) :
    ((tensorLeft point).mapHomologicalComplex shape).obj
        (((twist).mapHomologicalComplex shape).obj C) ≅
      ((tensorLeft point).mapHomologicalComplex shape).obj C :=
  (Functor.mapHomologicalComplexCompIso (pointTensorTwistIso A σ h) shape).app C

@[simp]
theorem pointTensorComplexTwistIso_hom_f (C : ChainComplex (ModuleCat.{u} R) ℕ) (p : ℕ) :
    (pointTensorComplexTwistIso A σ h C).hom.f p =
      (pointTensorTwistIso A σ h).hom.app (C.X p) := rfl

@[simp]
theorem pointTensorComplexTwistIso_inv_f (C : ChainComplex (ModuleCat.{u} R) ℕ) (p : ℕ) :
    (pointTensorComplexTwistIso A σ h C).inv.f p =
      (pointTensorTwistIso A σ h).inv.app (C.X p) := rfl

/-- The comparison with Tor uses the image of a resolution under the
scalar restriction equivalence. -/
def torPointTwistIso {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj point).obj ((twist).obj M) ≅
      ((Tor (ModuleCat.{u} R) p).obj point).obj M :=
  ((twist).mapProjectiveResolution P).isoLeftDerivedObj (tensorLeft point) p ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) shape p).mapIso
      (pointTensorComplexTwistIso A σ h P.complex) ≪≫
    (P.isoLeftDerivedObj (tensorLeft point) p).symm

@[reassoc]
theorem torPointTwistIso_hom_eq {M : ModuleCat.{u} R} (P : ProjectiveResolution M) (p : ℕ) :
    (torPointTwistIso A σ h P p).hom ≫ (P.isoLeftDerivedObj (tensorLeft point) p).hom =
      (((twist).mapProjectiveResolution P).isoLeftDerivedObj (tensorLeft point) p).hom ≫
        HomologicalComplex.homologyMap (pointTensorComplexTwistIso A σ h P.complex).hom p := by
  let P' := (twist).mapProjectiveResolution P
  let F := tensorLeft point
  let G := F.mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) shape p
  let α : H.obj (G.obj P'.complex) ⟶ H.obj (G.obj P.complex) :=
    H.map (pointTensorComplexTwistIso A σ h P.complex).hom
  let e := P.isoLeftDerivedObj F p
  change ((P'.isoLeftDerivedObj F p).hom ≫ (α ≫ e.inv)) ≫ e.hom =
    (P'.isoLeftDerivedObj F p).hom ≫ α
  rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- In degree zero the twisted augmentation is the restriction of the
original augmentation. -/
theorem pointTwistProjectiveResolution_π_f_zero {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) :
    ((twist).mapProjectiveResolution P).π.f 0 = (twist).map (P.π.f 0) := by
  simp only [Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Comparing twisted Tor through any compatible lifts gives the same
natural map. -/
@[reassoc]
theorem torPointTwistIso_hom_naturality {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (P : ProjectiveResolution M) (Q : ProjectiveResolution N) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj point).map ((twist).map f) ≫
        (torPointTwistIso A σ h Q p).hom =
      (torPointTwistIso A σ h P p).hom ≫ ((Tor (ModuleCat.{u} R) p).obj point).map f := by
  let F := tensorLeft point
  let G := F.mapHomologicalComplex shape
  let T := (twist).mapHomologicalComplex shape
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) shape p
  let φ := ProjectiveResolution.lift f P Q
  let α := Functor.mapHomologicalComplexCompIso (pointTensorTwistIso A σ h) shape
  let aP : P.complex.X 0 ⟶ M := P.π.f 0
  let aQ : Q.complex.X 0 ⟶ N := Q.π.f 0
  have hφ : φ.f 0 ≫ aQ = aP ≫ f := ProjectiveResolution.lift_commutes_zero f P Q
  have hT : (T.map φ).f 0 ≫ ((twist).mapProjectiveResolution Q).π.f 0 =
      ((twist).mapProjectiveResolution P).π.f 0 ≫ (twist).map f := by
    rw [pointTwistProjectiveResolution_π_f_zero, pointTwistProjectiveResolution_π_f_zero]
    change (twist).map (φ.f 0) ≫ (twist).map aQ = (twist).map aP ≫ (twist).map f
    exact (((twist).map_comp (φ.f 0) aQ).symm.trans
      (congrArg (fun g : P.complex.X 0 ⟶ N ↦ (twist).map g) hφ)).trans
        ((twist).map_comp aP f)
  let U := (Tor (ModuleCat.{u} R) p).obj point
  let kP : U.obj ((twist).obj M) ⟶ U.obj M := (torPointTwistIso A σ h P p).hom
  let kQ : U.obj ((twist).obj N) ⟶ U.obj N := (torPointTwistIso A σ h Q p).hom
  let eP : U.obj M ⟶ H.obj (G.obj P.complex) := (P.isoLeftDerivedObj F p).hom
  let eQ : U.obj N ⟶ H.obj (G.obj Q.complex) := (Q.isoLeftDerivedObj F p).hom
  let eP' : U.obj ((twist).obj M) ⟶ H.obj (G.obj (T.obj P.complex)) :=
    (((twist).mapProjectiveResolution P).isoLeftDerivedObj F p).hom
  let eQ' : U.obj ((twist).obj N) ⟶ H.obj (G.obj (T.obj Q.complex)) :=
    (((twist).mapProjectiveResolution Q).isoLeftDerivedObj F p).hom
  have : Mono eQ := inferInstanceAs (Mono (Q.isoLeftDerivedObj F p).hom)
  have hP : kP ≫ eP = eP' ≫ H.map (α.hom.app P.complex) := torPointTwistIso_hom_eq A σ h P p
  have hQ : kQ ≫ eQ = eQ' ≫ H.map (α.hom.app Q.complex) := torPointTwistIso_hom_eq A σ h Q p
  have h₂ : U.map f ≫ eQ = eP ≫ H.map (G.map φ) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ F p
  have h₂' : U.map ((twist).map f) ≫ eQ' = eP' ≫ H.map (G.map (T.map φ)) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality ((twist).map f)
      ((twist).mapProjectiveResolution P) ((twist).mapProjectiveResolution Q) (T.map φ) hT F p
  have hα : H.map (G.map (T.map φ)) ≫ H.map (α.hom.app Q.complex) =
      H.map (α.hom.app P.complex) ≫ H.map (G.map φ) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg (fun ψ ↦ H.map ψ) (α.hom.naturality φ)
  change U.map ((twist).map f) ≫ kQ = kP ≫ U.map f
  apply (cancel_mono eQ).1
  calc
    (U.map ((twist).map f) ≫ kQ) ≫ eQ =
        U.map ((twist).map f) ≫ (kQ ≫ eQ) := Category.assoc _ _ _
    _ = (U.map ((twist).map f) ≫ eQ') ≫ H.map (α.hom.app Q.complex) := by
      rw [hQ, Category.assoc]
    _ = eP' ≫ (H.map (G.map (T.map φ)) ≫ H.map (α.hom.app Q.complex)) := by
      rw [h₂', Category.assoc]
    _ = (kP ≫ eP) ≫ H.map (G.map φ) := by
      rw [hα, hP, Category.assoc]
    _ = (kP ≫ U.map f) ≫ eQ := by
      rw [Category.assoc, Category.assoc, h₂]

/-- The invariant-point identification is independent of the chosen
projective resolution. -/
theorem torPointTwistIso_eq {M : ModuleCat.{u} R} (P Q : ProjectiveResolution M) (p : ℕ) :
    torPointTwistIso A σ h P p = torPointTwistIso A σ h Q p := by
  apply Iso.ext
  let U := (Tor (ModuleCat.{u} R) p).obj point
  let kP : U.obj ((twist).obj M) ⟶ U.obj M := (torPointTwistIso A σ h P p).hom
  let kQ : U.obj ((twist).obj M) ⟶ U.obj M := (torPointTwistIso A σ h Q p).hom
  have idT : (twist).map (𝟙 M) = 𝟙 ((twist).obj M) := (twist).map_id M
  have hK : U.map ((twist).map (𝟙 M)) ≫ kQ = kP ≫ U.map (𝟙 M) :=
    torPointTwistIso_hom_naturality A σ h (𝟙 M) P Q p
  rw [idT, U.map_id, U.map_id, Category.id_comp, Category.comp_id] at hK
  exact hK.symm

/-- Invariant point tensors have the same Tor after restricting the second
argument along a point-preserving automorphism. -/
def torPointTwistNatIso (p : ℕ) :
    twist ⋙ (Tor (ModuleCat.{u} R) p).obj point ≅ (Tor (ModuleCat.{u} R) p).obj point :=
  NatIso.ofComponents (fun M ↦ torPointTwistIso A σ h (projectiveResolution M) p)
    (fun {_ _} f ↦ torPointTwistIso_hom_naturality A σ h f _ _ p)

@[reassoc]
theorem torPointTwistNatIso_hom_app_eq {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) (p : ℕ) :
    (torPointTwistNatIso A σ h p).hom.app M ≫ (P.isoLeftDerivedObj (tensorLeft point) p).hom =
      (((twist).mapProjectiveResolution P).isoLeftDerivedObj (tensorLeft point) p).hom ≫
        HomologicalComplex.homologyMap (pointTensorComplexTwistIso A σ h P.complex).hom p := by
  change (torPointTwistIso A σ h (projectiveResolution M) p).hom ≫ _ = _
  rw [torPointTwistIso_eq A σ h (projectiveResolution M) P, torPointTwistIso_hom_eq]

end QtSelection.Geometry.Koszul
