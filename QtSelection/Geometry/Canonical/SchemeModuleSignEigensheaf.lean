import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenCohomology

/-!
# The native sign eigensheaf of a family of module sheaf endomorphisms
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {G : Type v} [Finite G]
variable {M N P : X.Modules}

/-- Simultaneous eigenvalue equations, assembled as one native sheaf map. -/
def schemeModuleSignRelation (ρ : G → End M) (χ : G → ℤ) : M ⟶ ∏ᶜ fun _ : G ↦ M :=
  Pi.lift (fun g ↦ (ρ g).asHom - χ g • 𝟙 M)

@[reassoc (attr := simp)]
theorem schemeModuleSignRelation_π (ρ : G → End M) (χ : G → ℤ) (g : G) :
    schemeModuleSignRelation ρ χ ≫ Pi.π (fun _ : G ↦ M) g = (ρ g).asHom - χ g • 𝟙 M :=
  Pi.lift_comp_π _ _

/-- The native subsheaf of simultaneous sign eigenvectors. -/
abbrev schemeModuleSignEigensheaf (ρ : G → End M) (χ : G → ℤ) : X.Modules :=
  kernel (schemeModuleSignRelation ρ χ)

/-- Inclusion of the sign eigensheaf into the original module sheaf. -/
abbrev schemeModuleSignEigensheafι (ρ : G → End M) (χ : G → ℤ) :
    schemeModuleSignEigensheaf ρ χ ⟶ M :=
  kernel.ι (schemeModuleSignRelation ρ χ)

@[reassoc]
theorem schemeModuleSignEigensheafι_eigen (ρ : G → End M) (χ : G → ℤ) (g : G) :
    schemeModuleSignEigensheafι ρ χ ≫ (ρ g).asHom = χ g • schemeModuleSignEigensheafι ρ χ := by
  have h := congrArg (fun f ↦ f ≫ Pi.π (fun _ : G ↦ M) g)
    (kernel.condition (schemeModuleSignRelation ρ χ))
  simpa only [Category.assoc, schemeModuleSignRelation_π, Preadditive.comp_sub,
    Preadditive.comp_zsmul, Category.comp_id, zero_comp, sub_eq_zero] using h

/-- A morphism whose image satisfies the sign equations factors through the sign eigensheaf. -/
def schemeModuleSignEigensheafLift (ρ : G → End M) (χ : G → ℤ) (f : P ⟶ M)
    (h : ∀ g, f ≫ (ρ g).asHom = χ g • f) : P ⟶ schemeModuleSignEigensheaf ρ χ :=
  kernel.lift (schemeModuleSignRelation ρ χ) f (by
    apply Pi.hom_ext
    intro g
    simp only [Category.assoc, schemeModuleSignRelation_π, Preadditive.comp_sub,
      Preadditive.comp_zsmul, Category.comp_id, zero_comp, h g, sub_self])

@[reassoc (attr := simp)]
theorem schemeModuleSignEigensheafLift_ι (ρ : G → End M) (χ : G → ℤ) (f : P ⟶ M)
    (h : ∀ g, f ≫ (ρ g).asHom = χ g • f) :
    schemeModuleSignEigensheafLift ρ χ f h ≫ schemeModuleSignEigensheafι ρ χ = f :=
  kernel.lift_ι _ _ _

/-- An intertwiner induces a map of native sign eigensheaves. -/
def schemeModuleSignEigensheafMap (ρ : G → End M) (σ : G → End N) (χ : G → ℤ)
    (f : M ⟶ N) (h : ∀ g, (ρ g).asHom ≫ f = f ≫ (σ g).asHom) :
    schemeModuleSignEigensheaf ρ χ ⟶ schemeModuleSignEigensheaf σ χ :=
  schemeModuleSignEigensheafLift σ χ (schemeModuleSignEigensheafι ρ χ ≫ f) (by
    intro g
    rw [Category.assoc, ← h g, ← Category.assoc, schemeModuleSignEigensheafι_eigen,
      Preadditive.zsmul_comp])

@[reassoc (attr := simp)]
theorem schemeModuleSignEigensheafMap_ι (ρ : G → End M) (σ : G → End N) (χ : G → ℤ)
    (f : M ⟶ N) (h : ∀ g, (ρ g).asHom ≫ f = f ≫ (σ g).asHom) :
    schemeModuleSignEigensheafMap ρ σ χ f h ≫ schemeModuleSignEigensheafι σ χ =
      schemeModuleSignEigensheafι ρ χ ≫ f :=
  schemeModuleSignEigensheafLift_ι _ _ _ _

@[simp]
theorem schemeModuleSignEigensheafMap_id (ρ : G → End M) (χ : G → ℤ) :
    schemeModuleSignEigensheafMap ρ ρ χ (𝟙 M) (by simp) = 𝟙 _ := by
  apply (cancel_mono (schemeModuleSignEigensheafι ρ χ)).mp
  simp

@[simp]
theorem schemeModuleSignEigensheafMap_comp (ρ : G → End M) (σ : G → End N)
    (τ : G → End P) (χ : G → ℤ) (f : M ⟶ N) (h : ∀ g, (ρ g).asHom ≫ f = f ≫ (σ g).asHom)
    (f' : N ⟶ P) (h' : ∀ g, (σ g).asHom ≫ f' = f' ≫ (τ g).asHom) :
    schemeModuleSignEigensheafMap ρ τ χ (f ≫ f')
        (by intro g; rw [← Category.assoc, h g, Category.assoc, h' g, Category.assoc]) =
      schemeModuleSignEigensheafMap ρ σ χ f h ≫ schemeModuleSignEigensheafMap σ τ χ f' h' := by
  apply (cancel_mono (schemeModuleSignEigensheafι τ χ)).mp
  simp [Category.assoc]

/-- Simultaneous eigenvectors in the actual section module of an open. -/
def schemeModuleSectionSignSpace (ρ : G → End M) (χ : G → ℤ) (U : X.Opens) :
    Submodule Γ(X, U) Γ(M, U) :=
  ⨅ g, LinearMap.ker (((schemeModuleSectionsOnOpen U).map (ρ g).asHom).hom - χ g • LinearMap.id)

omit [Finite G] in
@[simp]
theorem mem_schemeModuleSectionSignSpace (ρ : G → End M) (χ : G → ℤ) (U : X.Opens)
    (x : Γ(M, U)) :
    x ∈ schemeModuleSectionSignSpace ρ χ U ↔ ∀ g, (ρ g).asHom.app U x = χ g • x := by
  simp only [schemeModuleSectionSignSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
  rfl

omit [Finite G] in
private theorem moduleProduct_eq_zero_of_projections {R : Type u} [Ring R]
    (W : G → ModuleCat.{u} R) [HasProduct W] (z : ↑(∏ᶜ W))
    (h : ∀ g, Pi.π W g z = 0) : z = 0 := by
  let L : ModuleCat.of R R ⟶ ∏ᶜ W := ModuleCat.ofHom (LinearMap.toSpanSingleton R ↑(∏ᶜ W) z)
  have he : L = 0 := by
    apply Pi.hom_ext
    intro g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    rw [zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply]
    change (Pi.π W g).hom (r • z) = 0
    rw [map_smul, show (Pi.π W g).hom z = 0 from h g, smul_zero]
  have hz := congrArg (fun (f : ModuleCat.of R R ⟶ ∏ᶜ W) ↦ f (1 : R)) he
  change (1 : R) • z = 0 at hz
  simpa only [one_smul] using hz

private theorem ker_schemeModuleSectionSignRelation (ρ : G → End M) (χ : G → ℤ) (U : X.Opens) :
    ((schemeModuleSectionsOnOpen U).map (schemeModuleSignRelation ρ χ)).hom.ker =
      schemeModuleSectionSignSpace ρ χ U := by
  let F := schemeModuleSectionsOnOpen U
  let _ : PreservesFiniteLimits F := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
  let e := PreservesProduct.iso F (fun _ : G ↦ M)
  let f := F.map (schemeModuleSignRelation ρ χ)
  have he (g : G) : (f ≫ e.hom) ≫ Pi.π (fun _ : G ↦ F.obj M) g =
      F.map (ρ g).asHom - χ g • 𝟙 (F.obj M) := by
    rw [Category.assoc, show e.hom ≫ Pi.π (fun _ : G ↦ F.obj M) g =
      F.map (Pi.π (fun _ : G ↦ M) g) from piComparison_comp_π F _ g]
    rw [← F.map_comp, schemeModuleSignRelation_π, F.map_sub, F.map_zsmul, F.map_id]
  have hh (g : G) (x : Γ(M, U)) : Pi.π (fun _ : G ↦ F.obj M) g (e.hom (f x)) =
      (ρ g).asHom.app U x - χ g • x := by
    have h := congrArg (fun (f' : F.obj M ⟶ F.obj M) ↦ f' x) (he g)
    change Pi.π (fun _ : G ↦ F.obj M) g (e.hom (f x)) =
      ((F.map (ρ g).asHom - χ g • 𝟙 (F.obj M)).hom) x at h
    change Pi.π (fun _ : G ↦ F.obj M) g (e.hom (f x)) =
      (F.map (ρ g).asHom).hom x - χ g • (show ↑(F.obj M) from x)
    simpa only [ModuleCat.hom_sub, ModuleCat.hom_zsmul, ModuleCat.hom_id,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using h
  ext x
  rw [LinearMap.mem_ker, mem_schemeModuleSectionSignSpace]
  change f x = 0 ↔ _
  constructor
  · intro hx g
    apply sub_eq_zero.mp
    rw [← hh g, hx, map_zero, map_zero]
  · intro hx
    have hz := moduleProduct_eq_zero_of_projections (fun _ : G ↦ F.obj M) (e.hom (f x))
      (fun g ↦ (hh g x).trans (sub_eq_zero.mpr (hx g)))
    exact e.toLinearEquiv.injective (hz.trans (map_zero e.hom.hom).symm)

/-- Sections of the native sign eigensheaf are the actual simultaneous eigenvectors. -/
def schemeModuleSignEigensheafSectionsEquiv (ρ : G → End M) (χ : G → ℤ) (U : X.Opens) :
    Γ(schemeModuleSignEigensheaf ρ χ, U) ≃ₗ[Γ(X, U)] schemeModuleSectionSignSpace ρ χ U := by
  let F := schemeModuleSectionsOnOpen U
  let _ : PreservesFiniteLimits F := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
  let f := schemeModuleSignRelation ρ χ
  exact ((PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)).toLinearEquiv).trans
    (LinearEquiv.ofEq _ _ (ker_schemeModuleSectionSignRelation ρ χ U))

@[simp]
theorem schemeModuleSignEigensheafSectionsEquiv_apply_coe (ρ : G → End M) (χ : G → ℤ)
    (U : X.Opens) (x : Γ(schemeModuleSignEigensheaf ρ χ, U)) :
    (schemeModuleSignEigensheafSectionsEquiv ρ χ U x : Γ(M, U)) =
      (schemeModuleSignEigensheafι ρ χ).app U x := by
  let F := schemeModuleSectionsOnOpen U
  let _ : PreservesFiniteLimits F := SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
  let f := schemeModuleSignRelation ρ χ
  simp only [schemeModuleSignEigensheafSectionsEquiv, LinearEquiv.trans_apply]
  change ((PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)).hom.hom x).val =
      (F.map (kernel.ι f)).hom x
  have h : (PreservesKernel.iso F f ≪≫ ModuleCat.kernelIsoKer (F.map f)).hom ≫
      ModuleCat.ofHom (F.map f).hom.ker.subtype = F.map (kernel.ι f) := by
    simp [Category.assoc, kernelComparison_comp_ι]
  exact congrArg (fun (g : F.obj (kernel f) ⟶ F.obj M) ↦ g x) h

end QtSelection.Geometry.Canonical
