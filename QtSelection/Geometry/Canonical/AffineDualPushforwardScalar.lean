import QtSelection.Geometry.Canonical.TildeAffinePushforwardNaturality
import QtSelection.Geometry.Canonical.SchemeModuleTensorPullbackNaturality
import QtSelection.Geometry.Cohomology.SchemeStructureGlobalSections

/-!
# The ordered algebra action on the finite affine dual comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

open Cohomology

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem scalarComparison_comp {C : Type*} [Category C] {X Y Z : C}
    {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : a ≫ f = f ≫ b) (k : b ≫ g = g ≫ c) : a ≫ (f ≫ g) = (f ≫ g) ≫ c :=
  (CommSq.vert_comp ⟨h⟩ ⟨k⟩).w

/-- The case of an isomorphism `e` whose last factor is the image of `v` under a functor `Q`. The
hypotheses use `Q.map v.hom`, so the kernel does not compare it with `(Q.mapIso v).hom`. -/
theorem scalarComparison_comp_mapIso {C C' : Type*} [Category C] [Category C'] {Q : C' ⥤ C}
    {X : C} {Y Y' : C'} {e : X ≅ Q.obj Y'} {t : X ≅ Q.obj Y} {v : Y ≅ Y'}
    (he : e = t ≪≫ Q.mapIso v) {a : X ⟶ X} {b : Q.obj Y ⟶ Q.obj Y} {c : Q.obj Y' ⟶ Q.obj Y'}
    (h : a ≫ t.hom = t.hom ≫ b) (k : b ≫ Q.map v.hom = Q.map v.hom ≫ c) :
    a ≫ e.hom = e.hom ≫ c := by
  subst he
  exact scalarComparison_comp h k

private theorem scalarComparison_congr {C : Type*} [Category C] {X Y : C}
    {a a' : X ⟶ X} {b b' : Y ⟶ Y} {f f' : X ⟶ Y}
    (ha : a = a') (hf : f = f') (hb : b = b') (h : a ≫ f = f ≫ b) :
    a' ≫ f' = f' ≫ b' := ha ▸ hf ▸ hb ▸ h

private theorem contravariantCongr_intertwines {C D : Type*} [Category C] [Category D]
    (F : Cᵒᵖ ⥤ D) {X Y : C} (e : X ≅ Y) (a : X ⟶ X) (b : Y ⟶ Y)
    (h : b ≫ e.inv = e.inv ≫ a) :
    F.map a.op ≫ (F.mapIso e.symm.op).hom = (F.mapIso e.symm.op).hom ≫ F.map b.op := by
  change F.map a.op ≫ F.map e.inv.op = F.map e.inv.op ≫ F.map b.op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h]

private theorem tilde_map_lsmul {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (b : R) :
    (tilde.functor R).map (ModuleCat.ofHom (LinearMap.lsmul R M b)) =
      schemeModuleGlobalScalar (tilde M) ((Scheme.ΓSpecIso R).inv b) := by
  apply tildeHom_ext_of_top_generators
  intro m
  have h := tilde_map_app_toOpen (ModuleCat.ofHom (LinearMap.lsmul R M b)) ⊤ m
  exact h.trans (((tilde.toOpen M ⊤).hom.map_smul b m).trans
    (schemeModuleGlobalScalar_appTop (tilde M) ((Scheme.ΓSpecIso R).inv b)
      (tilde.toOpen M ⊤ m)).symm)

/-- Glue two commuting squares whose objects have two spellings, and state the
result with the objects and maps of the caller. The hypotheses compare objects and
single maps only, so the kernel never compares composites of two spellings. -/
private theorem scalarComparison_glue {C : Type*} [Category C]
    {X₁ Y₁ Y₂ Z X₀ Y₀ Z₀ : C}
    {a : X₁ ⟶ X₁} {d : X₁ ⟶ Y₁} {m : Y₁ ⟶ Y₁} {m' : Y₂ ⟶ Y₂} {l : Y₂ ⟶ Z} {c : Z ⟶ Z}
    {a₀ : X₀ ⟶ X₀} {d₀ : X₀ ⟶ Y₀} {l₀ : Y₀ ⟶ Z₀} {f₀ : X₀ ⟶ Z₀} {c₀ : Z₀ ⟶ Z₀}
    (h₁ : a ≫ d = d ≫ m) (h₃ : m' ≫ l = l ≫ c) (hf : f₀ = d₀ ≫ l₀)
    (hX : X₁ = X₀) (hY : Y₁ = Y₀) (hY' : Y₂ = Y₀) (hZ : Z = Z₀)
    (ha : HEq a a₀) (hd : HEq d d₀) (hm : HEq m m') (hl : HEq l l₀) (hc : HEq c c₀) :
    a₀ ≫ f₀ = f₀ ≫ c₀ := by
  subst hX hY hY' hZ hf
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hc
  exact scalarComparison_comp h₁ h₃

private theorem tildeInternalHomIso_inv_precomp {R : CommRingCat.{u}}
    (M N : ModuleCat.{u} R) [Module.FinitePresentation R M]
    (a : M ⟶ M) (p : ModuleCat.of R (M →ₗ[R] N) ⟶ ModuleCat.of R (M →ₗ[R] N))
    (hp : ∀ (f : M →ₗ[R] N) (x : M), (p f : M →ₗ[R] N) x = f (a x)) :
    (tilde.functor R).map p ≫ (tildeInternalHomIso M N).inv =
      (tildeInternalHomIso M N).inv ≫ schemeModuleInternalHomPrecomp ((tilde.functor R).map a) := by
  apply tildeHom_ext_of_top_generators
  intro f
  apply (specModuleInternalHomSectionEquiv (tilde M) (tilde N)).injective
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤)).2 x
  let W := ModuleCat.of R (M →ₗ[R] N)
  let e := tildeInternalHomIso M N
  let θ := schemeModuleInternalHomPrecomp (N := tilde N) (tilde.map a)
  let ev := schemeModuleInternalHomSectionEval (tilde M) (tilde N) ⊤
  have hp' := congrArg (fun k ↦ k f) (tilde.toOpen_map_app p ⊤)
  have ha := congrArg (fun k ↦ k x) (tilde.toOpen_map_app a ⊤)
  change (tilde.map p).app ⊤ (tilde.toOpen W ⊤ f) = tilde.toOpen W ⊤ (p f) at hp'
  change (tilde.map a).app ⊤ (tilde.toOpen M ⊤ x) = tilde.toOpen M ⊤ (a x) at ha
  change ev (e.inv.app ⊤ ((tilde.map p).app ⊤ (tilde.toOpen W ⊤ f))) (tilde.toOpen M ⊤ x) =
    ev (θ.app ⊤ (e.inv.app ⊤ (tilde.toOpen W ⊤ f))) (tilde.toOpen M ⊤ x)
  rw [hp']
  have hθ := schemeModuleInternalHomSectionEval_precomp (N := tilde N) (tilde.map a) ⊤
    (e.inv.app ⊤ (tilde.toOpen W ⊤ f))
  change ev (θ.app ⊤ (e.inv.app ⊤ (tilde.toOpen W ⊤ f))) =
    (ev (e.inv.app ⊤ (tilde.toOpen W ⊤ f))).comp ((tilde.map a).val.app (op ⊤)).hom at hθ
  rw [hθ]
  change ev (e.inv.app ⊤ (tilde.toOpen W ⊤ (p f))) (tilde.toOpen M ⊤ x) =
    ev (e.inv.app ⊤ (tilde.toOpen W ⊤ f)) ((tilde.map a).app ⊤ (tilde.toOpen M ⊤ x))
  rw [ha]
  exact (tildeInternalHomIso_inv_toOpen_eval M N ⊤ (p f) x).trans
    ((congrArg (fun v : N ↦ (tilde.toOpen N ⊤) v) (hp f x)).trans
      (tildeInternalHomIso_inv_toOpen_eval M N ⊤ f (a x)).symm)

section TensorNaturality

open scoped MonoidalCategory

theorem tensorCongr_left_natural {X : Scheme.{u}} {M N W : X.Modules}
    (e : M ≅ N) (a : M ⟶ M) (b : N ⟶ N) (h : a ≫ e.hom = e.hom ≫ b) :
    schemeModuleTensorMap a (𝟙 W) ≫ (schemeModuleTensorCongrIso e (Iso.refl W)).hom =
      (schemeModuleTensorCongrIso e (Iso.refl W)).hom ≫ schemeModuleTensorMap b (𝟙 W) := by
  simp only [schemeModuleTensorCongrIso_hom, Iso.refl_hom, ← schemeModuleTensorMap_comp,
    Category.id_comp, h]

private theorem tensorTilde_left_natural {R : CommRingCat.{u}} (M W : ModuleCat.{u} R)
    (a : M ⟶ M) :
    schemeModuleTensorMap (tilde.map a) (𝟙 (tilde W)) ≫ (schemeModuleTensorTildeIso M W).hom =
      (schemeModuleTensorTildeIso M W).hom ≫
        tilde.map (ModuleCat.ofHom (TensorProduct.map a.hom (LinearMap.id (R := R) (M := W)))) := by
  let e := schemeModuleTensorTildeIso M W
  let L := ModuleCat.of R (M ⊗[R] W)
  let t := schemeModuleTensorMap (tilde.map a) (𝟙 (tilde W))
  let b : L ⟶ L := ModuleCat.ofHom (TensorProduct.map a.hom (LinearMap.id (R := R) (M := W)))
  have h (m : M) (w : W) :
      e.hom.app ⊤ (schemeModuleTensorSection (tilde M) (tilde W) ⊤
        (tilde.toOpen M ⊤ m) (tilde.toOpen W ⊤ w)) = tilde.toOpen L ⊤ (m ⊗ₜ[R] w) :=
    schemeModuleTensorTildeIso_hom_toSheafify_tmul M W ⊤ m w
  have hinv (m : M) (w : W) :
      e.inv.app ⊤ (tilde.toOpen L ⊤ (m ⊗ₜ[R] w)) =
      schemeModuleTensorSection (tilde M) (tilde W) ⊤
        (tilde.toOpen M ⊤ m) (tilde.toOpen W ⊤ w) := by
    have he : (e.hom ≫ e.inv : schemeModuleTensor (tilde M) (tilde W) ⟶ _) = 𝟙 _ := e.hom_inv_id
    have hv := congrArg (fun k : schemeModuleTensor (tilde M) (tilde W) ⟶ _ ↦ k.app ⊤
      (schemeModuleTensorSection (tilde M) (tilde W) ⊤ (tilde.toOpen M ⊤ m) (tilde.toOpen W ⊤ w))) he
    exact (congrArg (fun x : Γ(tilde L, ⊤) ↦ e.inv.app ⊤ x) (h m w).symm).trans hv
  apply (cancel_epi e.inv).mp
  have hu : e.inv ≫ e.hom ≫ tilde.map b = tilde.map b := e.inv_hom_id_assoc _
  change e.inv ≫ t ≫ e.hom = e.inv ≫ e.hom ≫ tilde.map b
  rw [hu]
  apply tildeHom_ext_of_top_generators
  intro z
  change (e.inv ≫ t ≫ e.hom).app ⊤ (tilde.toOpen L ⊤ z) =
    (tilde.map b).app ⊤ (tilde.toOpen L ⊤ z)
  induction z using TensorProduct.inductionOn with
  | tmul m w =>
    have ht := schemeModuleTensorMap_app_tensorSection (tilde.map a) (𝟙 (tilde W)) ⊤
      (tilde.toOpen M ⊤ m) (tilde.toOpen W ⊤ w)
    change t.app ⊤ (schemeModuleTensorSection (tilde M) (tilde W) ⊤
      (tilde.toOpen M ⊤ m) (tilde.toOpen W ⊤ w)) = _ at ht
    have ha := tilde_map_app_toOpen a ⊤ m
    change (tilde.map a).app ⊤ (tilde.toOpen M ⊤ m) = tilde.toOpen M ⊤ (a m) at ha
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hinv, ht, ha,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, h, tilde_map_app_toOpen]
    have hb : b (m ⊗ₜ[R] w) = (a m) ⊗ₜ[R] w :=
      TensorProduct.map_tmul a.hom (LinearMap.id (R := R) (M := W)) m w
    exact congrArg (fun x : L ↦ (tilde.toOpen L ⊤) x) hb.symm
  | add z w hz hw =>
    simp only [map_add, hz, hw]

end TensorNaturality

section AffineAlgebra

set_option hygiene false
local notation "U" => Spec (CommRingCat.of R)
local notation "V" => Spec (CommRingCat.of A)
local notation "p" => Spec.algebraMap R A
local notation "f" => CommRingCat.ofHom (algebraMap R A)
local notation "Q" => Scheme.Modules.pushforward p
local notation "O[" X "]" => SheafOfModules.unit (X).ringCatSheaf
local notation "E" => (Q).obj (O[V])
local notation "Mᵣ" => ModuleCat.of R A
local notation "Mₐ" => ModuleCat.of A A
local notation "Rᵣ" => ModuleCat.of R R
local notation "B" => ModuleCat.of R (A →ₗ[R] R)
local notation "γ" => (Scheme.ΓSpecIso (CommRingCat.of A)).inv
local notation "D" => affineAlgebraDual R A
set_option hygiene true

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The structure pushforward comparison intertwines multiplication by an
ordered coefficient with ordinary multiplication on the coefficient module. -/
theorem affinePushforwardUnitIsoTilde_inv_scalar (b : A) :
    (tilde.functor (CommRingCat.of R)).map (ModuleCat.ofHom (LinearMap.mul R A b)) ≫
        (affinePushforwardUnitIsoTilde R A).inv =
      (affinePushforwardUnitIsoTilde R A).inv ≫
        (Q).map (schemeModuleGlobalScalar (O[V]) ((γ) b)) := by
  let S := tilde.functor (CommRingCat.of R)
  let T := tilde.functor (CommRingCat.of A)
  let P := ModuleCat.restrictScalars (algebraMap R A)
  let a : Mᵣ ⟶ Mᵣ := ModuleCat.ofHom (LinearMap.mul R A b)
  let c : Mₐ ⟶ Mₐ := ModuleCat.ofHom (LinearMap.lsmul A A b)
  let i := (affineRestrictedModuleIso R A A).inv
  let d := (tildePushforwardAffineIso (f) (Mₐ)).inv
  let e := (tildeSelf (R := CommRingCat.of A)).hom
  let μ := schemeModuleGlobalScalar (O[V]) ((γ) b)
  have ha : a ≫ i = i ≫ P.map c := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  have hi : S.map a ≫ S.map i = S.map i ≫ S.map (P.map c) :=
    ((S.map_comp a i).symm.trans (congrArg S.map ha)).trans (S.map_comp i (P.map c))
  have hd : S.map (P.map c) ≫ d = d ≫ (Q).map (T.map c) :=
    tildePushforwardAffineIso_inv_natural (f) c
  have he : T.map c ≫ e = e ≫ μ := by
    have h := tilde_map_lsmul (R := CommRingCat.of A) (Mₐ) b
    exact (congrArg (fun k => k ≫ e) h).trans
      (schemeModuleGlobalScalar_naturality e ((γ) b)).symm
  have hQ : (Q).map (T.map c) ≫ (Q).map e = (Q).map e ≫ (Q).map μ :=
    (((Q).map_comp _ _).symm.trans (congrArg (Q).map he)).trans ((Q).map_comp _ _)
  exact scalarComparison_comp (scalarComparison_comp hi hd) hQ

/-- Precomposition with multiplication by an affine algebra element on a
relative dual. -/
private def affineDualPrecompHom (b : A) : B ⟶ B := ModuleCat.ofHom (LinearMap.mul R A b).dualMap

private def affinePushforwardDualPrecomp (b : A) :
    schemeModuleInternalHom (E) (O[U]) ⟶ schemeModuleInternalHom (E) (O[U]) :=
  schemeModuleInternalHomPrecomp (N := O[U])
    ((Q).map (schemeModuleGlobalScalar (O[V]) ((γ) b)))

variable [Module.Finite R A] [Module.Projective R A]

set_option maxHeartbeats 1800000 in
/-- The finite affine internal dual sends scalar precomposition to
precomposition by the corresponding linear multiplication map. -/
theorem affinePushforwardUnitDualIsoTilde_scalar (b : A) :
    affinePushforwardDualPrecomp R A b ≫ (affinePushforwardUnitDualIsoTilde R A).hom =
      (affinePushforwardUnitDualIsoTilde R A).hom ≫
        (tilde.functor (CommRingCat.of R)).map (affineDualPrecompHom R A b) := by
  let _ : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
  have h₂ := tildeInternalHomIso_inv_precomp (R := CommRingCat.of R) (Mᵣ) (Rᵣ)
    (ModuleCat.ofHom (LinearMap.mul R A b)) (affineDualPrecompHom R A b) (fun _ _ ↦ rfl)
  -- Read the composite from `affinePushforwardUnitDualIsoTilde`; see `scalarComparison_glue`.
  have hf : (affinePushforwardUnitDualIsoTilde R A).hom = _ := Iso.trans_hom _ _
  exact scalarComparison_glue
    (contravariantCongr_intertwines (schemeModuleInternalHomFunctor (O[U]))
      (affinePushforwardUnitIsoTilde R A) _ _ (affinePushforwardUnitIsoTilde_inv_scalar R A b))
    (CommSq.vert_inv (g := (tildeInternalHomIso (R := CommRingCat.of R) (Mᵣ) (Rᵣ)).symm)
      (h := (tildeInternalHomIso (R := CommRingCat.of R) (Mᵣ) (Rᵣ)).symm) ⟨h₂⟩).w
    hf rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

/-- Multiplication by a coefficient of the affine source, acting on a
pushed-forward module. -/
def affinePushforwardScalar (F : (V).Modules) (b : A) : (Q).obj F ⟶ (Q).obj F :=
  (Q).map (schemeModuleGlobalScalar F ((γ) b))

omit [Module.Finite R A] [Module.Projective R A] in
/-- Multiplication by a coefficient of the affine source is natural in the module. -/
theorem affinePushforwardScalar_naturality {F₀ F₁ : (V).Modules} (g : F₀ ⟶ F₁) (b : A) :
    affinePushforwardScalar R A F₀ b ≫ (Q).map g = (Q).map g ≫ affinePushforwardScalar R A F₁ b :=
  (((Q).map_comp _ _).symm.trans (congrArg (Q).map
    (schemeModuleGlobalScalar_naturality g ((γ) b)).symm)).trans ((Q).map_comp _ _)

/-- A coefficient of the affine source acts on the finite twisted dual by
precomposing with multiplication on the finite structure pushforward. -/
def affinePushforwardTwistedDualScalar (W : (U).Modules) (b : A) :
    schemeModuleTensor (schemeModuleInternalHom (E) (O[U])) W ⟶
      schemeModuleTensor (schemeModuleInternalHom (E) (O[U])) W :=
  schemeModuleTensorMap (affinePushforwardDualPrecomp R A b) (𝟙 W)

/-- The affine twisted dual comparison intertwines scalar precomposition
with scalar multiplication on the relative dual over the affine source. -/
theorem affinePushforwardDualTensorIso_scalar (W : ModuleCat.{u} R) (b : A) :
    affinePushforwardTwistedDualScalar R A (tilde W) b ≫ (affinePushforwardDualTensorIso R A W).hom =
      (affinePushforwardDualTensorIso R A W).hom ≫
        affinePushforwardScalar R A (tilde (ModuleCat.of A ((A ⊗[R] W) ⊗[A] (D)))) b := by
  let L := (A ⊗[R] W) ⊗[A] (D)
  let T := ModuleCat.of A L
  let P := ModuleCat.restrictScalars (algebraMap R A)
  let S := tilde.functor (CommRingCat.of R)
  let B₀ : (U).Modules := schemeModuleInternalHom (E) (O[U])
  let B₁ : (U).Modules := tilde (R := CommRingCat.of R) (B)
  let w : (U).Modules := tilde (R := CommRingCat.of R) W
  let μ : B₀ ⟶ B₀ := affinePushforwardDualPrecomp R A b
  let τ := affineDualPrecompHom R A b
  let τ' : B₁ ⟶ B₁ := S.map τ
  let d : B₀ ≅ B₁ := affinePushforwardUnitDualIsoTilde R A
  let c := (schemeModuleTensorCongrIso d (Iso.refl w)).hom
  let l := (schemeModuleTensorTildeIso (R := CommRingCat.of R) (B) W).hom
  let M₀ := ModuleCat.of R ((A →ₗ[R] R) ⊗[R] W)
  let a : M₀ ⟶ M₀ := ModuleCat.ofHom (TensorProduct.map τ.hom (LinearMap.id (R := R) (M := W)))
  let i : M₀ ⟶ P.obj T := (affineDualTensorScalarIso R A W).hom
  let σ : T ⟶ T := ModuleCat.ofHom (LinearMap.lsmul A L b)
  let t := (tildePushforwardAffineIso (f) T).inv
  have hd : μ ≫ d.hom = d.hom ≫ τ' := affinePushforwardUnitDualIsoTilde_scalar R A b
  have hc := tensorCongr_left_natural (X := U) (W := w) d μ τ' hd
  have hl := tensorTilde_left_natural (R := CommRingCat.of R) (B) W τ
  have hi : a ≫ i = i ≫ P.map σ := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro φ w
    exact TensorProduct.tmul_smul b ((1 : A) ⊗ₜ[R] w)
      ((AffineCoinduced.linearEquiv R A R).symm φ)
  have hs : S.map a ≫ S.map i = S.map i ≫ S.map (P.map σ) :=
    ((S.map_comp a i).symm.trans (congrArg S.map hi)).trans (S.map_comp i (P.map σ))
  let tildeL : (V).Modules := tilde (R := CommRingCat.of A) T
  have hσ := tilde_map_lsmul (R := CommRingCat.of A) T b
  have hp := tildePushforwardAffineIso_inv_natural (f) σ
  have ht : S.map (P.map σ) ≫ t = t ≫ affinePushforwardScalar R A (tildeL) b :=
    hp.trans (congrArg (fun l : tildeL ⟶ tildeL ↦ t ≫ (Q).map l) hσ)
  -- Compare the isomorphisms first, so the kernel does not unfold the composite of maps.
  have hIso : affinePushforwardDualTensorIso R A W = schemeModuleTensorCongrIso d (Iso.refl w) ≪≫
      schemeModuleTensorTildeIso (R := CommRingCat.of R) (B) W ≪≫
      S.mapIso (affineDualTensorScalarIso R A W) ≪≫ (tildePushforwardAffineIso (f) T).symm := rfl
  have hMain : (affinePushforwardDualTensorIso R A W).hom = c ≫ l ≫ S.map i ≫ t :=
    congrArg Iso.hom hIso
  have hh := scalarComparison_comp hc (scalarComparison_comp hl (scalarComparison_comp hs ht))
  have hSource : schemeModuleTensorMap μ (𝟙 w) = affinePushforwardTwistedDualScalar R A (tilde W) b := rfl
  have hTarget : affinePushforwardScalar R A tildeL b =
      affinePushforwardScalar R A (tilde (R := CommRingCat.of A) T) b := rfl
  have hResult := scalarComparison_congr hSource hMain.symm hTarget hh
  exact hResult

/-- The finite affine determinant identification is equivariant for every
coefficient in the ordered algebra. -/
theorem affinePushforwardDualTensorIsoOfDeterminant_scalar (W H : ModuleCat.{u} R)
    (e : (A ⊗[R] H) ≃ₗ[A] (A ⊗[R] W) ⊗[A] (D)) (b : A) :
    affinePushforwardTwistedDualScalar R A (tilde W) b ≫
        (affinePushforwardDualTensorIsoOfDeterminant R A W H e).hom =
      (affinePushforwardDualTensorIsoOfDeterminant R A W H e).hom ≫
        affinePushforwardScalar R A ((Scheme.Modules.pullback (p)).obj (tilde H)) b :=
  scalarComparison_comp_mapIso rfl (affinePushforwardDualTensorIso_scalar R A W b)
    (affinePushforwardScalar_naturality R A _ b)

end AffineAlgebra

end QtSelection.Geometry.Canonical
