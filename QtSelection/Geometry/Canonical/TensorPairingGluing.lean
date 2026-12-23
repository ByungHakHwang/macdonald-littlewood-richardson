import QtSelection.Geometry.Canonical.ModuleMorphismGluing
import QtSelection.Geometry.Canonical.TensorPairing

/-!
# Gluing evaluation pairings of line sheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u v

variable {X : Scheme.{u}} {M N : X.Modules}

local notation "𝒪" => SheafOfModules.unit
local notation "O" => (𝒪 X.ringCatSheaf : X.Modules)
local notation "TensorPresheaf" => schemeModuleTensorPresheaf M N

set_option backward.isDefEq.respectTransparency false in
/-- A trivialization on an open subscheme gives a linear identification with
the ambient structure sheaf on each of its subopens. -/
def moduleTrivializationOnOpen (U : X.Opens)
    (e : M.restrict U.ι ≅ 𝒪 U.toScheme.ringCatSheaf) {W : X.Opens} (h : W ≤ U) :
    Γ(M, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  let e' := e ≪≫ (Scheme.Modules.restrictUnitIso U.ι).symm
  LinearEquiv.ofBijective (moduleMorphismOnOpen U e'.hom h).hom
    (moduleMorphismOnOpen_bijective U e'.hom h)

set_option backward.isDefEq.respectTransparency false in
theorem moduleTrivializationOnOpen_naturality (U : X.Opens)
    (e : M.restrict U.ι ≅ 𝒪 U.toScheme.ringCatSheaf) {V W : X.Opens}
    (hVW : V ≤ W) (hW : W ≤ U) (z : Γ(M, W)) :
    moduleTrivializationOnOpen U e (hVW.trans hW) (M.val.map (homOfLE hVW).op z) =
      X.presheaf.map (homOfLE hVW).op (moduleTrivializationOnOpen U e hW z) := by
  let e' := e ≪≫ (Scheme.Modules.restrictUnitIso U.ι).symm
  let g : Over.mk (homOfLE (hVW.trans hW)) ⟶ Over.mk (homOfLE hW) := Over.homMk (homOfLE hVW)
  exact PresheafOfModules.naturality_apply (moduleMorphismOver U e'.hom).val g.op z

/-- The product of two local trivializations identifies their section tensor
product with the section ring. -/
def moduleTrivializationTensorEquiv (U : X.Opens)
    (e : M.restrict U.ι ≅ 𝒪 U.toScheme.ringCatSheaf)
    (f : N.restrict U.ι ≅ 𝒪 U.toScheme.ringCatSheaf)
    {W : X.Opens} (h : W ≤ U) :
    (Γ(M, W) ⊗[Γ(X, W)] Γ(N, W)) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  (TensorProduct.congr (moduleTrivializationOnOpen U e h)
    (moduleTrivializationOnOpen U f h)).trans (TensorProduct.lid _ _)

@[simp]
theorem moduleTrivializationTensorEquiv_tmul (U : X.Opens)
    (e : M.restrict U.ι ≅ 𝒪 U.toScheme.ringCatSheaf)
    (f : N.restrict U.ι ≅ 𝒪 U.toScheme.ringCatSheaf)
    {W : X.Opens} (h : W ≤ U) (m : Γ(M, W)) (n : Γ(N, W)) :
    moduleTrivializationTensorEquiv U e f h (m ⊗ₜ[Γ(X, W)] n) =
      moduleTrivializationOnOpen U e h m * moduleTrivializationOnOpen U f h n := by
  simp [moduleTrivializationTensorEquiv]

private def openImmersionRangeIso {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    Y ≅ j.opensRange.toScheme :=
  IsOpenImmersion.isoOfRangeEq j j.opensRange.ι (Scheme.Opens.range_ι j.opensRange).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport a trivialization from the domain of an open immersion to its
image as an open subscheme. -/
def moduleTrivializationOnRange {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (e : M.restrict j ≅ 𝒪 Y.ringCatSheaf) :
    M.restrict j.opensRange.ι ≅ 𝒪 j.opensRange.toScheme.ringCatSheaf := by
  let a := openImmersionRangeIso j
  have hfac : a.inv ≫ j = j.opensRange.ι := IsOpenImmersion.isoOfRangeEq_inv_fac j _ _
  exact (Scheme.Modules.restrictFunctorCongr hfac).symm.app M ≪≫
    (Scheme.Modules.restrictFunctorComp a.inv j).app M ≪≫
    (Scheme.Modules.restrictFunctor a.inv).mapIso e ≪≫ Scheme.Modules.restrictUnitIso a.inv

variable {ι : Type v} (U : ι → X.Opens) (hcover : (⨆ i, U i) = ⊤)
  (e : ∀ i, M.restrict (U i).ι ≅ 𝒪 (U i).toScheme.ringCatSheaf)
  (f : ∀ i, N.restrict (U i).ι ≅ 𝒪 (U i).toScheme.ringCatSheaf)
  (hcompat : ∀ i j {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (m : Γ(M, W)) (n : Γ(N, W)),
    moduleTrivializationOnOpen (U i) (e i) hi m * moduleTrivializationOnOpen (U i) (f i) hi n =
      moduleTrivializationOnOpen (U j) (e j) hj m * moduleTrivializationOnOpen (U j) (f j) hj n)

set_option backward.isDefEq.respectTransparency false in
/-- The overlap condition for the two products can be checked on affine opens. -/
theorem moduleTrivializationProducts_eq_of_affine
    (hAff : ∀ i j (W : X.Opens), IsAffineOpen W → ∀ (hi : W ≤ U i) (hj : W ≤ U j)
      (m : Γ(M, W)) (n : Γ(N, W)),
      moduleTrivializationOnOpen (U i) (e i) hi m * moduleTrivializationOnOpen (U i) (f i) hi n =
        moduleTrivializationOnOpen (U j) (e j) hj m * moduleTrivializationOnOpen (U j) (f j) hj n)
    (i j : ι) {W : X.Opens} (hi : W ≤ U i) (hj : W ≤ U j) (m : Γ(M, W)) (n : Γ(N, W)) :
    moduleTrivializationOnOpen (U i) (e i) hi m * moduleTrivializationOnOpen (U i) (f i) hi n =
      moduleTrivializationOnOpen (U j) (e j) hj m * moduleTrivializationOnOpen (U j) (f j) hj n := by
  apply TopCat.Presheaf.IsSheaf.section_ext (O).isSheaf
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  refine ⟨V, hVW, hxV, ?_⟩
  let g := (homOfLE hVW).op
  change X.presheaf.map g
      (moduleTrivializationOnOpen (U i) (e i) hi m * moduleTrivializationOnOpen (U i) (f i) hi n) =
    X.presheaf.map g
      (moduleTrivializationOnOpen (U j) (e j) hj m * moduleTrivializationOnOpen (U j) (f j) hj n)
  calc
    _ = moduleTrivializationOnOpen (U i) (e i) (hVW.trans hi) (M.val.map g m) *
        moduleTrivializationOnOpen (U i) (f i) (hVW.trans hi) (N.val.map g n) :=
      (map_mul (X.presheaf.map g).hom _ _).trans
        (congrArg₂ (· * ·) (moduleTrivializationOnOpen_naturality (U i) (e i) hVW hi m).symm
          (moduleTrivializationOnOpen_naturality (U i) (f i) hVW hi n).symm)
    _ = moduleTrivializationOnOpen (U j) (e j) (hVW.trans hj) (M.val.map g m) *
        moduleTrivializationOnOpen (U j) (f j) (hVW.trans hj) (N.val.map g n) :=
      hAff i j V hV (hVW.trans hi) (hVW.trans hj) _ _
    _ = _ := (congrArg₂ (· * ·) (moduleTrivializationOnOpen_naturality (U j) (e j) hVW hj m)
        (moduleTrivializationOnOpen_naturality (U j) (f j) hVW hj n)).trans
        (map_mul (X.presheaf.map g).hom _ _).symm

private def TensorCoverBasis : Type u := {W : X.Opens // ∃ i, W ≤ U i}

private def tensorCoverComponent (W : TensorCoverBasis U) :
    (Γ(M, W.val) ⊗[Γ(X, W.val)] Γ(N, W.val)) ≃ₗ[Γ(X, W.val)] Γ(X, W.val) :=
  moduleTrivializationTensorEquiv (U W.property.choose) (e W.property.choose)
    (f W.property.choose) W.property.choose_spec

include hcompat in
private theorem tensorCoverComponent_eq (W : TensorCoverBasis U) (i : ι) (hi : W.val ≤ U i)
    (z : (TensorPresheaf).obj (op W.val)) :
    tensorCoverComponent U e f W z = moduleTrivializationTensorEquiv (U i) (e i) (f i) hi z := by
  have H : (tensorCoverComponent U e f W).toLinearMap =
      (moduleTrivializationTensorEquiv (U i) (e i) (f i) hi).toLinearMap := by
    apply TensorProduct.ext'
    intro m n
    unfold tensorCoverComponent
    simpa only [LinearEquiv.coe_coe, moduleTrivializationTensorEquiv_tmul] using
      hcompat W.property.choose i W.property.choose_spec hi m n
  exact LinearMap.congr_fun H z

set_option backward.isDefEq.respectTransparency false in
include hcompat in
private def tensorCoverComparison :
    (inducedFunctor (Subtype.val : TensorCoverBasis U → X.Opens)).op ⋙ (TensorPresheaf).presheaf ⟶
      (inducedFunctor (Subtype.val : TensorCoverBasis U → X.Opens)).op ⋙ Scheme.Modules.presheaf (O) where
  app W := AddCommGrpCat.ofHom (tensorCoverComponent U e f W.unop).toAddMonoidHom
  naturality V W g := by
    let a := (inducedFunctor (Subtype.val : TensorCoverBasis U → X.Opens)).map g.unop
    let h := leOfHom a
    let i := V.unop.property.choose
    have hi : V.unop.val ≤ U i := V.unop.property.choose_spec
    ext z
    change Γ(M, V.unop.val) ⊗[Γ(X, V.unop.val)] Γ(N, V.unop.val) at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul m n =>
      change tensorCoverComponent U e f W.unop
          (M.val.map a.op m ⊗ₜ[Γ(X, W.unop.val)] N.val.map a.op n) =
        X.presheaf.map a.op (tensorCoverComponent U e f V.unop (m ⊗ₜ[Γ(X, V.unop.val)] n))
      rw [tensorCoverComponent_eq U e f hcompat W.unop i (h.trans hi),
        tensorCoverComponent_eq U e f hcompat V.unop i hi,
        moduleTrivializationTensorEquiv_tmul, moduleTrivializationTensorEquiv_tmul]
      have ha : a = homOfLE h := Subsingleton.elim _ _
      rw [ha]
      exact (congrArg₂ (· * ·) (moduleTrivializationOnOpen_naturality (U i) (e i) h hi m)
        (moduleTrivializationOnOpen_naturality (U i) (f i) h hi n)).trans
        (map_mul (X.presheaf.map (homOfLE h).op).hom _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation maps on a trivializing open cover give a map from the
sectionwise tensor presheaf when their products agree on overlaps. -/
def schemeModuleTensorTrivializationHom : (TensorPresheaf) ⟶ (𝒪 X.ringCatSheaf).val :=
  presheafModuleHomOfBasis (Subtype.val : TensorCoverBasis U → X.Opens)
    (coverBasis_isBasis U hcover) (TensorPresheaf) _ (tensorCoverComparison U e f hcompat)
    (fun W a z ↦ (tensorCoverComponent U e f W).map_smul a z)

include hcover hcompat in
theorem schemeModuleTensorTrivializationHom_apply (i : ι) {W : X.Opens} (hi : W ≤ U i)
    (z : (TensorPresheaf).obj (op W)) :
    (schemeModuleTensorTrivializationHom U hcover e f hcompat).app (op W) z =
      moduleTrivializationTensorEquiv (U i) (e i) (f i) hi z := by
  let W' : TensorCoverBasis U := ⟨W, i, hi⟩
  have h := presheafModuleHomOfBasis_app (Subtype.val : TensorCoverBasis U → X.Opens)
    (coverBasis_isBasis U hcover) (TensorPresheaf) _ (tensorCoverComparison U e f hcompat)
    (fun W a z ↦ (tensorCoverComponent U e f W).map_smul a z) W' z
  exact h.trans (tensorCoverComponent_eq U e f hcompat W' i hi z)

/-- Compatible evaluation pairings on a trivializing cover identify the
tensor product sheaf with the structure sheaf. -/
def schemeModuleTensorTrivializationIso : schemeModuleTensor M N ≅ 𝒪 X.ringCatSheaf := by
  refine sheafificationIsoOfBasis (Subtype.val : TensorCoverBasis U → X.Opens)
    (coverBasis_isBasis U hcover) (TensorPresheaf) _
    (schemeModuleTensorTrivializationHom U hcover e f hcompat) ?_
  intro W
  have H := funext (schemeModuleTensorTrivializationHom_apply U hcover e f hcompat
    W.property.choose W.property.choose_spec)
  rw [H]
  exact (tensorCoverComponent U e f W).bijective

end QtSelection.Geometry.Canonical
