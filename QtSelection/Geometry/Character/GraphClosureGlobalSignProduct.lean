import QtSelection.Geometry.Canonical.StructurePushforwardMultiplication
import QtSelection.Geometry.Character.GraphClosureGlobalSignTensorIso
import QtSelection.Geometry.Character.GraphClosureGlobalSignProductSections
import QtSelection.Geometry.Character.GraphClosureGlobalSignProductFrame
import QtSelection.Geometry.Character.GraphClosureGlobalSignProductTargetFrame
import QtSelection.Geometry.Character.GraphClosureGlobalSignProductQuasicoherent
import QtSelection.Geometry.Character.HaimanTautologicalSignLine

/-!
# The external product of the two native determinant lines
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open QtSelection.Geometry.Canonical
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024
set_option maxRecDepth 3000

private abbrev structureDirectImage {X Y : Scheme.{u}} (p : Y ⟶ X) : X.Modules :=
  (Scheme.Modules.pushforward p).obj (SheafOfModules.unit Y.ringCatSheaf)

private theorem tensor_hom_ext_on_sections {X : Scheme.{u}} {M N H : X.Modules}
    (a b : schemeModuleTensor M N ⟶ H)
    (h : ∀ (U : X.Opens) x y, a.app U (schemeModuleTensorSection M N U x y) =
      b.app U (schemeModuleTensorSection M N U x y)) : a = b := by
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let T := schemeModuleTensorPresheaf M N
  apply (A.homEquiv T H).injective
  rw [A.homEquiv_unit, A.homEquiv_unit]
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U.unop x y

private theorem structurePushforwardBaseChange_intertwines {X Y X' Y' : Scheme.{u}}
    {p : Y ⟶ X} {j : X' ⟶ X} {q : Y' ⟶ X'} {g : Y' ⟶ Y}
    (comm : g ≫ p = q ≫ j) (a : Y ⟶ Y) (ha : a ≫ p = p)
    (b : Y' ⟶ Y') (hb : b ≫ q = q) (he : b ≫ g = g ≫ a) :
    (Scheme.Modules.pullback j).map (structurePushforwardMapOver a ha) ≫
        structurePushforwardBaseChangeMorphism comm =
      structurePushforwardBaseChangeMorphism comm ≫ structurePushforwardMapOver b hb := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction j
  apply (A.homEquiv (structureDirectImage p) (structureDirectImage q)).injective
  rw [A.homEquiv_naturality_left, A.homEquiv_naturality_right,
    structurePushforwardBaseChangeMorphism_adjoint]
  ext W : 1
  apply ConcreteCategory.hom_ext
  intro x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.pushforward_map_app, structurePushforwardBaseChangeAdjoint_app,
    structurePushforwardMapOver_app]
  let U := p ⁻¹ᵁ W
  let V := q ⁻¹ᵁ (j ⁻¹ᵁ W)
  have hU : U ≤ a ⁻¹ᵁ U := by
    change p ⁻¹ᵁ W ≤ (a ≫ p) ⁻¹ᵁ W
    rw [ha]
  have hV : V ≤ b ⁻¹ᵁ V := by
    change q ⁻¹ᵁ (j ⁻¹ᵁ W) ≤ (b ≫ q) ⁻¹ᵁ (j ⁻¹ᵁ W)
    rw [hb]
  have hG : V ≤ g ⁻¹ᵁ U := by
    change (q ≫ j) ⁻¹ᵁ W ≤ (g ≫ p) ⁻¹ᵁ W
    rw [comm]
  have hCompare : a.appLE U U hU ≫ g.appLE U V hG =
      g.appLE U V hG ≫ b.appLE V V hV := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_map he.symm U V _ _
  change g.appLE U V hG (a.appLE U U hU x) =
    (structurePushforwardMapOver b hb).app (j ⁻¹ᵁ W) (g.appLE U V hG x)
  exact (congrArg (fun k : Γ(Y, U) ⟶ Γ(Y', V) ↦ k x) hCompare).trans
    (structurePushforwardMapOver_app b hb (j ⁻¹ᵁ W) (g.appLE U V hG x)).symm

private theorem structurePushforwardMultiplication_mapOver {X Y : Scheme.{u}} {p : Y ⟶ X}
    (b : Y ⟶ Y) (hb : b ≫ p = p) :
    structurePushforwardMultiplication p ≫ structurePushforwardMapOver b hb =
      schemeModuleTensorMap (structurePushforwardMapOver b hb) (structurePushforwardMapOver b hb) ≫
        structurePushforwardMultiplication p := by
  apply tensor_hom_ext_on_sections
  intro U x y
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    schemeModuleTensorMap_app_tensorSection, structurePushforwardMultiplication_app]
  let V := p ⁻¹ᵁ U
  have hV : V ≤ b ⁻¹ᵁ V := by
    change p ⁻¹ᵁ U ≤ (b ≫ p) ⁻¹ᵁ U
    rw [hb]
  let x₀ : Γ(Y, V) := x
  let y₀ : Γ(Y, V) := y
  have he : ∀ z : Γ(structureDirectImage p, U),
      (show Γ(Y, V) from (structurePushforwardMapOver b hb).app U z) = b.appLE V V hV z :=
    fun z ↦ structurePushforwardMapOver_app b hb U z
  change (show Γ(Y, V) from (structurePushforwardMapOver b hb).app U
      (structurePushforwardSectionMultiplication p U x y)) =
    (show Γ(Y, V) from structurePushforwardSectionMultiplication p U
      ((structurePushforwardMapOver b hb).app U x) ((structurePushforwardMapOver b hb).app U y))
  calc
    _ = b.appLE V V hV (x₀ * y₀) :=
      (he _).trans (congrArg (fun z : Γ(Y, V) ↦ b.appLE V V hV z)
        (structurePushforwardSectionMultiplication_apply p U x y))
    _ = b.appLE V V hV x₀ * b.appLE V V hV y₀ := map_mul (b.appLE V V hV).hom x₀ y₀
    _ = _ := (congrArg₂ (fun s t : Γ(Y, V) ↦ s * t) (he x).symm (he y).symm).trans
      (structurePushforwardSectionMultiplication_apply p U _ _).symm

private theorem structurePushforwardBaseChange_of_signed_map {X Y X' Y' : Scheme.{u}}
    {p : Y ⟶ X} {j : X' ⟶ X} {q : Y' ⟶ X'} {g : Y' ⟶ Y} {S : X.Modules}
    (comm : g ≫ p = q ≫ j) (a : Y ⟶ Y) (ha : a ≫ p = p)
    (b : Y' ⟶ Y') (hb : b ≫ q = q) (he : b ≫ g = g ≫ a)
    (inc : S ⟶ structureDirectImage p) (z : ℤ)
    (hInc : inc ≫ structurePushforwardMapOver a ha = z • inc) :
    ((Scheme.Modules.pullback j).map inc ≫ structurePushforwardBaseChangeMorphism comm) ≫
      structurePushforwardMapOver b hb =
    z • ((Scheme.Modules.pullback j).map inc ≫ structurePushforwardBaseChangeMorphism comm) := by
  let F := Scheme.Modules.pullback j
  rw [Category.assoc, ← structurePushforwardBaseChange_intertwines comm a ha b hb he,
    ← Category.assoc, ← F.map_comp, hInc, F.map_zsmul, Preadditive.zsmul_comp]

private theorem schemeModuleHom_zsmul_apply {X : Scheme.{u}} {M N : X.Modules}
    (a : M ⟶ N) (z : ℤ) (U : X.Opens) (x : Γ(M, U)) :
    (z • a).app U x = z • a.app U x := by
  let F := schemeModuleSectionsOnOpen U
  change ((F.map (z • a)).hom) x = z • ((F.map a).hom) x
  rw [F.map_zsmul, ModuleCat.hom_zsmul, LinearMap.smul_apply]

private theorem structurePushforwardMultiplication_of_signed_maps {X Y : Scheme.{u}} {p : Y ⟶ X}
    {M N : X.Modules} (a : M ⟶ structureDirectImage p) (b : N ⟶ structureDirectImage p)
    (relabel : Y ⟶ Y) (hRelabel : relabel ≫ p = p) (z w : ℤ)
    (ha : a ≫ structurePushforwardMapOver relabel hRelabel = z • a)
    (hb : b ≫ structurePushforwardMapOver relabel hRelabel = w • b) :
    (schemeModuleTensorMap a b ≫ structurePushforwardMultiplication p) ≫
      structurePushforwardMapOver relabel hRelabel =
    (z * w) • (schemeModuleTensorMap a b ≫ structurePushforwardMultiplication p) := by
  rw [Category.assoc, structurePushforwardMultiplication_mapOver, ← Category.assoc,
    ← schemeModuleTensorMap_comp, ha, hb]
  apply tensor_hom_ext_on_sections
  intro U x y
  simp only [schemeModuleHom_zsmul_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    schemeModuleTensorMap_app_tensorSection, structurePushforwardMultiplication_app]
  let V := p ⁻¹ᵁ U
  let a₀ : Γ(Y, V) := a.app U x
  let b₀ : Γ(Y, V) := b.app U y
  change (show Γ(Y, V) from structurePushforwardSectionMultiplication p U (z • a.app U x) (w • b.app U y)) =
    (z * w) • (show Γ(Y, V) from structurePushforwardSectionMultiplication p U (a.app U x) (b.app U y))
  calc
    _ = (z • a₀) * (w • b₀) := structurePushforwardSectionMultiplication_apply p U _ _
    _ = (z * w) • (a₀ * b₀) := by
      rw [← Int.cast_smul_eq_zsmul Γ(Y, V) z a₀,
        ← Int.cast_smul_eq_zsmul Γ(Y, V) w b₀,
        ← Int.cast_smul_eq_zsmul Γ(Y, V) (z * w) (a₀ * b₀), Int.cast_mul]
      simp only [smul_eq_mul]
      ac_rfl
    _ = _ := congrArg ((z * w) • ·) (structurePushforwardSectionMultiplication_apply p U _ _).symm

section SectionCoordinates

private theorem structurePushforwardBaseChange_map_pullbackSectionOnLE
    {X Y X' Y' : Scheme.{u}} {p : Y ⟶ X} {j : X' ⟶ X} {q : Y' ⟶ X'} {g : Y' ⟶ Y}
    (comm : g ≫ p = q ≫ j) {M : X.Modules} (inc : M ⟶ structureDirectImage p)
    {U : X.Opens} {W : X'.Opens} (hW : W ≤ j ⁻¹ᵁ U) (x : Γ(M, U)) :
    (((Scheme.Modules.pullback j).map inc) ≫ structurePushforwardBaseChangeMorphism comm).app W
      (schemeModulePullbackSectionOnLE j M hW x) =
    g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ W) (by
      change q ⁻¹ᵁ W ≤ (g ≫ p) ⁻¹ᵁ U
      rw [comm]
      exact q.preimage_mono hW) (inc.app U x) := by
  let P := structureDirectImage p
  let Q := structureDirectImage q
  let L := Scheme.Modules.pullback j
  let a := L.map inc
  let b := structurePushforwardBaseChangeMorphism comm
  let V := j ⁻¹ᵁ U
  let i : op V ⟶ op W := (homOfLE hW).op
  let y : Γ(P, U) := inc.app U x
  let z := schemeModulePullbackSectionHom j P U y
  have ha : a.app W (schemeModulePullbackSectionOnLE j M hW x) = (L.obj P).val.map i z := by
    have he := PresheafOfModules.naturality_apply a.val i (schemeModulePullbackSectionHom j M U x)
    change a.app W (schemeModulePullbackSectionOnLE j M hW x) =
      (L.obj P).val.map i (a.app V (schemeModulePullbackSectionHom j M U x)) at he
    exact he.trans (congrArg ((L.obj P).val.map i)
      (schemeModulePullbackSectionHom_naturality j inc U x))
  have hb := PresheafOfModules.naturality_apply b.val i z
  change b.app W ((L.obj P).val.map i z) = Q.val.map i (b.app V z) at hb
  let i' : op (q ⁻¹ᵁ V) ⟶ op (q ⁻¹ᵁ W) := (homOfLE (q.preimage_mono hW)).op
  have hg : q ⁻¹ᵁ V ≤ g ⁻¹ᵁ (p ⁻¹ᵁ U) := by
    change (q ≫ j) ⁻¹ᵁ U ≤ (g ≫ p) ⁻¹ᵁ U
    rw [comm]
  have hUnit : b.app V z = g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ V) hg y :=
    structurePushforwardBaseChangeMorphism_app_unit comm U y
  change b.app W (a.app W (schemeModulePullbackSectionOnLE j M hW x)) = _
  calc
    _ = b.app W ((L.obj P).val.map i z) := congrArg (b.app W) ha
    _ = Q.val.map i (b.app V z) := hb
    _ = Y'.presheaf.map i' (g.appLE (p ⁻¹ᵁ U) (q ⁻¹ᵁ V) hg y) :=
      congrArg (Y'.presheaf.map i') hUnit
    _ = _ := congrArg (fun f : Γ(Y, p ⁻¹ᵁ U) ⟶ Γ(Y', q ⁻¹ᵁ W) ↦ f y)
      (g.appLE_map hg i')

private theorem graphChartSectionIso_eval_polynomial
    {X S Y : Scheme.{u}} {c : S ⟶ X} [IsOpenImmersion c] {p : Y ⟶ X}
    {T P : Type u} [CommRing T] [CommRing P]
    {g : Spec (CommRingCat.of T) ⟶ Y} {q : Spec (CommRingCat.of T) ⟶ S}
    (H : IsPullback q g c p) (f : Y ⟶ Spec (CommRingCat.of P))
    (k : P →+* T) (hk : g ≫ f = Spec.map (CommRingCat.ofHom k)) (x : P) :
    (graphChartSectionIso H).hom
      (f.appLE ⊤ (p ⁻¹ᵁ c.opensRange) (by rw [Scheme.Hom.preimage_top]; exact le_top)
        ((Scheme.ΓSpecIso (CommRingCat.of P)).inv x)) = k x := by
  let V := p ⁻¹ᵁ c.opensRange
  let z := (Scheme.ΓSpecIso (CommRingCat.of P)).inv x
  let W : (Spec (CommRingCat.of T)).Opens := ⊤
  have hV : W ≤ g ⁻¹ᵁ V := by
    change W ≤ (g ≫ p) ⁻¹ᵁ c.opensRange
    rw [← H.w, Scheme.Hom.comp_preimage, c.preimage_opensRange, q.preimage_top]
  have hf : V ≤ f ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]; exact le_top
  have hcomp : g.appLE V W hV (f.appLE ⊤ V hf z) = (g ≫ f).appTop z := by
    have hLE : (g ≫ f).appLE ⊤ W (by rw [Scheme.Hom.preimage_top]) = (g ≫ f).appTop := by
      simp [W, Scheme.Hom.appLE]
    rw [← hLE, ← Scheme.Hom.appLE_comp_appLE g f _ _ _ hf hV]
    rfl
  change (Scheme.ΓSpecIso (CommRingCat.of T)).hom
    (g.appLE V W hV (f.appLE ⊤ V hf z)) = k x
  rw [hcomp, hk]
  have he := congrArg (fun a : Γ(Spec (CommRingCat.of P), ⊤) ⟶ CommRingCat.of T ↦ a z)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom k))
  change (Scheme.ΓSpecIso (CommRingCat.of T)).hom ((Spec.map (CommRingCat.ofHom k)).appTop z) =
    k ((Scheme.ΓSpecIso (CommRingCat.of P)).hom z) at he
  exact he.trans (congrArg k (RingEquiv.apply_symm_apply
    (Scheme.ΓSpecIso (CommRingCat.of P)).commRingCatIsoToRingEquiv x))

end SectionCoordinates

section Geometry

set_option hygiene false
local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "OrderedInputs" => orderedGraphInputsOverAmbient K hn hm h
local notation "forgetInputs" => orderedGraphInputsToAmbient K hn hm h
local notation "inputPairProjection" =>
  pullback.fst (inputPairToBase K hn hm) (ferrersToBase K h)
local notation "rawInputProjection" =>
  pullback.fst (isospectralPairToHilbert K hn hm) (inputPairProjection)
local notation "relabelInput" => orderedGraphInputsBlockRelabel σ τ K hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The first Hilbert input of the full graph ambient. -/
abbrev unionGraphFirstInput : (Ambient) ⟶ ferrersScheme K hn :=
  (inputPairProjection) ≫ pullback.fst (ferrersToBase K hn) (ferrersToBase K hm)

/-- The second Hilbert input of the full graph ambient. -/
abbrev unionGraphSecondInput : (Ambient) ⟶ ferrersScheme K hm :=
  (inputPairProjection) ≫ pullback.snd (ferrersToBase K hn) (ferrersToBase K hm)

/-- The first ordered scheme in the ambient input algebra. -/
abbrev graphOrderedInputFirst : (OrderedInputs) ⟶ isospectralHilbertScheme K hn :=
  (rawInputProjection) ≫ pullback.fst (isospectralToBase K hn) (isospectralToBase K hm)

/-- The second ordered scheme in the ambient input algebra. -/
abbrev graphOrderedInputSecond : (OrderedInputs) ⟶ isospectralHilbertScheme K hm :=
  (rawInputProjection) ≫ pullback.snd (isospectralToBase K hn) (isospectralToBase K hm)

private theorem graphOrderedInputFirst_over :
    graphOrderedInputFirst K hn hm h ≫ isospectralToHilbert K hn =
      (forgetInputs) ≫ unionGraphFirstInput K hn hm h := by
  have hbase := pullback.condition (f := isospectralPairToHilbert K hn hm) (g := inputPairProjection)
  simpa only [graphOrderedInputFirst, unionGraphFirstInput, Category.assoc,
    isospectralPairToHilbert_fst] using
    congrArg (fun q ↦ q ≫ pullback.fst (ferrersToBase K hn) (ferrersToBase K hm)) hbase

private theorem graphOrderedInputSecond_over :
    graphOrderedInputSecond K hn hm h ≫ isospectralToHilbert K hm =
      (forgetInputs) ≫ unionGraphSecondInput K hn hm h := by
  have hbase := pullback.condition (f := isospectralPairToHilbert K hn hm) (g := inputPairProjection)
  simpa only [graphOrderedInputSecond, unionGraphSecondInput, Category.assoc,
    isospectralPairToHilbert_snd] using
    congrArg (fun q ↦ q ≫ pullback.snd (ferrersToBase K hn) (ferrersToBase K hm)) hbase

local notation "projectionFirst" => unionGraphFirstInput K hn hm h
local notation "projectionSecond" => unionGraphSecondInput K hn hm h
local notation "SignFirst" => (Scheme.Modules.pullback (projectionFirst)).obj (isospectralStructureSignSheaf K hn)
local notation "SignSecond" => (Scheme.Modules.pullback (projectionSecond)).obj (isospectralStructureSignSheaf K hm)

/-- The product of the two input sign lines, pulled back to the graph ambient. -/
abbrev graphOrderedInputExternalSignLine : (Ambient).Modules := schemeModuleTensor (SignFirst) (SignSecond)

private def graphOrderedInputFirstSignMorphism : (SignFirst) ⟶ graphOrderedInputModule K hn hm h :=
  (Scheme.Modules.pullback (projectionFirst)).map (isospectralStructureSignInclusion K hn) ≫
    structurePushforwardBaseChangeMorphism (graphOrderedInputFirst_over K hn hm h)

private def graphOrderedInputSecondSignMorphism : (SignSecond) ⟶ graphOrderedInputModule K hn hm h :=
  (Scheme.Modules.pullback (projectionSecond)).map (isospectralStructureSignInclusion K hm) ≫
    structurePushforwardBaseChangeMorphism (graphOrderedInputSecond_over K hn hm h)

variable (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m))

private theorem graphOrderedInputFirst_relabel :
    (relabelInput) ≫ graphOrderedInputFirst K hn hm h =
      graphOrderedInputFirst K hn hm h ≫ (isospectralRelabelIso K hn σ).hom := by
  simp only [graphOrderedInputFirst, Category.assoc, orderedGraphInputsBlockRelabel,
    isospectralPairBlockRelabel, pullback.map, pullback.lift_fst_assoc, pullback.lift_fst]

private theorem graphOrderedInputSecond_relabel :
    (relabelInput) ≫ graphOrderedInputSecond K hn hm h =
      graphOrderedInputSecond K hn hm h ≫ (isospectralRelabelIso K hm τ).hom := by
  simp only [graphOrderedInputSecond, Category.assoc, orderedGraphInputsBlockRelabel,
    isospectralPairBlockRelabel, pullback.map, pullback.lift_fst_assoc, pullback.lift_snd]

private theorem graphOrderedInputFirstSignMorphism_eigen :
    graphOrderedInputFirstSignMorphism K hn hm h ≫ (graphOrderedInputModuleAction σ τ K hn hm h).asHom =
      (Equiv.Perm.sign σ : ℤ) • graphOrderedInputFirstSignMorphism K hn hm h :=
  structurePushforwardBaseChange_of_signed_map (graphOrderedInputFirst_over K hn hm h)
    (isospectralRelabelIso K hn σ).hom (isospectralRelabelIso_hom_toHilbert K hn σ)
    (relabelInput) (orderedGraphInputsBlockRelabel_toAmbient σ τ K hn hm h)
    (graphOrderedInputFirst_relabel K hn hm h σ τ) (isospectralStructureSignInclusion K hn)
    (Equiv.Perm.sign σ : ℤ) (schemeModuleSignEigensheafι_eigen (isospectralStructureDirectImageAction K hn)
      (fun a ↦ (Equiv.Perm.sign a : ℤ)) σ)

private theorem graphOrderedInputSecondSignMorphism_eigen :
    graphOrderedInputSecondSignMorphism K hn hm h ≫ (graphOrderedInputModuleAction σ τ K hn hm h).asHom =
      (Equiv.Perm.sign τ : ℤ) • graphOrderedInputSecondSignMorphism K hn hm h :=
  structurePushforwardBaseChange_of_signed_map (graphOrderedInputSecond_over K hn hm h)
    (isospectralRelabelIso K hm τ).hom (isospectralRelabelIso_hom_toHilbert K hm τ)
    (relabelInput) (orderedGraphInputsBlockRelabel_toAmbient σ τ K hn hm h)
    (graphOrderedInputSecond_relabel K hn hm h σ τ) (isospectralStructureSignInclusion K hm)
    (Equiv.Perm.sign τ : ℤ) (schemeModuleSignEigensheafι_eigen (isospectralStructureDirectImageAction K hm)
      (fun a ↦ (Equiv.Perm.sign a : ℤ)) τ)

private abbrev GraphProductPerm (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)
local notation "Perms" => GraphProductPerm K n m
local notation "χ" => (fun g : Perms ↦ (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ))
local notation "ρ" => (fun g : Perms ↦ graphOrderedInputModuleAction g.1 g.2 K hn hm h)

/-- Multiplication of the two pulled-back input functions factors through
ordered input sign. -/
def graphOrderedInputExternalSignMap :
    graphOrderedInputExternalSignLine K hn hm h ⟶ graphOrderedInputSignSheaf K hn hm h :=
  schemeModuleSignEigensheafLift (ρ) (χ)
    (schemeModuleTensorMap (graphOrderedInputFirstSignMorphism K hn hm h)
      (graphOrderedInputSecondSignMorphism K hn hm h) ≫ structurePushforwardMultiplication (forgetInputs))
    (fun g ↦ structurePushforwardMultiplication_of_signed_maps
      (graphOrderedInputFirstSignMorphism K hn hm h) (graphOrderedInputSecondSignMorphism K hn hm h)
      (orderedGraphInputsBlockRelabel g.1 g.2 K hn hm h)
      (orderedGraphInputsBlockRelabel_toAmbient g.1 g.2 K hn hm h)
      (Equiv.Perm.sign g.1 : ℤ) (Equiv.Perm.sign g.2 : ℤ)
      (graphOrderedInputFirstSignMorphism_eigen K hn hm h g.1 g.2)
      (graphOrderedInputSecondSignMorphism_eigen K hn hm h g.1 g.2))

@[reassoc]
theorem graphOrderedInputExternalSignMap_ι :
    graphOrderedInputExternalSignMap K hn hm h ≫ schemeModuleSignEigensheafι (ρ) (χ) =
      schemeModuleTensorMap (graphOrderedInputFirstSignMorphism K hn hm h)
        (graphOrderedInputSecondSignMorphism K hn hm h) ≫ structurePushforwardMultiplication (forgetInputs) :=
  schemeModuleSignEigensheafLift_ι _ _ _ _

end Geometry

section FactorChart

variable (K : Type u) [Field K] [Algebra ℚ K] {n : ℕ} (hn : 0 < n)
  (D : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]

local notation "FactorOpen" => (ferrersChartInclusion K hn D).opensRange
local notation "FactorRing" => orderedChartFiberRing K D R
local notation "FactorSign" => isospectralStructureSignSheaf K hn
local notation "Vandermonde" => isospectralSignChartVandermonde K hn D
local notation "factorProjection" => isospectralToHilbert K hn
local notation "factorOrderedPoints" => isospectralToOrderedPoints K hn

omit [Algebra ℚ K] [Algebra K R] [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
private theorem orderedChartFiberProjection_alternant :
    orderedChartFiberProjectionRingHom K D R (orderedPolynomialAlternant K (ferrersWords D)) =
      orderedChartBaseChangeSignVector K D hn R := by
  change (1 : R) ⊗ₜ[CoordinateRing K (ferrersWords D)]
      reducedOrderedChartOrderedHom K D (orderedPolynomialAlternant K (ferrersWords D)) = _
  rw [← reducedOrderedChartVandermonde_eq_alternant, orderedChartBaseChangeSignVector]

variable {X Y : Scheme.{u}} (c : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion c]
  {q : Y ⟶ X} {T : Type u} [CommRing T] {g : Spec (CommRingCat.of T) ⟶ Y}
  {s : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)}
  (H : IsPullback s g c q) {j : X ⟶ ferrersScheme K hn} {f : Y ⟶ isospectralHilbertScheme K hn}
  (comm : f ≫ isospectralToHilbert K hn = q ≫ j)
  (hW : c.opensRange ≤ j ⁻¹ᵁ (ferrersChartInclusion K hn D).opensRange)
  (k : orderedChartFiberRing K D R →+* T) (hk : g ≫ f = Spec.map (CommRingCat.ofHom k) ≫ orderedGraphChartFiberPoint K D R hn)

omit [Algebra K R] [Algebra (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
private theorem orderedSignFrame_app_baseChange_raw :
    (((Scheme.Modules.pullback j).map (isospectralStructureSignInclusion K hn) ≫
      structurePushforwardBaseChangeMorphism comm).app c.opensRange
        (schemeModulePullbackSectionOnLE j (FactorSign) hW (Vandermonde))) =
    (f ≫ factorOrderedPoints).appLE ⊤ (q ⁻¹ᵁ c.opensRange)
      (by rw [Scheme.Hom.preimage_top]; exact le_top)
      ((Scheme.ΓSpecIso (CommRingCat.of (OrderedCoordinateRing K n))).inv
        (orderedPolynomialAlternant K (ferrersWords D))) := by
  let U := FactorOpen
  let V := q ⁻¹ᵁ c.opensRange
  let P := OrderedCoordinateRing K n
  let poly := orderedPolynomialAlternant K (ferrersWords D)
  let z := (Scheme.ΓSpecIso (CommRingCat.of P)).inv poly
  have hV : V ≤ f ⁻¹ᵁ (factorProjection ⁻¹ᵁ U) := by
    change V ≤ (f ≫ factorProjection) ⁻¹ᵁ U
    rw [comm]
    exact q.preimage_mono hW
  have hTop : factorProjection ⁻¹ᵁ U ≤ (factorOrderedPoints) ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top]
    exact le_top
  have hBase := structurePushforwardBaseChange_map_pullbackSectionOnLE comm
    (isospectralStructureSignInclusion K hn) hW (Vandermonde)
  have hx : (isospectralStructureSignInclusion K hn).app U (Vandermonde) =
      (factorOrderedPoints).appLE ⊤ (factorProjection ⁻¹ᵁ U) hTop z :=
    isospectralSignChartVandermonde_inclusion K hn D
  have hComp := congrArg (fun b : Γ(Spec (CommRingCat.of P), ⊤) ⟶ Γ(Y, V) ↦ b z)
    (Scheme.Hom.appLE_comp_appLE f (factorOrderedPoints) _ _ _ hTop hV)
  exact hBase.trans ((congrArg (f.appLE (factorProjection ⁻¹ᵁ U) V hV) hx).trans hComp)

include hk in
omit [Algebra K R] [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
private theorem orderedSignFrame_chart_projection :
    g ≫ (f ≫ factorOrderedPoints) = Spec.map (CommRingCat.ofHom
      (k.comp (orderedChartFiberProjectionRingHom K D R))) := by
  let V := CommRingCat.of T
  let B := CommRingCat.of FactorRing
  let P := CommRingCat.of (OrderedCoordinateRing K n)
  let ev := orderedChartFiberProjectionRingHom K D R
  let k₀ : B ⟶ V := CommRingCat.ofHom k
  let ev₀ : P ⟶ B := CommRingCat.ofHom ev
  let p₀ : Spec B ⟶ isospectralHilbertScheme K hn := orderedGraphChartFiberPoint K D R hn
  let f₀ : isospectralHilbertScheme K hn ⟶ Spec P := factorOrderedPoints
  have hPoint : p₀ ≫ f₀ = Spec.map ev₀ := by
    change ((isospectralChartFiberCoordinateIso K D R hn).inv ≫ pullback.snd _ _) ≫ factorOrderedPoints = _
    rw [Category.assoc]
    exact isospectralChartFiberCoordinateIso_inv_toOrderedPoints K D R hn
  have hComp : Spec.map k₀ ≫ Spec.map ev₀ = Spec.map (CommRingCat.ofHom (k.comp ev)) :=
    (Spec.map_comp ev₀ k₀).symm
  have hInput : g ≫ f = Spec.map k₀ ≫ p₀ := hk
  have h1 : (g ≫ f) ≫ f₀ = (Spec.map k₀ ≫ p₀) ≫ f₀ :=
    congrArg (fun s : Spec V ⟶ isospectralHilbertScheme K hn ↦ s ≫ f₀) hInput
  have h2 : Spec.map k₀ ≫ (p₀ ≫ f₀) = Spec.map k₀ ≫ Spec.map ev₀ :=
    congrArg (fun s : Spec B ⟶ Spec P ↦ Spec.map k₀ ≫ s) hPoint
  exact (Category.assoc g f f₀).symm.trans (h1.trans
    ((Category.assoc (Spec.map k₀) p₀ f₀).trans (h2.trans hComp)))

include hk in
omit [Algebra K R] [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
private theorem orderedSignFrame_chart_polynomial_value :
    (graphChartSectionIso H).hom
      ((f ≫ factorOrderedPoints).appLE ⊤ (q ⁻¹ᵁ c.opensRange)
        (by rw [Scheme.Hom.preimage_top]; exact le_top)
        ((Scheme.ΓSpecIso (CommRingCat.of (OrderedCoordinateRing K n))).inv
          (orderedPolynomialAlternant K (ferrersWords D)))) =
      (k.comp (orderedChartFiberProjectionRingHom K D R)) (orderedPolynomialAlternant K (ferrersWords D)) :=
  graphChartSectionIso_eval_polynomial (P := OrderedCoordinateRing K n) H (f ≫ factorOrderedPoints)
    (k.comp (orderedChartFiberProjectionRingHom K D R))
    (orderedSignFrame_chart_projection K hn D R k hk) (orderedPolynomialAlternant K (ferrersWords D))

include hk in
omit [Algebra K R] [IsScalarTower K (CoordinateRing K (ferrersWords D)) R] in
private theorem orderedSignFrame_app_baseChange_chart :
    (graphChartSectionIso H).hom
      (((Scheme.Modules.pullback j).map (isospectralStructureSignInclusion K hn) ≫
        structurePushforwardBaseChangeMorphism comm).app c.opensRange
          (schemeModulePullbackSectionOnLE j (FactorSign) hW (Vandermonde))) =
      k (orderedChartBaseChangeSignVector K D hn R) := by
  have hValue := orderedSignFrame_chart_polynomial_value K hn D R c H k hk
  have hPoly := congrArg (fun z : FactorRing ↦ k z) (orderedChartFiberProjection_alternant K hn D R)
  exact (congrArg (fun z : Γ(Y, q ⁻¹ᵁ c.opensRange) ↦ (graphChartSectionIso H).hom z)
    (orderedSignFrame_app_baseChange_raw K hn D R c comm hW)).trans (hValue.trans hPoly)

end FactorChart
private theorem opensRange_le_preimage_of_factor {Y X V U : Scheme.{u}}
    (c : V ⟶ Y) (p : Y ⟶ X) (j : U ⟶ X) (g : V ⟶ U)
    [IsOpenImmersion c] [IsOpenImmersion j] (h : c ≫ p = g ≫ j) : c.opensRange ≤ p ⁻¹ᵁ j.opensRange := by
  rintro _ ⟨x, rfl⟩
  change p (c x) ∈ j.opensRange
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
  exact ⟨g x, rfl⟩

section TripleChart

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [chartOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "OrderedInputs" => orderedGraphInputsOverAmbient K hn hm h
local notation "chart" => hilbertChartTriple K D E L R hn hm h
local notation "W" => (chart).opensRange
local notation "projectionFirst" => unionGraphFirstInput K hn hm h
local notation "projectionSecond" => unionGraphSecondInput K hn hm h
local notation "baseFirst" => ferrersChartInclusion K hn D
local notation "baseSecond" => ferrersChartInclusion K hm E
local notation "SignFirst" => (Scheme.Modules.pullback (projectionFirst)).obj (isospectralStructureSignSheaf K hn)
local notation "SignSecond" => (Scheme.Modules.pullback (projectionSecond)).obj (isospectralStructureSignSheaf K hm)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "U" => A ⊗[R] B

local instance graphProductChartInputRing : CommRing U :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance graphProductChartInputAlgebra : Algebra R U :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := A) («B» := B)

omit [Algebra ℚ K] chartOpen in
private theorem hilbertChartTriple_firstProjection :
    (chart) ≫ projectionFirst = Spec.algebraMap (CoordinateRing K (ferrersWords D)) R ≫ baseFirst := by
  simp only [unionGraphFirstInput, hilbertChartTriple, pullback.lift_fst_assoc,
    hilbertChartInputPair, pullback.lift_fst]

omit [Algebra ℚ K] chartOpen in
private theorem hilbertChartTriple_secondProjection :
    (chart) ≫ projectionSecond = Spec.algebraMap (CoordinateRing K (ferrersWords E)) R ≫ baseSecond := by
  simp only [unionGraphSecondInput, hilbertChartTriple, pullback.lift_fst_assoc,
    hilbertChartInputPair, pullback.lift_snd]

omit [Algebra ℚ K] in
private theorem tripleChart_le_firstInputOpen : (W) ≤ (projectionFirst) ⁻¹ᵁ (baseFirst).opensRange :=
  opensRange_le_preimage_of_factor (chart) (projectionFirst) (baseFirst) _
    (hilbertChartTriple_firstProjection K D E L R hn hm h)

omit [Algebra ℚ K] in
private theorem tripleChart_le_secondInputOpen : (W) ≤ (projectionSecond) ⁻¹ᵁ (baseSecond).opensRange :=
  opensRange_le_preimage_of_factor (chart) (projectionSecond) (baseSecond) _
    (hilbertChartTriple_secondProjection K D E L R hn hm h)

local notation "chartVandermondeFirst" => schemeModulePullbackSectionOnLE (projectionFirst)
    (isospectralStructureSignSheaf K hn) (tripleChart_le_firstInputOpen K D E L R hn hm h)
      (isospectralSignChartVandermonde K hn D)
local notation "chartVandermondeSecond" => schemeModulePullbackSectionOnLE (projectionSecond)
    (isospectralStructureSignSheaf K hm) (tripleChart_le_secondInputOpen K D E L R hn hm h)
      (isospectralSignChartVandermonde K hm E)
local notation "inputSections" => graphOrderedInputChartSectionsEquiv K D E L R hn hm h

private theorem graphOrderedInputFirstSignMorphism_app_chart :
    (inputSections) ((graphOrderedInputFirstSignMorphism K hn hm h).app W (chartVandermondeFirst)) =
      (orderedChartBaseChangeSignVector K D hn R) ⊗ₜ[R] (1 : B) :=
  orderedSignFrame_app_baseChange_chart K hn D R (chart)
    (graphOrderedInputChart_isPullback K D E L R hn hm h) (graphOrderedInputFirst_over K hn hm h)
    (tripleChart_le_firstInputOpen K D E L R hn hm h)
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] U).toRingHom
    (graphOrderedInputChart_toFirst K D E L R hn hm h)

private theorem graphOrderedInputSecondSignMorphism_app_chart :
    (inputSections) ((graphOrderedInputSecondSignMorphism K hn hm h).app W (chartVandermondeSecond)) =
      (1 : A) ⊗ₜ[R] (orderedChartBaseChangeSignVector K E hm R) :=
  orderedSignFrame_app_baseChange_chart K hm E R (chart)
    (graphOrderedInputChart_isPullback K D E L R hn hm h) (graphOrderedInputSecond_over K hn hm h)
    (tripleChart_le_secondInputOpen K D E L R hn hm h)
    (Algebra.TensorProduct.includeRight : B →ₐ[R] U).toRingHom
    (graphOrderedInputChart_toSecond K D E L R hn hm h)

private abbrev graphOrderedInputProductFrame : Γ(graphOrderedInputExternalSignLine K hn hm h, W) :=
  schemeModuleTensorSection (SignFirst) (SignSecond) W (chartVandermondeFirst) (chartVandermondeSecond)

private abbrev InputProductPerm (_ : Type u) (n m : ℕ) :=
  Equiv.Perm (OrderedLabel.{u} n) × Equiv.Perm (OrderedLabel.{u} m)
local notation "Perms" => InputProductPerm K n m
local notation "χ" => (fun g : Perms ↦ (Equiv.Perm.sign g.1 : ℤ) * (Equiv.Perm.sign g.2 : ℤ))
local notation "ρ" => (fun g : Perms ↦ graphOrderedInputModuleAction g.1 g.2 K hn hm h)

/-- The native comparison carries the exterior product of the two evaluation
frames to the tensor of their actual ordered Vandermonde classes. -/
theorem graphOrderedInputExternalSignMap_app_chart_frame :
    (graphOrderedInputSignChartSectionsEquiv K D E L R hn hm h
      ((graphOrderedInputExternalSignMap K hn hm h).app W (graphOrderedInputProductFrame K D E L R hn hm h)) : U) =
    (orderedChartBaseChangeSignVector K D hn R) ⊗ₜ[R] (orderedChartBaseChangeSignVector K E hm R) := by
  let P := graphOrderedInputModule K hn hm h
  let a := graphOrderedInputFirstSignMorphism K hn hm h
  let b := graphOrderedInputSecondSignMorphism K hn hm h
  let q := orderedGraphInputsToAmbient K hn hm h
  let x := graphOrderedInputProductFrame K D E L R hn hm h
  let y := chartVandermondeFirst
  let z := chartVandermondeSecond
  have hι := congrArg (fun f : graphOrderedInputExternalSignLine K hn hm h ⟶ P ↦ f.app W x)
    (graphOrderedInputExternalSignMap_ι K hn hm h)
  have hComp : (schemeModuleSignEigensheafι (ρ) (χ)).app W ((graphOrderedInputExternalSignMap K hn hm h).app W x) =
      (structurePushforwardMultiplication q).app W (schemeModuleTensorSection P P W (a.app W y) (b.app W z)) := by
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, x, graphOrderedInputProductFrame,
      schemeModuleTensorMap_app_tensorSection] using hι
  have he := hComp.trans (structurePushforwardMultiplication_app q W (a.app W y) (b.app W z))
  have hTarget := graphOrderedInputSignChartSectionsEquiv_apply_coe K D E L R hn hm h
    ((graphOrderedInputExternalSignMap K hn hm h).app W x)
  change _ = (inputSections)
    ((schemeModuleSignEigensheafι (ρ) (χ)).app W ((graphOrderedInputExternalSignMap K hn hm h).app W x)) at hTarget
  calc
    _ = _ := hTarget.trans (congrArg (inputSections) he)
    _ = (inputSections) (a.app W y) * (inputSections) (b.app W z) :=
      (congrArg (fun w : Γ(OrderedInputs, q ⁻¹ᵁ W) ↦ (inputSections) w)
        (structurePushforwardSectionMultiplication_apply q W (a.app W y) (b.app W z))).trans
        (map_mul (inputSections) _ _)
    _ = _ := by
      rw [show (inputSections) (a.app W y) = _ from graphOrderedInputFirstSignMorphism_app_chart K D E L R hn hm h,
        show (inputSections) (b.app W z) = _ from graphOrderedInputSecondSignMorphism_app_chart K D E L R hn hm h,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem frameSectionLinearEquiv_one {X : Scheme.{u}} {M : X.Modules} {V : X.Opens}
    {s : Γ(M, V)} (hs : IsFrameOn s V) : moduleFrameSectionLinearEquiv hs 1 = s := by
  change (1 : Γ(X, V)) • M.presheaf.map (homOfLE (le_refl V)).op s = s
  simp only [one_smul, show (homOfLE (le_refl V)).op = 𝟙 _ from Subsingleton.elim _ _,
    M.presheaf.map_id, ConcreteCategory.id_apply]

variable [IsAlgClosed K]

variable [firstQC : ((Scheme.Modules.pullback (unionGraphFirstInput K hn hm h)).obj
    (isospectralStructureSignSheaf K hn)).IsQuasicoherent]
  [secondQC : ((Scheme.Modules.pullback (unionGraphSecondInput K hn hm h)).obj
    (isospectralStructureSignSheaf K hm)).IsQuasicoherent]

include firstQC secondQC in
private theorem graphOrderedInputProductFrame_exists_linearEquiv :
    ∃ e : Γ(Ambient, W) ≃ₗ[Γ(Ambient, W)] Γ(graphOrderedInputExternalSignLine K hn hm h, W),
      e 1 = graphOrderedInputProductFrame K D E L R hn hm h := by
  let V₁ := (baseFirst).opensRange
  let V₂ := (baseSecond).opensRange
  let M₁ := isospectralStructureSignSheaf K hn
  let M₂ := isospectralStructureSignSheaf K hm
  let φ₁ := isospectralSignChartVandermonde K hn D
  let φ₂ := isospectralSignChartVandermonde K hm E
  let _ : M₁.IsQuasicoherent := isospectralStructureSignSheaf_isQuasicoherent K hn
  let _ : M₂.IsQuasicoherent := isospectralStructureSignSheaf_isQuasicoherent K hm
  let e₁ : Γ(ferrersScheme K hn, V₁) ≃ₗ[Γ(ferrersScheme K hn, V₁)] Γ(M₁, V₁) :=
    moduleFrameSectionLinearEquiv (isFrameOn_isospectralSignChartVandermonde K hn D)
  let e₂ : Γ(ferrersScheme K hm, V₂) ≃ₗ[Γ(ferrersScheme K hm, V₂)] Γ(M₂, V₂) :=
    moduleFrameSectionLinearEquiv (isFrameOn_isospectralSignChartVandermonde K hm E)
  let h₁ := tripleChart_le_firstInputOpen K D E L R hn hm h
  let h₂ := tripleChart_le_secondInputOpen K D E L R hn hm h
  let hW := isAffineOpen_opensRange (chart)
  let f₁ := schemeModulePullbackFrameOnLE (projectionFirst) M₁ (isAffineOpen_opensRange (baseFirst)) hW h₁ e₁
  let f₂ := schemeModulePullbackFrameOnLE (projectionSecond) M₂ (isAffineOpen_opensRange (baseSecond)) hW h₂ e₂
  have hφ₁ : f₁ 1 = (chartVandermondeFirst) := by
    rw [show f₁ 1 = schemeModulePullbackSectionOnLE (projectionFirst) M₁ h₁ (e₁ 1) from
      schemeModulePullbackFrameOnLE_one _ _ _ _ _ _, show e₁ 1 = φ₁ from frameSectionLinearEquiv_one _]
  have hφ₂ : f₂ 1 = (chartVandermondeSecond) := by
    rw [show f₂ 1 = schemeModulePullbackSectionOnLE (projectionSecond) M₂ h₂ (e₂ 1) from
      schemeModulePullbackFrameOnLE_one _ _ _ _ _ _, show e₂ 1 = φ₂ from frameSectionLinearEquiv_one _]
  let T := schemeModuleFramedTensorSectionsEquiv (SignFirst) (SignSecond) hW f₂
  refine ⟨f₁.trans T.symm, T.injective ?_⟩
  rw [LinearEquiv.trans_apply, T.apply_symm_apply]
  change f₁ 1 = T (schemeModuleTensorSection (SignFirst) (SignSecond) W
    (chartVandermondeFirst) (chartVandermondeSecond))
  rw [show T (schemeModuleTensorSection (SignFirst) (SignSecond) W
        (chartVandermondeFirst) (chartVandermondeSecond)) = f₂.symm (chartVandermondeSecond) •
          (chartVandermondeFirst) from schemeModuleFramedTensorSectionsEquiv_section (SignFirst) (SignSecond) hW f₂
            (chartVandermondeFirst) (chartVandermondeSecond),
    ← hφ₂, f₂.symm_apply_apply, one_smul, hφ₁]

end TripleChart

section FrameComparison

variable {S R M N Model : Type u} [CommRing S] [CommRing R]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [AddCommGroup Model] [Module R Model] (scalar : S ≃+* R)

local instance : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
local instance : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv scalar.symm

private theorem linearMap_bijective_of_frame_image (f : M →ₗ[S] N)
    (eSource : S ≃ₗ[S] M) (coordinates : N ≃ₛₗ[scalar.toRingHom] Model) (eTarget : R ≃ₗ[R] Model)
    (h : coordinates (f (eSource 1)) = eTarget 1) : Function.Bijective f := by
  have he (r : S) : coordinates (f (eSource r)) = eTarget (scalar r) := by
    have hr : eSource r = r • eSource 1 := by simpa only [smul_eq_mul, mul_one] using (map_smul eSource r (1 : S))
    rw [hr, f.map_smul, coordinates.map_smulₛₗ, h]
    change scalar r • eTarget 1 = eTarget (scalar r)
    simpa only [smul_eq_mul, mul_one] using (map_smul eTarget (scalar r) (1 : R)).symm
  constructor
  · intro x y hxy
    obtain ⟨r, rfl⟩ := eSource.surjective x
    obtain ⟨s, rfl⟩ := eSource.surjective y
    apply congrArg eSource
    apply scalar.injective
    apply eTarget.injective
    rw [← he r, ← he s, hxy]
  · intro y
    obtain ⟨r, hr⟩ := scalar.surjective (eTarget.symm (coordinates y))
    exact ⟨eSource r, coordinates.injective (by rw [he, hr, eTarget.apply_symm_apply])⟩

end FrameComparison

section AffineIsomorphism

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [flatFirst : Flat (isospectralToHilbert K hn)] [flatSecond : Flat (isospectralToHilbert K hm)]
  [chartOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "chart" => hilbertChartTriple K D E L R hn hm h
local notation "W" => (chart).opensRange
local notation "Rsect" => Γ(Ambient, W)
local notation "InputSign" => graphOrderedInputSignSheaf K hn hm h
local notation "ExternalSign" => graphOrderedInputExternalSignLine K hn hm h
local notation "signMap" => graphOrderedInputExternalSignMap K hn hm h

variable [firstQC : ((Scheme.Modules.pullback (unionGraphFirstInput K hn hm h)).obj
    (isospectralStructureSignSheaf K hn)).IsQuasicoherent]
  [secondQC : ((Scheme.Modules.pullback (unionGraphSecondInput K hn hm h)).obj
    (isospectralStructureSignSheaf K hm)).IsQuasicoherent]

include flatFirst flatSecond firstQC secondQC in
private theorem graphOrderedInputExternalSignMap_bijective_on_chart
    (hSocle : punctualOrderedFiberSocleOne K) : Function.Bijective ((signMap).app W) := by
  obtain ⟨eSource, hSource⟩ := graphOrderedInputProductFrame_exists_linearEquiv K D E L R hn hm h
  obtain ⟨eTarget, hTarget⟩ := exists_graphChartInputVandermondeFrame_of_flat_of_socle K D E R hn hm hSocle
  let F : (Ambient).Modules ⥤ ModuleCat.{u} (Rsect) := schemeModuleSectionsOnOpen W
  let f : Γ(ExternalSign, W) →ₗ[Rsect] Γ(InputSign, W) := (F.map (signMap)).hom
  let scalar : Rsect ≃+* R := graphAmbientCoefficientEquiv (chart)
  let _ : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
  let _ : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv scalar.symm
  let coordinates : Γ(InputSign, W) ≃ₛₗ[scalar.toRingHom] graphChartInputSignSpace K D E R hn hm :=
    graphOrderedInputSignChartSectionsEquiv K D E L R hn hm h
  have h : coordinates (f (eSource 1)) = eTarget 1 := by
    apply Subtype.ext
    exact (congrArg (fun z ↦ (coordinates (f z)).val) hSource).trans
      ((graphOrderedInputExternalSignMap_app_chart_frame K D E L R hn hm h).trans hTarget.symm)
  change Function.Bijective f
  exact linearMap_bijective_of_frame_image (S := Rsect) (R := R)
    (Model := graphChartInputSignSpace K D E R hn hm) scalar f eSource coordinates eTarget h

end AffineIsomorphism

section ExternalProduct

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [flatFirst : Flat (isospectralToHilbert K hn)] [flatSecond : Flat (isospectralToHilbert K hm)]

local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "forgetInputs" => orderedGraphInputsToAmbient K hn hm h
local notation "SignFirst" => (Scheme.Modules.pullback (unionGraphFirstInput K hn hm h)).obj (isospectralStructureSignSheaf K hn)
local notation "SignSecond" => (Scheme.Modules.pullback (unionGraphSecondInput K hn hm h)).obj (isospectralStructureSignSheaf K hm)
local notation "InputSign" => graphOrderedInputSignSheaf K hn hm h
local notation "ExternalSign" => graphOrderedInputExternalSignLine K hn hm h

omit [CharZero K] [IsAlgClosed K] flatFirst flatSecond in
private theorem chartTriple_openSubset_input (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
    (L : FerrersIndex.{u} (n + m)) :
    (chartTripleInclusion K D E L hn hm h).opensRange ≤
      (unionGraphFirstInput K hn hm h) ⁻¹ᵁ (ferrersChartInclusion K hn D).opensRange ∧
    (chartTripleInclusion K D E L hn hm h).opensRange ≤
      (unionGraphSecondInput K hn hm h) ⁻¹ᵁ (ferrersChartInclusion K hm E).opensRange := by
  let S := PairRing K D E
  let R := TripleChartRing K D E L
  let D₀ := CoordinateRing K (ferrersWords D)
  let E₀ := CoordinateRing K (ferrersWords E)
  let t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : S →ₐ[K] R).toRingHom)
  let f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of D₀) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft : D₀ →ₐ[K] S).toRingHom)
  let g : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of E₀) :=
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : E₀ →ₐ[K] S).toRingHom)
  let c := chartTripleInclusion K D E L hn hm h
  constructor
  · apply opensRange_le_preimage_of_factor c _ _ (t ≫ f)
    rw [unionGraphFirstInput, ← Category.assoc, chartTripleInclusion_fst, Category.assoc, chartPairInclusion_fst]
    exact (Category.assoc t f (ferrersChartInclusion K hn D)).symm
  · apply opensRange_le_preimage_of_factor c _ _ (t ≫ g)
    rw [unionGraphSecondInput, ← Category.assoc, chartTripleInclusion_fst, Category.assoc, chartPairInclusion_snd]
    exact (Category.assoc t g (ferrersChartInclusion K hm E)).symm

include flatFirst flatSecond in
/-- Multiplying the two pulled-back signs identifies their external product
with the sign eigensheaf of the actual ordered input algebra. -/
theorem graphOrderedInputExternalSignMap_isIso_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    IsIso (graphOrderedInputExternalSignMap K hn hm h) := by
  let _ : IsAffineHom (forgetInputs) := by
    change IsAffineHom (pullback.snd (isospectralPairToHilbert K hn hm) _)
    infer_instance
  let _ : (graphOrderedInputModule K hn hm h).IsQuasicoherent :=
    schemeClosedStructureModule_isQuasicoherent (forgetInputs)
  let _ : (InputSign).IsQuasicoherent := schemeModuleSignEigensheaf_isQuasicoherent _ _
  let I := (FerrersIndex.{u} n × FerrersIndex.{u} m) × FerrersIndex.{u} (n + m)
  let W (i : I) : (Ambient).Opens := (chartTripleInclusion K i.1.1 i.1.2 i.2 hn hm h).opensRange
  have hW (i : I) : IsAffineOpen (W i) := isAffineOpen_opensRange _
  have hCover (x : Ambient) : ∃ i, x ∈ W i := exists_mem_chartTripleOpensRange K hn hm h x
  have hOpenCover : TopologicalSpace.IsOpenCover W := (chartTripleOpenCover K hn hm h).iSup_opensRange
  let opensFirst (i : I) := (ferrersChartInclusion K hn i.1.1).opensRange
  let opensSecond (i : I) := (ferrersChartInclusion K hm i.1.2).opensRange
  let _ : (isospectralStructureSignSheaf K hn).IsQuasicoherent := isospectralStructureSignSheaf_isQuasicoherent K hn
  let _ : (isospectralStructureSignSheaf K hm).IsQuasicoherent := isospectralStructureSignSheaf_isQuasicoherent K hm
  let _ : (SignFirst).IsQuasicoherent := schemeModulePullback_isQuasicoherent_of_affineSubopenCover
    (unionGraphFirstInput K hn hm h) (isospectralStructureSignSheaf K hn) opensFirst W hOpenCover
    (fun _ ↦ isAffineOpen_opensRange _) hW
    (fun i ↦ (chartTriple_openSubset_input K hn hm h i.1.1 i.1.2 i.2).1)
  let _ : (SignSecond).IsQuasicoherent := schemeModulePullback_isQuasicoherent_of_affineSubopenCover
    (unionGraphSecondInput K hn hm h) (isospectralStructureSignSheaf K hm) opensSecond W hOpenCover
    (fun _ ↦ isAffineOpen_opensRange _) hW
    (fun i ↦ (chartTriple_openSubset_input K hn hm h i.1.1 i.1.2 i.2).2)
  let _ : (ExternalSign).IsQuasicoherent := schemeModuleTensor_isQuasicoherent (SignFirst) (SignSecond)
  let f := graphOrderedInputExternalSignMap K hn hm h
  have hBij (i : I) : Function.Bijective (f.app (W i)) := by
    let D := i.1.1
    let E := i.1.2
    let L := i.2
    let R := TripleChartRing K D E L
    let _ := tripleChartLeftAlgebra K D E L
    let _ := tripleChartMiddleAlgebra K D E L
    let _ := tripleChartOutputAlgebra K D E L
    let _ := tripleChartLeft_isScalarTower K D E L
    let _ := tripleChartMiddle_isScalarTower K D E L
    let _ := tripleChartOutput_isScalarTower K D E L
    let c := hilbertChartTriple K D E L R hn hm h
    have hc : c = chartTripleInclusion K D E L hn hm h := hilbertChartTriple_eq_chartTripleInclusion K D E L hn hm h
    let _ : IsOpenImmersion c := hc.symm ▸ inferInstanceAs (IsOpenImmersion (chartTripleInclusion K D E L hn hm h))
    have he : W i = c.opensRange := by
      apply TopologicalSpace.Opens.ext
      change Set.range (chartTripleInclusion K D E L hn hm h) = Set.range c
      exact congrArg (fun q : Spec (CommRingCat.of R) ⟶ Ambient ↦ Set.range q) hc.symm
    rw [he]
    exact graphOrderedInputExternalSignMap_bijective_on_chart K D E L R hn hm h hSocle
  let _ : Mono f := Cohomology.schemeModule_mono_of_affineCover_sections f W hW hCover (fun i ↦ (hBij i).1)
  let _ : Epi f := Cohomology.schemeModule_epi_of_affineCover_sections f W hW hCover (fun i ↦ (hBij i).2)
  exact isIso_of_mono_of_epi f

end ExternalProduct

section Determinants

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (k l : ℕ)

local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos l
local notation "h" => Nat.add_pos_left (Nat.succ_pos k) (l + 1)
local notation "Ambient" => unionGraphAmbient K (hn) (hm) (h)
local notation "projectionFirst" => unionGraphFirstInput K (hn) (hm) (h)
local notation "projectionSecond" => unionGraphSecondInput K (hn) (hm) (h)

/-- The two tautological determinant lines, pulled back to the complete
Hilbert ambient and tensored there. -/
abbrev graphOrderedInputExternalDeterminantLine : (Ambient).Modules :=
  schemeModuleTensor ((Scheme.Modules.pullback (projectionFirst)).obj (ferrersTautologicalDeterminant K k))
    ((Scheme.Modules.pullback (projectionSecond)).obj (ferrersTautologicalDeterminant K l))

variable [flatFirst : Flat (isospectralToHilbert K (Nat.succ_pos k))]
  [flatSecond : Flat (isospectralToHilbert K (Nat.succ_pos l))]

include flatFirst flatSecond in
/-- The actual input sign line is the external product of the two
tautological determinant lines. -/
def graphOrderedInputExternalDeterminantIso_of_flat_of_socle (hSocle : punctualOrderedFiberSocleOne K) :
    graphOrderedInputExternalDeterminantLine K k l ≅ graphOrderedInputSignSheaf K (hn) (hm) (h) := by
  let _ := graphOrderedInputExternalSignMap_isIso_of_flat_of_socle K (hn) (hm) (h) hSocle
  exact schemeModuleTensorCongrIso ((Scheme.Modules.pullback (projectionFirst)).mapIso (ferrersTautologicalSignLineIso K k))
    ((Scheme.Modules.pullback (projectionSecond)).mapIso (ferrersTautologicalSignLineIso K l)) ≪≫
    asIso (graphOrderedInputExternalSignMap K (hn) (hm) (h))

end Determinants

end QtSelection.Geometry.Character
