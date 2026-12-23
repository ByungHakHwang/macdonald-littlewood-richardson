import QtSelection.Algebra.DualProjectiveBaseChange
import QtSelection.Geometry.Canonical.CochainLinearDualMap
import QtSelection.Geometry.Canonical.TildeAffinePullback
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Coefficient extension of reflected dual complexes
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open scoped TensorProduct ChangeOfRings

namespace QtSelection.Geometry.Canonical

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

local notation "E" => ModuleCat.extendScalars (algebraMap R A)

local instance algebraExtendScalarsAdditive :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)).Additive := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R A)
  let _ : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact Functor.additive_of_preservesBinaryBiproducts F

set_option backward.isDefEq.respectTransparency false in
/-- The canonical module dual comparison for the extension-of-scalars functor. -/
def moduleDualExtendScalarsIso (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    (E).obj (ModuleCat.of R (Module.Dual R M)) ≅ ModuleCat.of A (Module.Dual A ((E).obj M)) :=
  extendScalarsAlongAlgebraMapIso R A (ModuleCat.of R (Module.Dual R M)) ≪≫
    (QtSelection.Algebra.moduleDualBaseChangeProjective R A M).toModuleIso ≪≫
    (Module.Dual.congr (extendScalarsAlongAlgebraMapIso R A M).toLinearEquiv.symm).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the dual comparison on tensors agrees with the original evaluation. -/
theorem moduleDualExtendScalarsIso_hom_tmul_tmul
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (a b : A) (f : Module.Dual R M) (x : M) :
    (moduleDualExtendScalarsIso R A M).hom
        (a ⊗ₜ[R, algebraMap R A] f) (b ⊗ₜ[R, algebraMap R A] x) =
      (a * b) * algebraMap R A (f x) := by
  change QtSelection.Algebra.moduleDualBaseChangeProjective R A M (a ⊗ₜ[R] f)
    (b ⊗ₜ[R] x) = _
  exact QtSelection.Algebra.moduleDualBaseChangeProjective_tmul_tmul R A M a b f x

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of extended duals is natural under precomposition. -/
theorem moduleDualExtendScalarsIso_precomp
    {M N : ModuleCat.{u} R} [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] (f : M ⟶ N) :
    (E).map (ModuleCat.ofHom f.hom.dualMap) ≫ (moduleDualExtendScalarsIso R A M).hom =
      (moduleDualExtendScalarsIso R A N).hom ≫ ModuleCat.ofHom ((E).map f).hom.dualMap := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro g
  let g₀ : Module.Dual R N := g
  let l := (moduleDualExtendScalarsIso R A M).hom
    ((E).map (ModuleCat.ofHom f.hom.dualMap) ((1 : A) ⊗ₜ[R, algebraMap R A] g))
  let r := ((E).map f).hom.dualMap
    ((moduleDualExtendScalarsIso R A N).hom ((1 : A) ⊗ₜ[R, algebraMap R A] g))
  change l = r
  have h : ModuleCat.ofHom l = ModuleCat.ofHom r := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    have h₁ : (E).map (ModuleCat.ofHom f.hom.dualMap) ((1 : A) ⊗ₜ[R, algebraMap R A] g₀) =
        ((1 : A) ⊗ₜ[R, algebraMap R A] (f.hom.dualMap g₀)) := rfl
    have h₂ : (E).map f ((1 : A) ⊗ₜ[R, algebraMap R A] x) =
        ((1 : A) ⊗ₜ[R, algebraMap R A] f x) := rfl
    change (moduleDualExtendScalarsIso R A M).hom
      ((E).map (ModuleCat.ofHom f.hom.dualMap) ((1 : A) ⊗ₜ[R, algebraMap R A] g₀))
      ((1 : A) ⊗ₜ[R, algebraMap R A] x) =
        (moduleDualExtendScalarsIso R A N).hom ((1 : A) ⊗ₜ[R, algebraMap R A] g₀)
          ((E).map f ((1 : A) ⊗ₜ[R, algebraMap R A] x))
    rw [h₁, h₂]
    exact (moduleDualExtendScalarsIso_hom_tmul_tmul R A M 1 1 (f.hom.dualMap g₀) x).trans
      (moduleDualExtendScalarsIso_hom_tmul_tmul R A N 1 1 g₀ (f x)).symm
  exact congrArg ModuleCat.Hom.hom h

local notation "Ec" => Functor.mapHomologicalComplex (E) (ComplexShape.up ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- Extension of scalars commutes with the reflected dual of a cochain
complex of finite projective modules. -/
def cochainLinearDualExtendScalarsIso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)] :
    (Ec).obj (cochainLinearDual K) ≅ cochainLinearDual ((Ec).obj K) := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ moduleDualExtendScalarsIso R A (K.X (-i))) ?_
  intro i j hij
  have hj : i + 1 = j := hij
  subst j
  change (moduleDualExtendScalarsIso R A (K.X (-i))).hom ≫
      (cochainLinearDual ((Ec).obj K)).d i (i + 1) =
    (E).map ((cochainLinearDual K).d i (i + 1)) ≫ (moduleDualExtendScalarsIso R A (K.X (-(i + 1)))).hom
  rw [cochainLinearDual_d, cochainLinearDual_d]
  exact (moduleDualExtendScalarsIso_precomp R A (K.d (-(i + 1)) (-i))).symm

@[simp]
theorem cochainLinearDualExtendScalarsIso_hom_f (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)] (i : ℤ) :
    (cochainLinearDualExtendScalarsIso R A K).hom.f i =
      (moduleDualExtendScalarsIso R A (K.X (-i))).hom :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The cochain dual comparison commutes with precomposition by a cochain map. -/
@[reassoc]
theorem cochainLinearDualExtendScalarsIso_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (f : K ⟶ L) :
    (Ec).map (cochainLinearDualMap f) ≫ (cochainLinearDualExtendScalarsIso R A K).hom =
      (cochainLinearDualExtendScalarsIso R A L).hom ≫ cochainLinearDualMap ((Ec).map f) := by
  apply HomologicalComplex.hom_ext
  intro i
  exact moduleDualExtendScalarsIso_precomp R A (f.f (-i))

section Flat

variable [Module.Flat R A]

local instance algebraExtendScalarsPreservesFiniteLimits :
    PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap R A)) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison for preserved homology takes the image of a
cycle class to the class of the corresponding cycle. -/
theorem mapHomologyIso_inv_homologyπ {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms] [F.PreservesHomology]
    (S : ShortComplex C) :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  let L := S.homologyData.left
  have hId : L.homologyIso.inv = 𝟙 L.H := by
    change ShortComplex.leftHomologyMap' (𝟙 S) L S.leftHomologyData ≫
      ShortComplex.leftHomologyMap' (𝟙 S) S.leftHomologyData L = _
    rw [← ShortComplex.leftHomologyMap'_comp, Category.id_comp, ShortComplex.leftHomologyMap'_id]
  have hπ : L.cyclesIso.inv ≫ S.homologyπ = L.π := by
    rw [← L.π_comp_homologyIso_inv, hId, Category.comp_id]
  have hCycle := L.mapCyclesIso_eq F
  have hH := (L.map F).homologyπ_comp_homologyIso_hom
  have h : (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
    rw [hCycle]
    change (S.map F).homologyπ ≫ (L.map F).homologyIso.hom =
      ((L.map F).cyclesIso.hom ≫ F.map L.cyclesIso.inv) ≫ F.map S.homologyπ
    rw [hH, Category.assoc, ← F.map_comp, hπ]
    rfl
  apply (cancel_epi (S.mapCyclesIso F).hom).mp
  apply (cancel_mono (S.mapHomologyIso F).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc, h]

set_option backward.isDefEq.respectTransparency false in
/-- Flat extension of scalars commutes with the cohomology of the
reflected dual of a degreewise finite projective complex. -/
def cochainLinearDualExtendScalarsHomologyIso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)] (n : ℤ) :
    (E).obj ((cochainLinearDual K).homology n) ≅ (cochainLinearDual ((Ec).obj K)).homology n :=
  (((cochainLinearDual K).sc n).mapHomologyIso (E)).symm ≪≫
    homologyMapIso (cochainLinearDualExtendScalarsIso R A K) n

set_option backward.isDefEq.respectTransparency false in
/-- Flat extension of scalars commutes with the cycles of the reflected dual. -/
def cochainLinearDualExtendScalarsCyclesIso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)] (n : ℤ) :
    (E).obj ((cochainLinearDual K).cycles n) ≅ (cochainLinearDual ((Ec).obj K)).cycles n :=
  (((cochainLinearDual K).sc n).mapCyclesIso (E)).symm ≪≫
    cyclesMapIso (cochainLinearDualExtendScalarsIso R A K) n

set_option backward.isDefEq.respectTransparency false in
/-- The flat comparison on cycles respects their inclusion into the dual term. -/
@[reassoc]
theorem cochainLinearDualExtendScalarsCyclesIso_iCycles (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)] (n : ℤ) :
    (cochainLinearDualExtendScalarsCyclesIso R A K n).hom ≫
        (cochainLinearDual ((Ec).obj K)).iCycles n =
      (E).map ((cochainLinearDual K).iCycles n) ≫ (cochainLinearDualExtendScalarsIso R A K).hom.f n := by
  let D := cochainLinearDual K
  let Z := (D.sc n).mapCyclesIso (E)
  let e := cochainLinearDualExtendScalarsIso R A K
  have h : Z.hom ≫ (E).map (D.iCycles n) = ((Ec).obj D).iCycles n :=
    (D.sc n).mapCyclesIso_hom_iCycles (E)
  have h' : Z.inv ≫ ((Ec).obj D).iCycles n = (E).map (D.iCycles n) :=
    (congrArg (Z.inv ≫ ·) h.symm).trans (Z.inv_hom_id_assoc _)
  change (Z.inv ≫ cyclesMap e.hom n) ≫ _ = _
  rw [Category.assoc, cyclesMap_i, ← Category.assoc, h']

set_option backward.isDefEq.respectTransparency false in
/-- A reflected cocycle evaluates after coefficient extension by the same
scalar extension formula as its underlying dual term. -/
theorem cochainLinearDualExtendScalarsCyclesIso_hom_tmul_eval (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    (n : ℤ) (a b : A) (z : (cochainLinearDual K).cycles n) (x : K.X (-n)) :
    (show Module.Dual A ((E).obj (K.X (-n))) from
      (cochainLinearDual ((Ec).obj K)).iCycles n
        ((cochainLinearDualExtendScalarsCyclesIso R A K n).hom (a ⊗ₜ[R, algebraMap R A] z)))
      (b ⊗ₜ[R, algebraMap R A] x) =
        (a * b) * algebraMap R A
          ((show Module.Dual R (K.X (-n)) from (cochainLinearDual K).iCycles n z) x) := by
  let D := cochainLinearDual K
  let φ : Module.Dual R (K.X (-n)) := D.iCycles n z
  have h := congrArg (fun f ↦ f (a ⊗ₜ[R, algebraMap R A] z))
    (cochainLinearDualExtendScalarsCyclesIso_iCycles R A K n)
  change (cochainLinearDual ((Ec).obj K)).iCycles n
      ((cochainLinearDualExtendScalarsCyclesIso R A K n).hom (a ⊗ₜ[R, algebraMap R A] z)) =
    (moduleDualExtendScalarsIso R A (K.X (-n))).hom
      (a ⊗ₜ[R, algebraMap R A] φ) at h
  exact (congrArg (fun f : (cochainLinearDual ((Ec).obj K)).X n ↦
    (show Module.Dual A ((E).obj (K.X (-n))) from f) (b ⊗ₜ[R, algebraMap R A] x)) h).trans
    (moduleDualExtendScalarsIso_hom_tmul_tmul R A (K.X (-n)) a b φ x)

set_option backward.isDefEq.respectTransparency false in
/-- The flat homology comparison sends the class of any reflected
cocycle to the class of its coefficient extension. -/
@[reassoc]
theorem cochainLinearDualExtendScalarsHomologyIso_homologyπ (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)] (n : ℤ) :
    (E).map ((cochainLinearDual K).homologyπ n) ≫ (cochainLinearDualExtendScalarsHomologyIso R A K n).hom =
      (cochainLinearDualExtendScalarsCyclesIso R A K n).hom ≫
        (cochainLinearDual ((Ec).obj K)).homologyπ n := by
  let D := cochainLinearDual K
  let Z := (D.sc n).mapCyclesIso (E)
  let T := (D.sc n).mapHomologyIso (E)
  let e := cochainLinearDualExtendScalarsIso R A K
  have h := mapHomologyIso_inv_homologyπ (E) (D.sc n)
  change (E).map (D.homologyπ n) ≫ T.inv = Z.inv ≫ ((Ec).obj D).homologyπ n at h
  change (E).map (D.homologyπ n) ≫ T.inv ≫ homologyMap e.hom n =
    (Z.inv ≫ cyclesMap e.hom n) ≫ _
  rw [← Category.assoc, h, Category.assoc, homologyπ_naturality, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- On a tensor of a cohomology class, the comparison uses the
coefficient extension of a representative cocycle. -/
theorem cochainLinearDualExtendScalarsHomologyIso_hom_tmul (K : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    (n : ℤ) (a : A) (z : (cochainLinearDual K).cycles n) :
    (cochainLinearDualExtendScalarsHomologyIso R A K n).hom
        (a ⊗ₜ[R, algebraMap R A] ((cochainLinearDual K).homologyπ n z)) =
      (cochainLinearDual ((Ec).obj K)).homologyπ n
        ((cochainLinearDualExtendScalarsCyclesIso R A K n).hom (a ⊗ₜ[R, algebraMap R A] z)) :=
  congrArg (fun f ↦ f (a ⊗ₜ[R, algebraMap R A] z))
    (cochainLinearDualExtendScalarsHomologyIso_homologyπ R A K n)

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology comparison preserves maps induced by precomposition. -/
@[reassoc]
theorem cochainLinearDualExtendScalarsHomologyIso_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    [∀ i : ℤ, Module.Finite R (K.X i)] [∀ i : ℤ, Module.Projective R (K.X i)]
    [∀ i : ℤ, Module.Finite R (L.X i)] [∀ i : ℤ, Module.Projective R (L.X i)]
    (f : K ⟶ L) (n : ℤ) :
    (E).map (homologyMap (cochainLinearDualMap f) n) ≫
        (cochainLinearDualExtendScalarsHomologyIso R A K n).hom =
      (cochainLinearDualExtendScalarsHomologyIso R A L n).hom ≫
        homologyMap (cochainLinearDualMap ((Ec).map f)) n := by
  let g := cochainLinearDualMap f
  let zK := ((cochainLinearDual K).sc n).mapHomologyIso (E)
  let zL := ((cochainLinearDual L).sc n).mapHomologyIso (E)
  let H := homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) n
  let bK := (cochainLinearDualExtendScalarsIso R A K).hom
  let bL := (cochainLinearDualExtendScalarsIso R A L).hom
  have h : (E).map (homologyMap g n) ≫ zK.inv = zL.inv ≫ H.map ((Ec).map g) :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) n).map g) (E)
  change (E).map (homologyMap g n) ≫ zK.inv ≫ H.map bK =
    (zL.inv ≫ H.map bL) ≫ H.map (cochainLinearDualMap ((Ec).map f))
  rw [← Category.assoc, h, Category.assoc, ← H.map_comp,
    cochainLinearDualExtendScalarsIso_naturality, H.map_comp, Category.assoc]

end Flat

end QtSelection.Geometry.Canonical
