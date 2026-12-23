import QtSelection.Geometry.Cohomology.AffineOrderedCechComparison
import QtSelection.Geometry.Canonical.ProjectiveCanonicalCechTrace
import QtSelection.Geometry.Canonical.ProjectiveOrdinaryCechHomology
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.ShortExact

/-!
# Ordered Čech cohomology over an affine base ring

The base-linear section functor has right-derived modules whose underlying groups are
its usual derived sections. The ordered Čech comparison retains the base action,
using the augmentation in degree zero and the connecting maps in positive degrees.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.Basis
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- Sections as a module over the base affine ring. -/
def schemeLinearSections (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} R :=
  schemeModuleSectionFunctor f ⋙ (evaluation _ _).obj (op U)

set_option backward.isDefEq.respectTransparency false in
instance schemeModuleSectionFunctor_additive : (schemeModuleSectionFunctor f).Additive where
  map_add {M N} a b := by
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

instance schemeLinearSections_additive (U : X.Opens) : (schemeLinearSections f U).Additive := by
  unfold schemeLinearSections
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The underlying additive functor of base-linear sections is the section functor of Mathlib
and the derived-section implementation. -/
def schemeLinearSectionsForgetIso (U : X.Opens) :
    schemeLinearSections f U ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅
      secFunctor (SheafOfModules.toSheaf X.ringCatSheaf) U :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {M N} φ ↦ by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The right-derived section functor retains the base action, and forgetting it recovers the
usual derived-section group. -/
def schemeLinearDerivedSectionsForgetIso (M : X.Modules) (U : X.Opens) (n : ℕ) :
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj
      (((schemeLinearSections f U).rightDerived n).obj M) ≅ Hgroup X.ringCatSheaf U n M := by
  let I := InjectiveResolution.of M
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let S := schemeLinearSections f U
  let T₀ : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf X.ringCatSheaf
  letI : T₀.Additive := inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Additive
  let T := secFunctor T₀ U
  letI : T.Additive := secFunctorAdditive T₀ U
  let K := (S.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let e : S ⋙ G ≅ T := schemeLinearSectionsForgetIso f U
  let eK : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K ≅
      (T.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
    (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)).app I.cocomplex
  exact G.mapIso (I.isoRightDerivedObj S n) ≪≫ ((K.sc n).mapHomologyIso G).symm ≪≫
    HomologicalComplex.homologyMapIso eK n ≪≫ (I.isoRightDerivedObj T n).symm

end QtSelection.Geometry.Cohomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.Basis Stacks.Cohomology.BasisCycles
open Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

set_option backward.isDefEq.respectTransparency false in
instance schemeLinearSections_preservesFiniteLimits (V : X.Opens) :
    PreservesFiniteLimits (schemeLinearSections f V) := by
  let T : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf X.ringCatSheaf
  let _ : PreservesFiniteLimits T := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf))
  let e : schemeLinearSections f V ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅ secFunctor T V :=
    schemeLinearSectionsForgetIso f V
  let _ : PreservesFiniteLimits (schemeLinearSections f V ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    preservesFiniteLimits_of_natIso e.symm
  exact preservesFiniteLimits_of_reflects_of_preserves (schemeLinearSections f V)
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The base-linear sections of consecutive resolution cycles are exact when the corresponding
derived group vanishes. -/
theorem linearCycleSequence_shortExact_sections {M : X.Modules} (I : InjectiveResolution M)
    (V : X.Opens) (m : ℕ) (hV : IsZero (Hgroup X.ringCatSheaf V (m + 1) M)) :
    ((resolutionCycleSequence I m).map (schemeLinearSections f V)).ShortExact := by
  let T : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf X.ringCatSheaf
  let _ : T.Additive := inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Additive
  let _ : PreservesFiniteLimits T := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf))
  let _ : (secFunctor T V).Additive := secFunctorAdditive T V
  let S := resolutionCycleSequence I m
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let e : schemeLinearSections f V ⋙ G ≅ secFunctor T V := schemeLinearSectionsForgetIso f V
  apply ShortExact.reflects_shortExact_of_faithful G
  have hs := resolutionCycleSequence_shortExact_sections I T V m hV
  exact ShortComplex.shortExact_of_iso (S.mapNatIso e.symm) hs

set_option backward.isDefEq.respectTransparency false in
/-- The base-linear section group is the cokernel of sections of consecutive resolution cycles. -/
def linearResolutionSectionCokernelIso {M : X.Modules} (I : InjectiveResolution M)
    (V : X.Opens) (m : ℕ) :
    cokernel ((schemeLinearSections f V).map (I.cocomplex.toCycles m (m + 1))) ≅
      (((schemeLinearSections f V).rightDerived (m + 1)).obj M) := by
  let C := I.cocomplex
  let G := schemeLinearSections f V
  let K := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let S := K.sc' m (m + 1) (m + 2)
  let i : G.obj (C.cycles (m + 1)) ⟶ S.X₂ := G.map (C.iCycles (m + 1))
  let p : S.X₁ ⟶ G.obj (C.cycles (m + 1)) := G.map (C.toCycles m (m + 1))
  have hi : i ≫ S.g = 0 := by
    change G.map (C.iCycles (m + 1)) ≫ G.map (C.d (m + 1) (m + 2)) = 0
    rw [← G.map_comp, C.iCycles_d, G.map_zero]
  let hker : IsLimit (KernelFork.ofι i hi) :=
    KernelFork.mapIsLimit _ (C.cyclesIsKernel (m + 1) (m + 2) (by simp)) G
  let e : kernel S.g ≅ G.obj (C.cycles (m + 1)) :=
    (kernelIsKernel S.g).conePointUniqueUpToIso hker
  have he : e.hom ≫ i = kernel.ι S.g :=
    (kernelIsKernel S.g).conePointUniqueUpToIso_hom_comp hker WalkingParallelPair.zero
  have hp : p ≫ i = S.f := by
    change G.map (C.toCycles m (m + 1)) ≫ G.map (C.iCycles (m + 1)) = G.map (C.d m (m + 1))
    rw [← G.map_comp, C.toCycles_i]
  have hmono : Mono i := mono_of_isLimit_fork hker
  have h : kernel.lift S.g S.f S.zero ≫ e.hom = (Iso.refl S.X₁).hom ≫ p := by
    apply (cancel_mono i).1
    rw [Category.assoc, he, kernel.lift_ι, Iso.refl_hom, Category.id_comp, hp]
  let q := cokernel.mapIso (kernel.lift S.g S.f S.zero) p (Iso.refl S.X₁) e h
  exact q.symm ≪≫ S.homologyIsoCokernelLift.symm ≪≫
    (K.homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp)).symm ≪≫
    (I.isoRightDerivedObj G (m + 1)).symm


variable {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → X.Opens)

/-- The ordered Čech complex with coefficients in modules over the base. -/
def linearCechFunctor : X.Modules ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  schemeModuleSectionFunctor f ⋙ IncreasingCech.complexFunctor U

instance linearCechFunctor_additive : (linearCechFunctor f U).Additive := by
  unfold linearCechFunctor
  infer_instance

omit [Finite ι] in
set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the base-linear Čech sequence follows from exactness on the intersections. -/
theorem linearCycleSequence_shortExact_cech {M : X.Modules} (I : InjectiveResolution M)
    (m : ℕ) (hV : ∀ p (x : IncreasingCech.Index ι p),
      IsZero (Hgroup X.ringCatSheaf (inter U x.val) (m + 1) M)) :
    ((resolutionCycleSequence I m).map (linearCechFunctor f U)).ShortExact := by
  change (((resolutionCycleSequence I m).map (schemeModuleSectionFunctor f)).map
    (IncreasingCech.complexFunctor U)).ShortExact
  apply IncreasingCech.shortExact_map_complexFunctor
  intro p x
  exact linearCycleSequence_shortExact_sections f I (inter U x.val) m (hV p x)

set_option backward.isDefEq.respectTransparency false in
/-- Base-linear Čech cohomology has the usual additive Čech cohomology upon forgetting scalars. -/
def linearCechHomologyForgetIso (M : X.Modules) (n : ℕ) :
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj (((linearCechFunctor f U).obj M).homology n) ≅
      (IncreasingCech.complex U M.presheaf).homology n := by
  let Q := (schemeModuleSectionFunctor f).obj M
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let e : Q ⋙ G ≅ M.presheaf := nativeSectionForgetIso f M
  exact (CechSupport.moduleToAddCommIncreasingCechHomologyIso U Q n).symm ≪≫
    HomologicalComplex.homologyMapIso ((IncreasingCech.complexFunctor U).mapIso e) n

set_option backward.isDefEq.respectTransparency false in
/-- Injective coefficients have vanishing positive base-linear Čech cohomology. -/
theorem linearCech_isZero_homology_injective (M : X.Modules) [Injective M] (q : ℕ) :
    IsZero (((linearCechFunctor f U).obj M).homology (q + 1)) := by
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  have hC : CechSurj U M.presheaf q :=
    (cechAcyclicInjectives_toSheaf.{u,u} X.ringCatSheaf) M inferInstance U q
  have hOrd : IsZero (((cechComplexFunctor U).obj M.presheaf).homology (q + 1)) :=
    (cechSurj_iff_isZero_homology U M.presheaf q).mp hC
  have hInc := hOrd.of_iso (CechSupport.addCommCoverCohomologyIso U M.presheaf (q + 1)).symm
  have hz := hInc.of_iso (linearCechHomologyForgetIso f U M (q + 1))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply G.map_injective
  rw [G.map_id, G.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp hz

/-- Sections over the union agree with degree-zero base-linear Čech cohomology. This is the
augmentation identification used in the connecting maps. -/
abbrev LinearCechDegreeZeroIso :=
  (linearCechFunctor f U ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{u} R)
    (ComplexShape.up ℕ) 0) ≅ schemeLinearSections f (⨆ i, U i)

set_option backward.isDefEq.respectTransparency false in
private def linearCyclesDerivedIso {M : X.Modules} (I : InjectiveResolution M)
    (ε : LinearCechDegreeZeroIso f U)
    (hLoc : ∀ (m p : ℕ) (x : IncreasingCech.Index ι p),
      IsZero (Hgroup X.ringCatSheaf (inter U x.val) (m + 1) M)) (m q : ℕ) :
    (((linearCechFunctor f U).obj (I.cocomplex.cycles m)).homology (q + 1)) ≅
      (((schemeLinearSections f (⨆ i, U i)).rightDerived (m + q + 1)).obj M) := by
  have hAcyc (m q : ℕ) :=
    @linearCech_isZero_homology_injective R _ X f ι _ _ U (I.cocomplex.X m) (I.injective m) q
  induction q generalizing m with
  | zero =>
    let S := (resolutionCycleSequence I m).map (linearCechFunctor f U)
    let hS : S.ShortExact := linearCycleSequence_shortExact_cech f U I m (hLoc m)
    let h01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
    let α := HomologicalComplex.homologyMap S.g 0
    let δ := hS.δ 0 1 h01
    have hαδ : α ≫ δ = 0 := hS.comp_δ 0 1 h01
    let g := cokernel.desc α δ hαδ
    have hmono : Mono g := (hS.homology_exact₃ 0 1 h01).mono_cokernelDesc
    have hδ : Epi δ := hS.epi_δ 0 1 h01 (hAcyc m 0)
    have hepi : Epi g := epi_of_epi_fac (cokernel.π_desc α δ hαδ)
    have hg : IsIso g := isIso_of_mono_of_epi g
    let γ := (schemeLinearSections f (⨆ i, U i)).map (I.cocomplex.toCycles m (m + 1))
    let e₂ := ε.app (I.cocomplex.X m)
    let e₃ := ε.app (I.cocomplex.cycles (m + 1))
    have hnat : γ ≫ e₃.inv = e₂.inv ≫ α := ε.inv.naturality (I.cocomplex.toCycles m (m + 1))
    exact (asIso g).symm ≪≫ (cokernel.mapIso γ α e₂.symm e₃.symm hnat).symm ≪≫
      linearResolutionSectionCokernelIso f I (⨆ i, U i) m
  | succ q ih =>
    let S := (resolutionCycleSequence I m).map (linearCechFunctor f U)
    let hS : S.ShortExact := linearCycleSequence_shortExact_cech f U I m (hLoc m)
    let δ := hS.δIso (q + 1) (q + 2) (by rfl) (hAcyc m q) (hAcyc m (q + 1))
    exact δ.symm ≪≫ ih (m + 1) ≪≫ eqToIso (by congr 2; omega)

set_option backward.isDefEq.respectTransparency false in
/-- For a finite family of affine intersections, the ordered Čech complex computes the
base-linear right-derived section modules in every degree. -/
def linearCechDerivedIso (M : X.Modules) [M.IsQuasicoherent]
    (ε : LinearCechDegreeZeroIso f U)
    (hInter : ∀ (p : ℕ) (x : IncreasingCech.Index ι p), IsAffineOpen (inter U x.val)) (q : ℕ) :
    (((linearCechFunctor f U).obj M).homology q) ≅
      (((schemeLinearSections f (⨆ i, U i)).rightDerived q).obj M) := by
  cases q with
  | zero =>
    exact ε.app M ≪≫ ((schemeLinearSections f (⨆ i, U i)).rightDerivedZeroIsoSelf.app M).symm
  | succ q =>
    let I : InjectiveResolution M := InjectiveResolution.of M
    let e : M ≅ I.cocomplex.cycles 0 := (isLimitKernelForkι I).conePointUniqueUpToIso
      (I.cocomplex.cyclesIsKernel 0 1 (by simp))
    have hLoc (m p : ℕ) (x : IncreasingCech.Index ι p) :=
      Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X M _ (hInter p x)
        (m + 1) (Nat.succ_pos m)
    exact HomologicalComplex.homologyMapIso ((linearCechFunctor f U).mapIso e) (q + 1) ≪≫
      (by simpa only [Nat.zero_add] using linearCyclesDerivedIso f U I ε hLoc 0 q)

end QtSelection.Geometry.Cohomology
