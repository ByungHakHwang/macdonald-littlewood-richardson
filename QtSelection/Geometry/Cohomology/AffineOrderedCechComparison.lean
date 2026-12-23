import QtSelection.Geometry.Cohomology.CechResolutionExact
import QtSelection.Geometry.Cohomology.IncreasingCechSections
import QtSelection.Geometry.Cohomology.AddCommCechComparison
import QtSelection.Geometry.Cohomology.AffineVanishing
import Mathlib.Algebra.Homology.HomologySequence

/-!
# Derived sections from ordered Čech cohomology

The long exact sequence of consecutive resolution cycles reduces Čech cohomology to a
cokernel of section maps. Affine vanishing and injective acyclicity give the comparison
for quasi-coherent modules on a finite cover by affine intersections.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open Stacks.Cohomology.Basis Stacks.Cohomology.BasisCycles

namespace QtSelection.Geometry.Cohomology

universe u v a w

variable {X : Type u} [TopologicalSpace X] {A : Type a} [Category.{w} A] [Abelian A]
  [EnoughInjectives A] {F : A} (I : InjectiveResolution F)
  (T : A ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
  [T.Additive] [PreservesFiniteLimits T]
  {ι : Type u} [LinearOrder ι] (U : ι → Opens X)

/-- The Čech complex of consecutive cycle objects and the intervening resolution term. -/
def orderedCycleSequence (m : ℕ) : ShortComplex (CochainComplex (AddCommGrpCat.{max u v}) ℕ) :=
  (resolutionCyclePresheafSequence I T m).map (IncreasingCech.complexFunctor U)

variable (hLoc : ∀ (m p : ℕ) (x : IncreasingCech.Index ι p),
  IsZero (Hobj T (inter U x.val) (m + 1) F))
variable (hAcyc : ∀ m q : ℕ,
  IsZero ((IncreasingCech.complex U (abPresheaf T (I.cocomplex.X m))).homology (q + 1)))

/-- In the first positive degree the connecting homomorphism identifies the Čech group with the
cokernel of the map on sections of consecutive resolution terms. -/
def orderedCycleOneIsoCokernel (m : ℕ) :
    (IncreasingCech.complex U (abPresheaf T (I.cocomplex.cycles m))).homology 1 ≅
      cokernel (C := AddCommGrpCat.{max u v})
        ((T.map (I.cocomplex.toCycles m (m + 1))).hom.app (op (⨆ i, U i))) := by
  let S := orderedCycleSequence I T U m
  let hS : S.ShortExact := resolutionCycleSequence_shortExact_orderedCech I T U m (hLoc m)
  let h01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let α := HomologicalComplex.homologyMap S.g 0
  let δ := hS.δ 0 1 h01
  have hαδ : α ≫ δ = 0 := hS.comp_δ 0 1 h01
  let g := cokernel.desc α δ hαδ
  have hmono : Mono g := (hS.homology_exact₃ 0 1 h01).mono_cokernelDesc
  have hδ : Epi δ := hS.epi_δ 0 1 h01 (hAcyc m 0)
  have hepi : Epi g := epi_of_epi_fac (cokernel.π_desc α δ hαδ)
  have hg : IsIso g := isIso_of_mono_of_epi g
  let e₂ := IncreasingCech.homologyZeroIsoSections U (T.obj (I.cocomplex.X m))
  let e₃ := IncreasingCech.homologyZeroIsoSections U (T.obj (I.cocomplex.cycles (m + 1)))
  let γ := (secFunctor T (⨆ i, U i)).map (I.cocomplex.toCycles m (m + 1))
  have hnat : e₂.inv ≫ α = γ ≫ e₃.inv := by
    exact IncreasingCech.homologyZeroIsoSections_inv_naturality U
      ((T.map (I.cocomplex.toCycles m (m + 1))).hom)
  exact (asIso g).symm ≪≫ (cokernel.mapIso γ α e₂.symm e₃.symm hnat.symm).symm

/-- Eliminate higher Čech degrees using the exact sequence of consecutive resolution cycles. -/
def orderedCycleShiftIso (m q : ℕ) :
    (IncreasingCech.complex U (abPresheaf T (I.cocomplex.cycles m))).homology (q + 2) ≅
      (IncreasingCech.complex U (abPresheaf T (I.cocomplex.cycles (m + 1)))).homology (q + 1) := by
  let S := orderedCycleSequence I T U m
  let hS : S.ShortExact := resolutionCycleSequence_shortExact_orderedCech I T U m (hLoc m)
  exact (hS.δIso (q + 1) (q + 2) (by rfl) (hAcyc m q) (hAcyc m (q + 1))).symm

/-- Shift the cycle index until the first Čech group becomes a cokernel of sections. -/
def orderedCyclesDerivedIso (m q : ℕ) :
    (IncreasingCech.complex U (abPresheaf T (I.cocomplex.cycles m))).homology (q + 1) ≅
      Hobj T (⨆ i, U i) (m + q + 1) F := by
  induction q generalizing m with
  | zero =>
    simpa only [Nat.add_zero] using
      orderedCycleOneIsoCokernel I T U hLoc hAcyc m ≪≫
        resolutionSectionCokernelIso I T (⨆ i, U i) m
  | succ q ih =>
    exact orderedCycleShiftIso I T U hLoc hAcyc m q ≪≫ ih (m + 1) ≪≫
      eqToIso (by congr 2; omega)

/-- An ordered Čech cover with acyclic intersections computes positive derived sections. -/
def orderedCechDerivedSuccIso (q : ℕ) :
    (IncreasingCech.complex U (abPresheaf T F)).homology (q + 1) ≅
      Hobj T (⨆ i, U i) (q + 1) F := by
  let e : F ≅ I.cocomplex.cycles 0 := (isLimitKernelForkι I).conePointUniqueUpToIso
    (I.cocomplex.cyclesIsKernel 0 1 (by simp))
  let E := T ⋙ sheafToPresheaf _ _ ⋙ IncreasingCech.complexFunctor U
  refine HomologicalComplex.homologyMapIso (E.mapIso e) (q + 1) ≪≫ ?_
  change (IncreasingCech.complex U (abPresheaf T (I.cocomplex.cycles 0))).homology (q + 1) ≅ _
  simpa only [Nat.zero_add] using orderedCyclesDerivedIso I T U hLoc hAcyc 0 q

/-- Degree-zero ordered Čech cohomology also computes degree-zero derived sections. -/
def orderedCechDerivedZeroIso :
    (IncreasingCech.complex U (abPresheaf T F)).homology 0 ≅ Hobj T (⨆ i, U i) 0 F :=
  IncreasingCech.homologyZeroIsoSections U (T.obj F) ≪≫
    ((secFunctor T (⨆ i, U i)).rightDerivedZeroIsoSelf.app F).symm

end QtSelection.Geometry.Cohomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open Stacks.Cohomology.Basis Stacks.Cohomology.BasisCycles

namespace QtSelection.Geometry.Cohomology

universe u

/-- Ordered Čech cohomology for a quasi-coherent module on a finite family of affine intersections
agrees with derived sections on the union. -/
def orderedCechHgroupIso {X : Scheme.{u}} {ι : Type u} [Finite ι] [LinearOrder ι]
    (F : X.Modules) [F.IsQuasicoherent] (U : ι → X.Opens)
    (hInter : ∀ (p : ℕ) (x : IncreasingCech.Index ι p), IsAffineOpen (inter U x.val)) (n : ℕ) :
    (IncreasingCech.complex U F.presheaf).homology n ≅ Hgroup X.ringCatSheaf (⨆ i, U i) n F := by
  letI : Abelian X.Modules := inferInstanceAs (Abelian (SheafOfModules X.ringCatSheaf))
  letI : EnoughInjectives X.Modules := inferInstanceAs (EnoughInjectives (SheafOfModules X.ringCatSheaf))
  let T : X.Modules ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf X.ringCatSheaf
  letI : T.Additive := inferInstanceAs (SheafOfModules.toSheaf X.ringCatSheaf).Additive
  letI : PreservesFiniteLimits T := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf))
  cases n with
  | zero => exact orderedCechDerivedZeroIso (A := X.Modules) (F := F) T U
  | succ n =>
    let I : InjectiveResolution F := InjectiveResolution.of F
    have hLoc (m p : ℕ) (x : IncreasingCech.Index ι p) :
        IsZero (Hobj T (inter U x.val) (m + 1) F) :=
      Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (hInter p x) _ (Nat.succ_pos m)
    have hAcyc (m q : ℕ) :
        IsZero ((IncreasingCech.complex U (abPresheaf T (I.cocomplex.X m))).homology (q + 1)) := by
      let P := abPresheaf T (I.cocomplex.X m)
      have hC : CechSurj U P q := by
        exact (cechAcyclicInjectives_toSheaf.{u,u} X.ringCatSheaf)
          (I.cocomplex.X m) (I.injective m) U q
      have hOrd : IsZero (((cechComplexFunctor U).obj P).homology (q + 1)) :=
        (cechSurj_iff_isZero_homology U P q).mp hC
      exact hOrd.of_iso (CechSupport.addCommCoverCohomologyIso U P (q + 1)).symm
    exact orderedCechDerivedSuccIso (A := X.Modules) I T U hLoc hAcyc n

end QtSelection.Geometry.Cohomology
