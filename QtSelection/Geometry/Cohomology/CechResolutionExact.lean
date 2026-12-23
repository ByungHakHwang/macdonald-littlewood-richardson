import QtSelection.Geometry.Cohomology.IncreasingCechFunctor
import QtSelection.Upstream.Stacks.Cohomology.CechBasisVanishing

/-!
# Section exactness for consecutive cycles of an injective resolution

Where a derived section group vanishes, the corresponding cycle sequence
is short exact on sections. Exact products give short exactness on the
ordered Čech complex when this vanishing holds on every intersection.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open Stacks.Cohomology.Basis Stacks.Cohomology.BasisCycles

namespace QtSelection.Geometry.Cohomology

universe u v a w

variable {X : Type u} [TopologicalSpace X] {A : Type a} [Category.{w} A] [Abelian A]
  {F : A} (I : InjectiveResolution F)

/-- Consecutive cycle objects with their intervening term of the resolution. -/
def resolutionCycleSequence (m : ℕ) : ShortComplex A :=
  ShortComplex.mk (I.cocomplex.iCycles m) (I.cocomplex.toCycles m (m + 1)) (by
    apply (cancel_mono (I.cocomplex.iCycles (m + 1))).1
    rw [Category.assoc, HomologicalComplex.toCycles_i, HomologicalComplex.iCycles_d, zero_comp])

variable [EnoughInjectives A]
  (T : A ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
  [T.Additive] [PreservesFiniteLimits T]

/-- Vanishing of the next derived section group gives a short exact sequence of sections. -/
theorem resolutionCycleSequence_shortExact_sections (V : Opens X) (m : ℕ)
    (hV : IsZero (Hobj T V (m + 1) F)) :
    ((resolutionCycleSequence I m).map (secFunctor T V)).ShortExact := by
  let C := I.cocomplex
  let S := (resolutionCycleSequence I m).map (secFunctor T V)
  have hker (i : ℕ) := C.cyclesIsKernel i (i + 1) (by simp)
  have hmono (i : ℕ) : Function.Injective (sec T (C.iCycles i) V) :=
    injective_sec_of_isLimit T (C.iCycles i) (C.iCycles_d i (i + 1)) (hker i) V
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · apply S.ab_exact_iff.mpr
    intro z hz
    change ToType ((abPresheaf T (C.X m)).obj (op V)) at z
    change sec T (C.toCycles m (m + 1)) V z = 0 at hz
    have hclosed : sec T (C.d m (m + 1)) V z = 0 := by
      rw [← C.toCycles_i m (m + 1), ← sec_sec, hz]
      exact map_zero _
    exact exists_sec_eq_of_isLimit T (C.iCycles m) (C.iCycles_d m (m + 1)) (hker m) V z hclosed
  · exact (AddCommGrpCat.mono_iff_injective _).2 (hmono m)
  · apply (AddCommGrpCat.epi_iff_surjective _).2
    intro z
    change ToType ((abPresheaf T (C.cycles (m + 1))).obj (op V)) at z
    change ∃ y, sec T (C.toCycles m (m + 1)) V y = z
    have hclosed : sec T (C.d (m + 1) (m + 2)) V (sec T (C.iCycles (m + 1)) V z) = 0 := by
      rw [sec_sec, C.iCycles_d, sec_of_zero]
    obtain ⟨y, hy⟩ := exists_sec_eq_d_of_isZero T I V m hV _ hclosed
    refine ⟨y, hmono (m + 1) ?_⟩
    rw [sec_sec, C.toCycles_i, hy]

/-- The section presheaves of consecutive cycles and the intervening resolution term. -/
def resolutionCyclePresheafSequence (m : ℕ) : ShortComplex
    ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{max u v}) :=
  (resolutionCycleSequence I m).map (T ⋙ sheafToPresheaf _ _)

/-- The ordered Čech sequence for consecutive cycles is short exact when the next derived
section group vanishes on all intersections of the ordered cover. -/
theorem resolutionCycleSequence_shortExact_orderedCech
    {ι : Type u} [Preorder ι] (U : ι → Opens X) (m : ℕ)
    (hV : ∀ (p : ℕ) (x : IncreasingCech.Index ι p), IsZero (Hobj T (inter U x.val) (m + 1) F)) :
    ((resolutionCyclePresheafSequence I T m).map (IncreasingCech.complexFunctor U)).ShortExact := by
  let : AB4StarOfSize.{u} AddCommGrpCat.{max u v} := AB4StarOfSize_shrink.{u, v} _
  apply IncreasingCech.shortExact_map_complexFunctor
  intro p x
  exact resolutionCycleSequence_shortExact_sections I T (inter U x.val) m (hV p x)

end QtSelection.Geometry.Cohomology

/-!
# A cokernel presentation of derived section groups

The derived section group is the cokernel of the previous resolution term's
map to the sections of the next cycle object.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.Basis

namespace QtSelection.Geometry.Cohomology

universe u v a w

variable {X : Type u} [TopologicalSpace X] {A : Type a} [Category.{w} A] [Abelian A]
  [EnoughInjectives A] {F : A} (I : InjectiveResolution F)
  (T : A ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
  [T.Additive] [PreservesFiniteLimits T]

/-- Taking the cokernel of the section map to the next resolution cycles computes the
positive derived section group. -/
def resolutionSectionCokernelIso (V : Opens X) (m : ℕ) :
    cokernel (C := AddCommGrpCat.{max u v})
      ((T.map (I.cocomplex.toCycles m (m + 1))).hom.app (op V)) ≅ Hobj T V (m + 1) F := by
  let C := I.cocomplex
  let G := secFunctor T V
  let K := secComplex T I V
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

end QtSelection.Geometry.Cohomology
