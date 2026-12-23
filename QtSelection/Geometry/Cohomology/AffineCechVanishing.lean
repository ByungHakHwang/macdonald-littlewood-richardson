module

public import QtSelection.Geometry.Cohomology.AffineVanishing
public import QtSelection.Geometry.Cohomology.MayerVietorisVanishing

/-!
# Higher cohomology from affine Čech covers

The comparison through degree `p + 1` needs Čech vanishing only through
that degree. Dimension shifting consumes one Čech degree per step.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex Stacks.Cohomology.Basis
open Stacks.RingTheory.CechAcyclicity

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- An affine cover with affine finite intersections detects higher derived
section vanishing from Čech vanishing in the relevant range. -/
theorem isZero_hgroup_succ_of_affineCover_cechVanishing (F : X.Modules) [F.IsQuasicoherent]
    (W : OpenCover X) (p : ℕ) (hAffine : ∀ i, IsAffineOpen (W.obj i))
    (hInter : ∀ (k : ℕ) (y : Fin (k + 1) → W.ι), IsAffineOpen (inter W.obj y))
    (hCech : ∀ q ≤ p, IsZero (((cechComplexFunctor W.obj).obj F.presheaf).homology (q + 1))) :
    IsZero (Hgroup X.ringCatSheaf W.carrier (p + 1) F) := by
  let I := InjectiveResolution.of F
  let T := SheafOfModules.toSheaf X.ringCatSheaf
  have hker (m q : ℕ) (hmq : m + q ≤ p) :
      Stacks.Cohomology.BasisCycles.CechSurjKer T W.obj (I.cocomplex.d m (m + 1)) q := by
    induction m generalizing q with
    | zero =>
      apply Stacks.Cohomology.BasisCycles.cechSurjKer_of_cechSurj T W.obj (resolutionι I)
        (resolutionι_comp_d I) (isLimitKernelForkι I) q
      exact (Stacks.Cohomology.BasisCycles.cechSurj_iff_isZero_homology W.obj F.presheaf q).2
        (hCech q (by simpa using hmq))
    | succ m ih =>
      apply Stacks.Cohomology.BasisCycles.cechSurjKer_succ T W.obj
        (Stacks.Cohomology.BasisCycles.cechAcyclicInjectives_toSheaf X.ringCatSheaf) I m q
      · intro k y
        exact Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (hInter k y)
          (m + 1) (Nat.succ_pos m)
      · exact ih (q + 1) (by omega)
  have hCyc : IsZero (((cechComplexFunctor W.obj).obj
      (abPresheaf T (I.cocomplex.cycles p))).homology 1) := by
    apply (Stacks.Cohomology.BasisCycles.cechSurj_iff_isZero_homology
      W.obj (abPresheaf T (I.cocomplex.cycles p)) 0).1
    exact Stacks.Cohomology.BasisCycles.cechSurj_of_cechSurjKer T W.obj
      (I.cocomplex.iCycles p) (I.cocomplex.iCycles_d p (p + 1))
      (I.cocomplex.cyclesIsKernel p (p + 1) (by simp)) 0 (hker p 0 (by simp))
  apply (isZero_hgroup_succ_iff F I W.carrier p).mpr
  intro z hz
  have hloc (i : W.ι) : IsZero (Hgroup X.ringCatSheaf (W.obj i) (p + 1) F) :=
    Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (hAffine i) _ (Nat.succ_pos p)
  have hprim (i : W.ι) := (isZero_hgroup_succ_iff F I (W.obj i) p).mp (hloc i)
    (res (abPresheaf T (I.cocomplex.X (p + 1))) (W.obj_le i) z) (by
      rw [← res_sec, hz, res_zero])
  choose v hv using hprim
  exact exists_sec_eq_of_cech_isZero T (I.cocomplex.iCycles p)
    (I.cocomplex.iCycles_d p (p + 1)) (I.cocomplex.cyclesIsKernel p (p + 1) (by simp))
    W hCyc z v hv

set_option backward.isDefEq.respectTransparency false in
/-- Exactness of the algebraic principal Čech complex through `p + 1`
gives vanishing of actual derived sections in degree `p + 1`. -/
theorem isZero_hgroup_succ_of_principalCechExact (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (g : Fin n → Γ(X, U)) (p : ℕ)
    (h : ∀ q ≤ p, ∀ s : CechTerm Γ(F, U) g 1 (q + 1),
      cechD Γ(F, U) g 1 (q + 1) s = 0 →
      ∃ b : CechTerm Γ(F, U) g 1 q, cechD Γ(F, U) g 1 q b = s) :
    IsZero (Hgroup X.ringCatSheaf (⨆ i, X.basicOpen (g i)) (p + 1) F) := by
  let W : OpenCover X := {
    ι := ULift.{u} (Fin n)
    carrier := ⨆ i, X.basicOpen (g i)
    obj := fun i ↦ X.basicOpen (g i.down)
    iSup_eq := by rw [iSup_ulift]
  }
  refine isZero_hgroup_succ_of_affineCover_cechVanishing F W p (fun i ↦ hU.basicOpen _) ?_ ?_
  · intro k y
    change IsAffineOpen (inter (fun i : ULift.{u} (Fin n) ↦ X.basicOpen (g i.down)) y)
    rw [show inter (fun i : ULift.{u} (Fin n) ↦ X.basicOpen (g i.down)) y =
      inter (fun i ↦ X.basicOpen (g i)) (fun j ↦ (y j).down) by
        simp only [inter_eq_iInf], inter_eq_basicOpen]
    exact hU.basicOpen _
  · intro q hqp
    have hCech := (exactAt_cechComplex_of_localizationExact F hU g q (h q hqp)).isZero_homology
    apply (Stacks.Cohomology.BasisCycles.cechSurj_iff_isZero_homology W.obj F.presheaf q).1
    apply Stacks.Cohomology.Cech.cechSurj_ulift (fun i ↦ X.basicOpen (g i)) F.presheaf q
    exact (Stacks.Cohomology.BasisCycles.cechSurj_iff_isZero_homology
      (fun i ↦ X.basicOpen (g i)) F.presheaf q).2 hCech

end QtSelection.Geometry.Cohomology
