module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import QtSelection.Geometry.Cohomology.AffineVanishing
public import QtSelection.Geometry.Cohomology.MayerVietorisVanishing
public import QtSelection.Geometry.Cohomology.StructureUnitQuasicoherent

/-!
# Cohomological bound from a finite affine cover
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}}

private theorem isZero_hgroup_bot (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    IsZero (Hgroup X.ringCatSheaf (⊥ : X.Opens) n F) := by
  cases n with
  | zero =>
    let S := secF X.ringCatSheaf (⊥ : X.Opens)
    let E := SheafOfModules.evaluation X.ringCatSheaf (op (⊥ : X.Opens))
    let G := forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op (⊥ : X.Opens)))) AddCommGrpCat
    have _ : PreservesFiniteLimits S := by
      change PreservesFiniteLimits (E ⋙ G)
      infer_instance
    have hterm : IsTerminal
        (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj.obj (op (⊥ : X.Opens))) :=
      TopCat.Sheaf.isTerminalOfEmpty ((SheafOfModules.toSheaf X.ringCatSheaf).obj F)
    have hsec : IsZero (S.obj F) :=
      (isZero_zero AddCommGrpCat).of_iso ((isZero_zero AddCommGrpCat).isoIsTerminal hterm).symm
    change IsZero ((S.rightDerived 0).obj F)
    exact hsec.of_iso (S.rightDerivedZeroIsoSelf.app F)
  | succ k =>
    exact Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F ⊥ (isAffineOpen_bot X) (k + 1)
      (Nat.succ_pos k)

/-- For a finite cover by affine opens in a class closed under intersection,
higher section cohomology vanishes in degrees at least the size of the cover. -/
theorem isZero_hgroup_of_infClosed_affineCover (P : X.Opens → Prop)
    (hInf : ∀ V W, P V → P W → P (V ⊓ W)) (hAffine : ∀ V, P V → IsAffineOpen V)
    {t : ℕ} (U : Fin t → X.Opens) (hU : ∀ i, P (U i)) (W : X.Opens)
    (hcover : ⨆ i, U i = W) (F : X.Modules) [F.IsQuasicoherent]
    (n : ℕ) (hn : t ≤ n) : IsZero (Hgroup X.ringCatSheaf W n F) := by
  induction t using Nat.strong_induction_on generalizing W n with
  | h t ih =>
    match t with
    | 0 =>
      have hW : W = ⊥ := by simpa using hcover.symm
      rw [hW]
      exact isZero_hgroup_bot F n
    | 1 =>
      have hU0 : U 0 = W := by simpa using hcover
      rw [← hU0]
      exact Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (hAffine _ (hU 0)) n
        (by omega)
    | m + 2 =>
      let B := U 0
      let V : Fin (m + 1) → X.Opens := fun i ↦ U i.succ
      let A := ⨆ i, V i
      have hsplit : (⨆ i : Fin (m + 2), U i) = A ⊔ B := by
        refine le_antisymm (iSup_le fun i ↦ Fin.cases le_sup_right
          (fun j ↦ le_sup_of_le_left (le_iSup V j)) i) (sup_le ?_ ?_)
        · exact iSup_le fun i ↦ le_iSup_of_le i.succ (by simp [V])
        · exact le_iSup_of_le 0 (by simp [B])
      have hVP : ∀ i, P (V i) := fun i ↦ hU i.succ
      have hBP : P B := hU 0
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hA := ih (m + 1) (by omega) V hVP A rfl (k + 2) (by omega)
      have hAB := ih (m + 1) (by omega) (fun i ↦ V i ⊓ B)
        (fun i ↦ hInf _ _ (hVP i) hBP) (A ⊓ B) (iSup_inf_eq V B).symm (k + 1) (by omega)
      have hB := Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F B
        (hAffine _ hBP) (k + 2) (by omega)
      rw [hcover.symm.trans hsplit]
      exact isZero_hgroup_sup_succ_succ F A B k hA hB hAB

/-- The structure sheaf has no positive section cohomology on an affine open. -/
theorem isZero_structureHgroup_of_isAffineOpen (U : X.Opens) (hU : IsAffineOpen U)
    (n : ℕ) (hn : 0 < n) :
    IsZero (Hgroup X.ringCatSheaf U n (SheafOfModules.unit X.ringCatSheaf)) := by
  let := structureUnit_isQuasicoherent X
  exact Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X _ U hU n hn

end QtSelection.Geometry.Cohomology
