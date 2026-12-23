module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import QtSelection.Upstream.Stacks.Cohomology.CechBasisDegreeOne
public import QtSelection.Upstream.Stacks.Cohomology.InjectiveRestriction

/-!
# Mayer–Vietoris vanishing in the derived section model

The cohomology of the union of two opens vanishes in degree `m + 2` if their
individual cohomology vanishes in that degree and the intersection has
vanishing in degree `m + 1`. The argument uses the same injective resolution
over all three opens.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.Basis

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}}

local notation "T" => SheafOfModules.toSheaf X.ringCatSheaf
local notation "H" => Hgroup X.ringCatSheaf

set_option backward.isDefEq.respectTransparency false in
private theorem isZero_homology_succ_iff {C : CochainComplex AddCommGrpCat.{u} ℕ} (m : ℕ) :
    IsZero (C.homology (m + 1)) ↔ ∀ z : C.X (m + 1), C.d (m + 1) (m + 2) z = 0 →
      ∃ y : C.X m, C.d m (m + 1) y = z := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp)
      (by simp [CochainComplex.next]), ShortComplex.ab_exact_iff]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A positive cohomology group vanishes exactly when every section cocycle of a chosen
injective resolution is a section coboundary. -/
theorem isZero_hgroup_succ_iff (F : X.Modules) (I : InjectiveResolution F)
    (W : X.Opens) (m : ℕ) :
    IsZero (H W (m + 1) F) ↔
      ∀ z : (abPresheaf T (I.cocomplex.X (m + 1))).obj (op W),
        sec T (I.cocomplex.d (m + 1) (m + 2)) W z = 0 →
        ∃ y : (abPresheaf T (I.cocomplex.X m)).obj (op W),
          sec T (I.cocomplex.d m (m + 1)) W y = z := by
  let : (secF X.ringCatSheaf W).Additive := secFAdditive X.ringCatSheaf W
  let e := I.isoRightDerivedObj (secF X.ringCatSheaf W) (m + 1)
  refine ⟨fun h ↦ (isZero_homology_succ_iff m).mp (h.of_iso e.symm),
    fun h ↦ ((isZero_homology_succ_iff m).mpr h).of_iso e⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_section_glue_sup
    (P : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (A B : X.Opens)
    (a : P.obj.obj (op A)) (b : P.obj.obj (op B))
    (h : res P.obj (inf_le_left : A ⊓ B ≤ A) a =
      res P.obj (inf_le_right : A ⊓ B ≤ B) b) :
    ∃ s : P.obj.obj (op (A ⊔ B)),
      res P.obj (le_sup_left : A ≤ A ⊔ B) s = a ∧ res P.obj (le_sup_right : B ≤ A ⊔ B) s = b := by
  let V : Bool → X.Opens := fun i ↦ if i then A else B
  have hle : ∀ i, V i ≤ A ⊔ B := fun
    | true => le_sup_left
    | false => le_sup_right
  have hsup : A ⊔ B ≤ ⨆ i, V i :=
    sup_le (le_iSup_of_le true (by simp [V])) (le_iSup_of_le false (by simp [V]))
  let e (i : Bool) : P.obj.obj (op (V i)) :=
    match i with
    | true => a
    | false => b
  obtain ⟨s, hs⟩ := exists_res_eq_of_compatible P V hle hsup e (by
    intro i j Z h₁ h₂
    cases i <;> cases j
    · rfl
    · have hZ : Z ≤ A ⊓ B := le_inf h₂ h₁
      change res P.obj h₁ b = res P.obj h₂ a
      rw [← res_res _ hZ inf_le_right, ← res_res _ hZ inf_le_left, h]
    · have hZ : Z ≤ A ⊓ B := le_inf h₁ h₂
      change res P.obj h₁ a = res P.obj h₂ b
      rw [← res_res _ hZ inf_le_left, ← res_res _ hZ inf_le_right, h]
    · rfl)
  exact ⟨s, hs true, hs false⟩

set_option backward.isDefEq.respectTransparency false in
private theorem section_eq_of_sup
    (P : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (A B : X.Opens)
    (s t : P.obj.obj (op (A ⊔ B)))
    (hA : res P.obj (le_sup_left : A ≤ A ⊔ B) s = res P.obj (le_sup_left : A ≤ A ⊔ B) t)
    (hB : res P.obj (le_sup_right : B ≤ A ⊔ B) s = res P.obj (le_sup_right : B ≤ A ⊔ B) t) :
    s = t := by
  let V : Bool → X.Opens := fun i ↦ if i then A else B
  have hle : ∀ i, V i ≤ A ⊔ B := fun
    | true => le_sup_left
    | false => le_sup_right
  have hsup : A ⊔ B ≤ ⨆ i, V i :=
    sup_le (le_iSup_of_le true (by simp [V])) (le_iSup_of_le false (by simp [V]))
  exact eq_of_res_eq P V hle hsup s t fun
    | true => hA
    | false => hB

set_option backward.isDefEq.respectTransparency false in
/-- A degree-`m + 2` cohomology class on a union vanishes if the corresponding
groups on each member and the preceding group on their intersection vanish. -/
theorem isZero_hgroup_sup_succ_succ (F : X.Modules) (A B : X.Opens) (m : ℕ)
    (hA : IsZero (H A (m + 2) F)) (hB : IsZero (H B (m + 2) F))
    (hAB : IsZero (H (A ⊓ B) (m + 1) F)) : IsZero (H (A ⊔ B) (m + 2) F) := by
  let I := InjectiveResolution.of F
  let D := I.cocomplex
  let P (j : ℕ) := abPresheaf T (D.X j)
  let a0 : A ≤ A ⊔ B := le_sup_left
  let b0 : B ≤ A ⊔ B := le_sup_right
  let a1 : A ⊓ B ≤ A := inf_le_left
  let b1 : A ⊓ B ≤ B := inf_le_right
  apply (isZero_hgroup_succ_iff F I (A ⊔ B) (m + 1)).mpr
  intro z hz
  change sec T (D.d (m + 2) (m + 3)) (A ⊔ B) z = 0 at hz
  obtain ⟨a, ha⟩ := (isZero_hgroup_succ_iff F I A (m + 1)).mp hA (res (P (m + 2)) a0 z)
    (by rw [← res_sec, hz, res_zero])
  obtain ⟨b, hb⟩ := (isZero_hgroup_succ_iff F I B (m + 1)).mp hB (res (P (m + 2)) b0 z)
    (by rw [← res_sec, hz, res_zero])
  let q := res (P (m + 1)) a1 a - res (P (m + 1)) b1 b
  have hq : sec T (D.d (m + 1) (m + 2)) (A ⊓ B) q = 0 := by
    rw [show sec T (D.d (m + 1) (m + 2)) (A ⊓ B) q = _ from sec_sub _ _ _ _ _,
      ← res_sec, ← res_sec, ha, hb, res_res, res_res, sub_self]
  obtain ⟨c, hc⟩ := (isZero_hgroup_succ_iff F I (A ⊓ B) m).mp hAB q hq
  have hi : Injective (D.X m) := I.injective m
  obtain ⟨c', hc'⟩ := Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective
    X.ringCatSheaf (D.X m) a1 c
  let a' := a - sec T (D.d m (m + 1)) A c'
  have ha' : res (P (m + 1)) a1 a' = res (P (m + 1)) b1 b := by
    have hh : res (P m) a1 c' = c := hc'
    rw [show res (P (m + 1)) a1 a' = _ from res_sub _ _ _ _,
      res_sec, hh, hc]
    dsimp [q]
    abel
  have hda' : sec T (D.d (m + 1) (m + 2)) A a' = res (P (m + 2)) a0 z := by
    rw [show sec T (D.d (m + 1) (m + 2)) A a' = _ from sec_sub _ _ _ _ _,
      sec_sec, D.d_comp_d, sec_of_zero, sub_zero, ha]
  obtain ⟨s, hsA, hsB⟩ := exists_section_glue_sup ((T).obj (D.X (m + 1))) A B a' b ha'
  refine ⟨s, section_eq_of_sup ((T).obj (D.X (m + 2))) A B _ _ ?_ ?_⟩
  · exact (res_sec T (D.d (m + 1) (m + 2)) (A ⊔ B) a0 s).trans
      ((congrArg _ hsA).trans hda')
  · exact (res_sec T (D.d (m + 1) (m + 2)) (A ⊔ B) b0 s).trans
      ((congrArg _ hsB).trans hb)

end QtSelection.Geometry.Cohomology
