module

public import QtSelection.Geometry.Cohomology.AffineCechVanishing

/-!
# Čech exactness from derived-section vanishing

For an affine cover with affine finite intersections, a single vanishing
derived-section group implies Čech exactness in the same positive degree.
The argument shifts the Čech degree down along an injective resolution.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.CategoryTheory.CechComplex
open Stacks.Cohomology.Basis Stacks.Cohomology.BasisCycles

namespace QtSelection.Geometry.Cohomology

universe u u₂ v v₂

section Sections

variable {X : Type u} [TopologicalSpace X] (W : OpenCover X)
  (P : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})

private theorem exists_glue_cech_zero (c : Cochain W.obj P.obj 0) (hc : dd W.obj P.obj c = 0) :
    ∃ z : ToType (P.obj.obj (op W.carrier)), ∀ i : W.ι,
      res P.obj (leOfHom (interπ W.obj (fun _ : Fin 1 ↦ i) 0) |>.trans (W.obj_le i)) z =
        comp W.obj P.obj c (fun _ : Fin 1 ↦ i) := by
  have hVle (i : W.ι) : inter W.obj (fun _ : Fin 1 ↦ i) ≤ W.carrier :=
    (leOfHom (interπ W.obj (fun _ : Fin 1 ↦ i) 0)).trans (W.obj_le i)
  have hVsup : W.carrier ≤ ⨆ i, inter W.obj (fun _ : Fin 1 ↦ i) := by
    rw [← W.iSup_eq]
    exact le_of_eq (iSup_congr (fun i ↦ inter_eq_single W.obj (fun _ ↦ i))).symm
  refine exists_res_eq_of_compatible P _ hVle hVsup _ ?_
  intro i j U hi hj
  let y : Fin 2 → W.ι := fun k ↦ if k = 0 then i else j
  have hUy : U ≤ inter W.obj y := by
    rw [inter_eq_inf]
    exact le_inf (hi.trans (leOfHom (interπ W.obj (fun _ : Fin 1 ↦ i) 0)))
      (hj.trans (leOfHom (interπ W.obj (fun _ : Fin 1 ↦ j) 0)))
  have h₀ : inter W.obj y ≤ inter W.obj (fun _ : Fin 1 ↦ i) :=
    leOfHom (interMap W.obj y (fun _ ↦ 0))
  have h₁ : inter W.obj y ≤ inter W.obj (fun _ : Fin 1 ↦ j) :=
    leOfHom (interMap W.obj y (fun _ ↦ 1))
  have hy : res P.obj h₁ (comp W.obj P.obj c (fun _ ↦ j)) -
      res P.obj h₀ (comp W.obj P.obj c (fun _ ↦ i)) = 0 := by
    have h := congrArg (fun a ↦ comp W.obj P.obj a y) hc
    rwa [Stacks.Cohomology.BasisCycles.comp_zero, comp, dd, ← ConcreteCategory.comp_apply, d_zero_comp_π] at h
  rw [← res_res _ hUy h₀, ← res_res _ hUy h₁, sub_eq_zero.mp hy]

end Sections

section Resolution

variable {X : Type u} [TopologicalSpace X]
  {𝒜 : Type u₂} [Category.{v₂} 𝒜] [Abelian 𝒜] [EnoughInjectives 𝒜]
  (T : 𝒜 ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max u v})
  [T.Additive] (W : OpenCover X) {F : 𝒜} (I : InjectiveResolution F)

private theorem cechSurjKer_zero_of_hobjVanishing (hacyc : CechAcyclicInjectives T) (m : ℕ)
    (hV : IsZero (Hobj T W.carrier (m + 1) F)) :
    CechSurjKer T W.obj (I.cocomplex.d m (m + 1)) 0 := by
  let d := I.cocomplex.d m (m + 1)
  let d' := I.cocomplex.d (m + 1) (m + 2)
  intro c hck hc
  obtain ⟨b, hb⟩ := hacyc (I.cocomplex.X m) (I.injective m) W.obj 0 c hc
  let b' := secCochain T W.obj d b
  have hb' : dd W.obj (abPresheaf T (I.cocomplex.X (m + 1))) b' = 0 := by
    rw [show b' = secCochain T W.obj d b from rfl, dd_secCochain, hb]
    exact secCochain_eq_zero T W.obj d c hck
  let V (i : W.ι) : Opens X := inter W.obj (fun _ : Fin 1 ↦ i)
  have hVle (i : W.ι) : V i ≤ W.carrier :=
    (leOfHom (interπ W.obj (fun _ : Fin 1 ↦ i) 0)).trans (W.obj_le i)
  have hVsup : W.carrier ≤ ⨆ i, V i := by
    rw [← W.iSup_eq]
    exact le_of_eq (iSup_congr (fun i ↦ inter_eq_single W.obj (fun _ ↦ i))).symm
  obtain ⟨z, hz⟩ := exists_glue_cech_zero W (T.obj (I.cocomplex.X (m + 1))) b' hb'
  have hzk : sec T d' W.carrier z = 0 := by
    apply eq_of_res_eq (T.obj (I.cocomplex.X (m + 2))) V hVle hVsup
    intro i
    rw [res_sec, hz i, comp_secCochain, sec_sec, show d ≫ d' = 0 from I.cocomplex.d_comp_d ..,
      sec_of_zero, res_zero]
  obtain ⟨a, ha⟩ := exists_sec_eq_d_of_isZero T I W.carrier m hV z hzk
  let a₀ : Cochain W.obj (abPresheaf T (I.cocomplex.X m)) 0 :=
    mk W.obj _ fun x ↦ res (abPresheaf T (I.cocomplex.X m))
      ((leOfHom (interπ W.obj x 0)).trans (W.obj_le (x 0))) a
  have ha₀ : dd W.obj (abPresheaf T (I.cocomplex.X m)) a₀ = 0 := by
    apply cochain_ext W.obj (abPresheaf T (I.cocomplex.X m))
    intro x
    rw [Stacks.Cohomology.BasisCycles.comp_zero, comp, dd, ← ConcreteCategory.comp_apply, d_zero_comp_π]
    change res _ (leOfHom (interMap W.obj x fun _ ↦ 1))
        (comp W.obj _ a₀ (fun _ ↦ x 1)) -
      res _ (leOfHom (interMap W.obj x fun _ ↦ 0))
        (comp W.obj _ a₀ (fun _ ↦ x 0)) = 0
    rw [show a₀ = mk W.obj _ _ from rfl, comp_mk, comp_mk, res_res, res_res, sub_self]
  refine ⟨b - a₀, ?_, by rw [dd_sub, hb, ha₀, sub_zero]⟩
  intro y
  have hconst : y = fun _ ↦ y 0 := funext fun j ↦ congrArg y (Fin.eq_zero j)
  generalize h : y 0 = i at hconst
  rw [hconst, comp_sub, sec_sub]
  change sec T d (V i) (comp W.obj _ b (fun _ ↦ i)) -
    sec T d (V i) (comp W.obj _ a₀ (fun _ ↦ i)) = 0
  rw [← comp_secCochain, ← hz i, show a₀ = mk W.obj _ _ from rfl, comp_mk,
    ← res_sec, ha, sub_self]

private theorem cechSurjKer_of_succ (hacyc : CechAcyclicInjectives T) (m q : ℕ)
    (hH : ∀ (k : ℕ) (y : Fin (k + 1) → W.ι), IsZero (Hobj T (inter W.obj y) (m + 1) F))
    (hNext : CechSurjKer T W.obj (I.cocomplex.d (m + 1) (m + 2)) q) :
    CechSurjKer T W.obj (I.cocomplex.d m (m + 1)) (q + 1) := by
  let d := I.cocomplex.d m (m + 1)
  let d' := I.cocomplex.d (m + 1) (m + 2)
  intro c hck hc
  obtain ⟨b, hb⟩ := hacyc (I.cocomplex.X m) (I.injective m) W.obj (q + 1) c hc
  let b' := secCochain T W.obj d b
  have hb' : dd W.obj (abPresheaf T (I.cocomplex.X (m + 1))) b' = 0 := by
    rw [show b' = secCochain T W.obj d b from rfl, dd_secCochain, hb]
    exact secCochain_eq_zero T W.obj d c hck
  obtain ⟨a, hak, ha⟩ := hNext b' (fun y ↦ by
    rw [comp_secCochain, sec_sec, show d ≫ d' = 0 from I.cocomplex.d_comp_d .., sec_of_zero]) hb'
  choose e he using fun y : Fin (q + 1) → W.ι ↦
    exists_sec_eq_d_of_isZero T I (inter W.obj y) m (hH _ y) _ (hak y)
  let e₀ : Cochain W.obj (abPresheaf T (I.cocomplex.X m)) q := mk W.obj _ e
  have he₀ : secCochain T W.obj d e₀ = a := by
    exact cochain_ext W.obj (abPresheaf T (I.cocomplex.X (m + 1))) _ _
      (fun y ↦ by rw [comp_secCochain, show e₀ = mk W.obj _ e from rfl, comp_mk, he])
  refine ⟨b - dd W.obj _ e₀, ?_, by rw [dd_sub, hb, dd_dd, sub_zero]⟩
  intro y
  have hzero : secCochain T W.obj d (b - dd W.obj _ e₀) = 0 := by
    rw [secCochain_sub, ← dd_secCochain, he₀, ha, sub_self]
  exact (by rw [← comp_secCochain, hzero, Stacks.Cohomology.BasisCycles.comp_zero])

variable [PreservesFiniteLimits T]

include I in
/-- Derived-section vanishing in degree `p+1`, together with positive
vanishing through degree `p` on the intersections, gives Čech vanishing in
degree `p+1` for the cover. -/
theorem isZero_cechHomology_succ_of_hobjVanishing (hacyc : CechAcyclicInjectives T) (p : ℕ)
    (hV : IsZero (Hobj T W.carrier (p + 1) F))
    (hH : ∀ j, 0 < j → j ≤ p → ∀ (k : ℕ) (y : Fin (k + 1) → W.ι),
      IsZero (Hobj T (inter W.obj y) j F)) :
    IsZero (((cechComplexFunctor W.obj).obj (abPresheaf T F)).homology (p + 1)) := by
  apply (cechSurj_iff_isZero_homology W.obj (abPresheaf T F) p).1
  apply cechSurj_of_cechSurjKer T W.obj (resolutionι I) (resolutionι_comp_d I)
    (isLimitKernelForkι I)
  have hc (q m : ℕ) (hmq : m + q = p) :
      CechSurjKer T W.obj (I.cocomplex.d m (m + 1)) q := by
    induction q generalizing m with
    | zero =>
      exact cechSurjKer_zero_of_hobjVanishing T W I hacyc m (by
        rw [Nat.add_zero] at hmq
        subst p
        exact hV)
    | succ q ih =>
      exact cechSurjKer_of_succ T W I hacyc m q
        (hH (m + 1) (Nat.succ_pos m) (by omega)) (ih (m + 1) (by omega))
  exact hc p 0 (by simp)

end Resolution

variable {X : Scheme.{u}}

/-- On an affine cover with affine intersections, derived-section
vanishing in degree `p+1` implies Čech vanishing in that degree. -/
theorem isZero_cechHomology_succ_of_affineCover_hgroupVanishing
    (F : X.Modules) [F.IsQuasicoherent] (W : OpenCover X) (p : ℕ)
    (hInter : ∀ (k : ℕ) (y : Fin (k + 1) → W.ι), IsAffineOpen (inter W.obj y))
    (hV : IsZero (Hgroup X.ringCatSheaf W.carrier (p + 1) F)) :
    IsZero (((cechComplexFunctor W.obj).obj F.presheaf).homology (p + 1)) :=
  isZero_cechHomology_succ_of_hobjVanishing (SheafOfModules.toSheaf X.ringCatSheaf) W
    (InjectiveResolution.of F) (cechAcyclicInjectives_toSheaf X.ringCatSheaf) p hV
    (fun j hj _ k y ↦
      Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X F _ (hInter k y) j hj)

end QtSelection.Geometry.Cohomology
