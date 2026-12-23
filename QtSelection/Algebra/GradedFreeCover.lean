module

public import QtSelection.Algebra.HomogeneousModuleGenerators
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite shifted free covers of graded modules

A tuple in degree `d` has its `i`th coefficient in degree `d - shift i`
when `shift i ≤ d`, and has zero `i`th coefficient otherwise.
-/

public section

noncomputable section

open DirectSum

namespace QtSelection.Algebra

section Grading

variable {R ι : Type*} [CommRing R]
variable (ringGrade : ℕ → AddSubmonoid R) (shift : ι → ℕ)

/-- The standard grading on the free module whose `i`th vector has degree `shift i`. -/
@[expose]
def shiftedFreeGrade (d : ℕ) : AddSubmonoid (ι → R) :=
  AddSubmonoid.pi Set.univ fun i ↦ if shift i ≤ d then ringGrade (d - shift i) else ⊥

@[simp]
theorem mem_shiftedFreeGrade {d : ℕ} {x : ι → R} :
    x ∈ shiftedFreeGrade ringGrade shift d ↔
      ∀ i, x i ∈ (if shift i ≤ d then ringGrade (d - shift i) else ⊥) := by
  simp [shiftedFreeGrade, AddSubmonoid.mem_pi]

theorem single_mem_shiftedFreeGrade [DecidableEq ι] {d : ℕ} (i : ι) {a : R}
    (ha : a ∈ if shift i ≤ d then ringGrade (d - shift i) else ⊥) :
    Pi.single i a ∈ shiftedFreeGrade ringGrade shift d := by
  rw [mem_shiftedFreeGrade]
  intro j
  by_cases hij : i = j
  · subst j
    simpa only [Pi.single_eq_same] using ha
  · rw [Pi.single_eq_of_ne (Ne.symm hij)]
    exact zero_mem _

instance shiftedFreeGrade_gradedSMul [SetLike.GradedMonoid ringGrade] :
    SetLike.GradedSMul ringGrade (shiftedFreeGrade ringGrade shift) where
  smul_mem {i j r x} hr hx := by
    rw [mem_shiftedFreeGrade] at hx ⊢
    intro b
    by_cases h : shift b ≤ j
    · have h' : shift b ≤ i + j := by omega
      have hb := hx b
      rw [ite_eq_left h] at hb
      change r * x b ∈ if shift b ≤ i + j then ringGrade (i + j - shift b) else ⊥
      rw [ite_eq_left h', show i + j - shift b = i + (j - shift b) by omega]
      exact SetLike.mul_mem_graded hr hb
    · have hz : x b = 0 := by simpa only [ite_eq_right h, AddSubmonoid.mem_bot] using hx b
      change r * x b ∈ _
      rw [hz, mul_zero]
      exact zero_mem _

section Coordinates

variable [DecidableEq ι]

private def shiftedFreeCoordinatePiece (i : ι) (d : ℕ) :
    ringGrade d →+ shiftedFreeGrade ringGrade shift (d + shift i) where
  toFun a := ⟨Pi.single i a, single_mem_shiftedFreeGrade ringGrade shift i (by
    have h : shift i ≤ d + shift i := by omega
    simpa only [ite_eq_left h, Nat.add_sub_cancel_right] using a.property)⟩
  map_zero' := Subtype.ext (Pi.single_zero i)
  map_add' a b := by
    apply Subtype.ext
    exact Pi.single_add (f := fun _ : ι ↦ R) i (a : R) (b : R)

variable [Decomposition ringGrade]

private def decomposeShiftedCoordinate (i : ι) : R →+ ⨁ d, shiftedFreeGrade ringGrade shift d :=
  (DirectSum.toAddMonoid fun d ↦
    (DirectSum.of (fun d ↦ ↥(shiftedFreeGrade ringGrade shift d)) (d + shift i)).comp
      (shiftedFreeCoordinatePiece ringGrade shift i d)).comp (decomposeAddEquiv ringGrade).toAddMonoidHom

private theorem decomposeShiftedCoordinate_eq_of (i : ι) {d j : ℕ} (hj : d + shift i = j)
    (a : ringGrade d) (h : Pi.single i (a : R) ∈ shiftedFreeGrade ringGrade shift j) :
    decomposeShiftedCoordinate ringGrade shift i a =
      DirectSum.of (fun d ↦ ↥(shiftedFreeGrade ringGrade shift d)) j ⟨Pi.single i (a : R), h⟩ := by
  subst j
  simp only [decomposeShiftedCoordinate, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    decomposeAddEquiv_apply, decompose_coe, DirectSum.toAddMonoid_of]
  rfl

private theorem coe_decomposeShiftedCoordinate (i : ι) (a : R) :
    DirectSum.coeAddMonoidHom (shiftedFreeGrade ringGrade shift)
      (decomposeShiftedCoordinate ringGrade shift i a) = Pi.single i a := by
  induction a using DirectSum.Decomposition.inductionOn ringGrade with
  | zero => simp
  | homogeneous a =>
    rw [decomposeShiftedCoordinate_eq_of ringGrade shift i rfl a
      ((shiftedFreeCoordinatePiece ringGrade shift i _ : _ →+ _) a).property,
      DirectSum.coeAddMonoidHom_of]
  | add a b ha hb => simp [map_add, ha, hb, Pi.single_add]

omit [Decomposition ringGrade] in
private theorem single_mem_shiftedFreeGrade_of_mem {d : ℕ} {x : ι → R}
    (hx : x ∈ shiftedFreeGrade ringGrade shift d) (i : ι) :
    Pi.single i (x i) ∈ shiftedFreeGrade ringGrade shift d :=
  single_mem_shiftedFreeGrade ringGrade shift i ((mem_shiftedFreeGrade ringGrade shift).mp hx i)

private theorem decomposeShiftedCoordinate_shiftedFreeGrade {d : ℕ}
    (x : shiftedFreeGrade ringGrade shift d) (i : ι) :
    decomposeShiftedCoordinate ringGrade shift i ((x : ι → R) i) =
      DirectSum.of (fun d ↦ ↥(shiftedFreeGrade ringGrade shift d)) d
        ⟨Pi.single i ((x : ι → R) i), single_mem_shiftedFreeGrade_of_mem ringGrade shift x.property i⟩ := by
  by_cases h : shift i ≤ d
  · let a : ringGrade (d - shift i) :=
      ⟨(x : ι → R) i, by simpa only [ite_eq_left h] using (mem_shiftedFreeGrade ringGrade shift).mp x.property i⟩
    exact decomposeShiftedCoordinate_eq_of ringGrade shift i (Nat.sub_add_cancel h) a _
  · have hx : (x : ι → R) i = 0 := by
      simpa only [ite_eq_right h, AddSubmonoid.mem_bot] using (mem_shiftedFreeGrade ringGrade shift).mp x.property i
    have hz :
        (⟨Pi.single i ((x : ι → R) i), single_mem_shiftedFreeGrade_of_mem ringGrade shift x.property i⟩ :
          shiftedFreeGrade ringGrade shift d) = 0 := by
      apply Subtype.ext
      exact (congrArg (Pi.single (M := fun _ : ι ↦ R) i) hx).trans (Pi.single_zero i)
    rw [hz, map_zero, hx, map_zero]

variable [Fintype ι]

private def shiftedFreeDecompose : (ι → R) →+ ⨁ d, shiftedFreeGrade ringGrade shift d :=
  ∑ i, (decomposeShiftedCoordinate ringGrade shift i).comp (Pi.evalAddMonoidHom (fun _ : ι ↦ R) i)

private theorem shiftedFreeDecompose_apply (x : ι → R) :
    shiftedFreeDecompose ringGrade shift x = ∑ i, decomposeShiftedCoordinate ringGrade shift i (x i) := by
  simp [shiftedFreeDecompose]

end Coordinates

variable [Decomposition ringGrade] [Fintype ι]

/-- Decomposing the coefficients and adding their respective shifts gives
the direct sum decomposition of the graded free module. -/
@[no_expose]
instance shiftedFreeGrade_decomposition :
    Decomposition (shiftedFreeGrade ringGrade shift) := by
  classical
  refine Decomposition.ofAddHom _ (shiftedFreeDecompose ringGrade shift) ?_ ?_
  · apply AddMonoidHom.ext
    intro x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, shiftedFreeDecompose_apply, map_sum,
      coe_decomposeShiftedCoordinate]
    exact Finset.univ_sum_single x
  · apply DirectSum.addHom_ext
    intro d x
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of,
      shiftedFreeDecompose_apply, decomposeShiftedCoordinate_shiftedFreeGrade, ← map_sum]
    apply congrArg (DirectSum.of (fun j ↦ ↥(shiftedFreeGrade ringGrade shift j)) d)
    apply Subtype.ext
    rw [AddSubmonoid.coe_finsetSum]
    exact Finset.univ_sum_single (x : ι → R)

end Grading

section Cover

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The linear extension of a finite family of vectors from the standard free basis. -/
def homogeneousFreeMap [Fintype ι] (g : ι → M) : (ι → R) →ₗ[R] M :=
  (Pi.basisFun R ι).constr R g

theorem homogeneousFreeMap_apply [Fintype ι] (g : ι → M) (x : ι → R) :
    homogeneousFreeMap g x = ∑ i, x i • g i := by
  rw [homogeneousFreeMap, Module.Basis.constr_apply_fintype]
  rfl

theorem range_homogeneousFreeMap [Fintype ι] (g : ι → M) :
    LinearMap.range (homogeneousFreeMap g : (ι → R) →ₗ[R] M) = Submodule.span R (Set.range g) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    rw [homogeneousFreeMap_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.basisFun R ι i, Module.Basis.constr_basis _ _ _ _⟩

variable (ringGrade : ℕ → AddSubmonoid R) (moduleGrade : ℕ → AddSubmonoid M)

theorem homogeneousFreeMap_mem [Fintype ι] [SetLike.GradedSMul ringGrade moduleGrade]
    (shift : ι → ℕ) (g : ι → M) (hg : ∀ i, g i ∈ moduleGrade (shift i))
    {d : ℕ} {x : ι → R} (hx : x ∈ shiftedFreeGrade ringGrade shift d) :
    homogeneousFreeMap g x ∈ moduleGrade d := by
  rw [homogeneousFreeMap_apply]
  apply AddSubmonoid.sum_mem
  intro i _
  have hi := (mem_shiftedFreeGrade ringGrade shift).mp hx i
  by_cases h : shift i ≤ d
  · rw [ite_eq_left h] at hi
    simpa only [vadd_eq_add, Nat.sub_add_cancel h] using SetLike.GradedSMul.smul_mem hi (hg i)
  · have hz : x i = 0 := by simpa only [ite_eq_right h, AddSubmonoid.mem_bot] using hi
    rw [hz, zero_smul]
    exact zero_mem _

/-- A finite graded module has a finite homogeneous generating family indexed by `Fin`. -/
theorem exists_homogeneousGenerators [Decomposition moduleGrade] [Module.Finite R M] :
    ∃ (k : ℕ) (shift : Fin k → ℕ) (g : Fin k → M),
      Submodule.span R (Set.range g) = ⊤ ∧ ∀ i, g i ∈ moduleGrade (shift i) := by
  classical
  obtain ⟨s, hs, hg⟩ := exists_finset_span_eq_top_and_homogeneous (R := R) moduleGrade
  let e := (Fintype.equivFin ↥s).symm
  let g (i : Fin (Fintype.card ↥s)) : M := e i
  have hSpan : Set.range g = (s : Set M) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro ha
      obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hd (i : Fin (Fintype.card ↥s)) : ∃ d, g i ∈ moduleGrade d := hg _ (e i).property
  choose shift hShift using hd
  exact ⟨Fintype.card ↥s, shift, g, hSpan ▸ hs, hShift⟩

end Cover

end QtSelection.Algebra
