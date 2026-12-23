import QtSelection.Geometry.Character.KoszulLast
import QtSelection.Geometry.Character.KoszulRegularPrefix
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Exactness of the Koszul complex of a weakly regular sequence

The last-generator splitting reduces a cycle to its two prefix components.
The second component bounds by induction in positive degree and by regularity
on the prefix quotient in degree zero. Subtracting its lifted boundary leaves
a cycle supported entirely on the prefix, which also bounds by induction.
-/

noncomputable section

universe u

namespace QtSelection.Geometry.Koszul

open RingTheory.Sequence

variable {R : Type u} [CommRing R] {n : ℕ}

private theorem prefix_boundary_add_eq_zero (a : Fin (n + 1) → R) (p : ℕ)
    (x : grade R (KoszulFin.{u} n) (p + 1)) (y : grade R (KoszulFin.{u} n) p)
    (h : gradeBoundary (finEquations a) p ((gradeSplitLast R n p).symm (x, y)) = 0) :
    gradeBoundary (finEquations (a ∘ Fin.castSucc)) p x +
      ((-1 : R) ^ p * a (Fin.last n)) • y = 0 := by
  cases p with
  | zero =>
      rw [pow_zero, one_mul]
      apply gradePrefix_injective (R := R) (n := n) (p := 0)
      rw [map_zero, ← gradeBoundary_splitLast_zero a x y, h]
  | succ p =>
      have hm := gradeBoundary_splitLast_succ a p x y
      rw [h, map_zero] at hm
      exact (congrArg Prod.fst hm).symm

private theorem last_component_bounds_in_degree_zero (a : Fin (n + 1) → R)
    (ha : IsWeaklyRegular R (List.ofFn a))
    (x : grade R (KoszulFin.{u} n) 1) (y : grade R (KoszulFin.{u} n) 0)
    (h : gradeBoundary (finEquations (a ∘ Fin.castSucc)) 0 x + a (Fin.last n) • y = 0) :
    ∃ v, gradeBoundary (finEquations (a ∘ Fin.castSucc)) 0 v = y := by
  let b := a ∘ Fin.castSucc
  let b' : KoszulFin.{u} n → R := finEquations b
  have hrange : Set.range b' = Set.range b := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.down, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ULift.up i, rfl⟩
  have hl : IsSMulRegular (R ⧸ Ideal.span (Set.range b')) (a (Fin.last n)) := by
    rw [hrange]
    exact ((isWeaklyRegular_ofFn_succ_iff a).1 ha).2
  have hx : augmentation b' (gradeBoundary b' 0 x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← range_gradeBoundary_eq_ker_augmentation]
    exact LinearMap.mem_range_self _ x
  have hy : augmentation b' y = 0 := by
    apply hl
    have hq := congrArg (augmentation b') h
    change augmentation b' (gradeBoundary b' 0 x + a (Fin.last n) • y) =
      augmentation b' 0 at hq
    simpa only [map_add, map_smul, hx, zero_add, map_zero, smul_zero] using hq
  have hy' : y ∈ LinearMap.ker (augmentation b') := LinearMap.mem_ker.mpr hy
  rw [← range_gradeBoundary_eq_ker_augmentation] at hy'
  exact hy'

/-- Every positive-degree cycle of the Koszul complex of a weakly regular sequence bounds. -/
theorem exists_gradeBoundary_of_isWeaklyRegular {n : ℕ} :
    ∀ (a : Fin n → R), IsWeaklyRegular R (List.ofFn a) → ∀ (p : ℕ)
      (z : grade R (KoszulFin.{u} n) (p + 1)),
      gradeBoundary (finEquations a) p z = 0 →
      ∃ w, gradeBoundary (finEquations a) (p + 1) w = z := by
  induction n with
  | zero =>
      intro a _ p z _
      have hz : z = 0 := by
        apply Subtype.ext
        apply Finsupp.ext
        intro s
        have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i.down
        have hp : s ∉ {t : Finset (KoszulFin.{u} 0) | t.card = p + 1} := by simp [hs]
        exact (Finsupp.mem_supported' R z.val).mp z.property s hp
      exact ⟨0, by rw [map_zero, hz]⟩
  | succ n ih =>
      intro a ha p z hz
      let b := a ∘ Fin.castSucc
      have hb : IsWeaklyRegular R (List.ofFn b) := ((isWeaklyRegular_ofFn_succ_iff a).1 ha).1
      let xy := gradeSplitLast R n p z
      have hzpair : gradeBoundary (finEquations a) p ((gradeSplitLast R n p).symm (xy.1, xy.2)) = 0 := by
        change gradeBoundary (finEquations a) p ((gradeSplitLast R n p).symm (gradeSplitLast R n p z)) = 0
        simpa only [LinearEquiv.symm_apply_apply] using hz
      have hsecond : ∃ v, gradeBoundary (finEquations b) p v = xy.2 := by
        cases p with
        | zero =>
            have h := prefix_boundary_add_eq_zero a 0 xy.1 xy.2 hzpair
            rw [pow_zero, one_mul] at h
            exact last_component_bounds_in_degree_zero a ha xy.1 xy.2 h
        | succ p =>
            have h := gradeBoundary_splitLast_succ a p xy.1 xy.2
            rw [hzpair, map_zero] at h
            exact ih b hb p xy.2 (congrArg Prod.snd h).symm
      obtain ⟨v, hv⟩ := hsecond
      let w := (gradeSplitLast R n (p + 1)).symm (0, v)
      let z' := z - gradeBoundary (finEquations a) (p + 1) w
      let xy' := gradeSplitLast R n p z'
      have hy' : xy'.2 = 0 := by
        change ((gradeSplitLast R n p) (z - gradeBoundary (finEquations a) (p + 1) w)).2 = 0
        rw [map_sub (gradeSplitLast R n p) z (gradeBoundary (finEquations a) (p + 1) w),
          show (gradeSplitLast R n p) (gradeBoundary (finEquations a) (p + 1) w) = _ from
            gradeBoundary_splitLast_succ a p 0 v]
        change xy.2 - gradeBoundary (finEquations b) p v = 0
        rw [hv]
        exact sub_self xy.2
      have hz' : gradeBoundary (finEquations a) p z' = 0 := by
        have hw : gradeBoundary (finEquations a) p (gradeBoundary (finEquations a) (p + 1) w) = 0 :=
          DFunLike.congr_fun (gradeBoundary_comp (finEquations a) p) w
        change gradeBoundary (finEquations a) p (z - gradeBoundary (finEquations a) (p + 1) w) = 0
        rw [map_sub (gradeBoundary (finEquations a) p) z
          (gradeBoundary (finEquations a) (p + 1) w), hz, hw]
        exact sub_zero (0 : grade R (KoszulFin.{u} (n + 1)) p)
      have hx' : gradeBoundary (finEquations b) p xy'.1 = 0 := by
        have hpair : gradeBoundary (finEquations a) p ((gradeSplitLast R n p).symm (xy'.1, xy'.2)) = 0 := by
          change gradeBoundary (finEquations a) p ((gradeSplitLast R n p).symm (gradeSplitLast R n p z')) = 0
          simpa only [LinearEquiv.symm_apply_apply] using hz'
        simpa only [hy', smul_zero, add_zero] using prefix_boundary_add_eq_zero a p xy'.1 xy'.2 hpair
      obtain ⟨u, hu⟩ := ih b hb p xy'.1 hx'
      have hu' : gradeBoundary (finEquations a) (p + 1) ((gradeSplitLast R n (p + 1)).symm (u, 0)) = z' := by
        apply (gradeSplitLast R n p).injective
        rw [gradeBoundary_splitLast_succ, smul_zero, add_zero, map_zero, hu]
        exact Prod.ext rfl hy'.symm
      refine ⟨w + (gradeSplitLast R n (p + 1)).symm (u, 0), ?_⟩
      rw [map_add, hu']
      change gradeBoundary (finEquations a) (p + 1) w +
        (z - gradeBoundary (finEquations a) (p + 1) w) = z
      rw [add_comm (gradeBoundary (finEquations a) (p + 1) w)]
      exact sub_add_cancel z (gradeBoundary (finEquations a) (p + 1) w)

/-- The Koszul boundary image equals the cycle submodule in every positive degree. -/
theorem range_gradeBoundary_eq_ker_of_isWeaklyRegular (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) (p : ℕ) :
    LinearMap.range (gradeBoundary (finEquations a) (p + 1)) =
      LinearMap.ker (gradeBoundary (finEquations a) p) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (gradeBoundary_comp (finEquations a) p) w)
  · intro hz
    exact exists_gradeBoundary_of_isWeaklyRegular a ha p z (LinearMap.mem_ker.mp hz)

/-- The actual Koszul chain complex is exact in every positive degree. -/
theorem complex_exactAt_succ_of_isWeaklyRegular (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) (p : ℕ) :
    (complex (finEquations a)).ExactAt (p + 1) := by
  have hprev : (ComplexShape.down ℕ).prev (p + 1) = (p + 1) + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hnext : (ComplexShape.down ℕ).next (p + 1) = p :=
    (ComplexShape.down ℕ).next_eq' (by rfl)
  rw [(complex (finEquations a)).exactAt_iff' _ _ _ hprev hnext,
    CategoryTheory.ShortComplex.moduleCat_exact_iff_range_eq_ker]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, complex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact range_gradeBoundary_eq_ker_of_isWeaklyRegular a ha p

end QtSelection.Geometry.Koszul
