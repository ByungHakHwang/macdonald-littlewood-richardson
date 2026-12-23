import QtSelection.Geometry.Character.KoszulAugmentation
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Koszul exactness in the presence of a unit equation
-/

noncomputable section

open CategoryTheory

universe u

namespace QtSelection.Geometry.Koszul

variable {R ι : Type u} [CommRing R] [LinearOrder ι]

private theorem lowerCard_insert_lt {s : Finset ι} {i j : ι} (hi : i ∉ s) (h : i < j) :
    lowerCard (insert i s) j = lowerCard s j + 1 := by
  have hnot : i ∉ s.filter (· < j) := fun hm ↦ hi (Finset.mem_filter.mp hm).1
  simp only [lowerCard, Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem hnot]

private theorem lowerCard_insert_not_lt (s : Finset ι) {i j : ι} (h : ¬ i < j) :
    lowerCard (insert i s) j = lowerCard s j := by
  simp only [lowerCard, Finset.filter_insert, ite_eq_right h]

private theorem insert_erase_swap (s : Finset ι) {i j : ι} (hne : j ≠ i) :
    (insert i s).erase j = insert i (s.erase j) :=
  Finset.erase_insert_of_ne hne.symm

private theorem signed_square (r : R) (n : ℕ) :
    (-1 : R) ^ n * ((-1 : R) ^ n * r) = r := by
  rw [← mul_assoc, ← mul_pow]
  simp

private def insertBasis (i : ι) (s : Finset ι) : Finset ι →₀ R :=
  if i ∈ s then 0 else Finsupp.single (insert i s) ((-1 : R) ^ lowerCard s i)

private def insertion (i : ι) : (Finset ι →₀ R) →ₗ[R] (Finset ι →₀ R) :=
  Finsupp.linearCombination R (insertBasis i)

private theorem insertion_single (i : ι) (s : Finset ι) (r : R) :
    insertion i (Finsupp.single s r) = r • insertBasis i s :=
  Finsupp.linearCombination_single R r s

private theorem signed_insert_delete_cancel (a : ι → R) {s : Finset ι} {i j : ι}
    (hi : i ∉ s) (hj : j ∈ s) :
    (-1 : R) ^ lowerCard s i * deleteCoefficient a (insert i s) j +
      deleteCoefficient a s j * (-1 : R) ^ lowerCard (s.erase j) i = 0 := by
  have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
  rcases lt_or_gt_of_ne hne with hij | hji
  · simp only [deleteCoefficient, lowerCard_insert_lt hi hij,
      lowerCard_erase_of_not_lt s (not_lt_of_ge hij.le), pow_succ]
    ring
  · have he : lowerCard s i = lowerCard (s.erase j) i + 1 := by
      simpa only [Finset.insert_erase hj] using
        (lowerCard_insert_lt (s := s.erase j) (Finset.notMem_erase j s) hji)
    simp only [deleteCoefficient, lowerCard_insert_not_lt s (not_lt_of_ge hji.le), he, pow_succ]
    ring

private theorem boundary_insertBasis_add_insertion_basisBoundary (a : ι → R) (i : ι)
    (s : Finset ι) :
    boundary a (insertBasis i s) + insertion i (basisBoundary a s) =
      a i • Finsupp.single s (1 : R) := by
  by_cases hi : i ∈ s
  · rw [insertBasis, ite_eq_left hi, map_zero, zero_add, basisBoundary, map_sum]
    simp only [insertion_single]
    rw [Finset.sum_eq_single i]
    · simp only [insertBasis, ite_eq_right (Finset.notMem_erase i s), Finset.insert_erase hi,
        lowerCard_erase_of_not_lt s (lt_irrefl i), Finsupp.smul_single, smul_eq_mul, mul_one,
        deleteCoefficient]
      congr 1
      rw [mul_comm ((_ : R) * a i), signed_square]
    · intro j _ hj
      rw [insertBasis, ite_eq_left (Finset.mem_erase.mpr ⟨hj.symm, hi⟩), smul_zero]
    · exact fun h ↦ (h hi).elim
  · rw [insertBasis, ite_eq_right hi, boundary_single, basisBoundary, basisBoundary, map_sum,
      Finset.sum_insert hi, smul_add, Finset.smul_sum,
      Finset.erase_insert hi, add_assoc]
    have hOwn : (-1 : R) ^ lowerCard s i •
        Finsupp.single s (deleteCoefficient a (insert i s) i) = a i • Finsupp.single s (1 : R) := by
      simp only [Finsupp.smul_single, smul_eq_mul, deleteCoefficient, mul_one,
        lowerCard_insert_not_lt s (lt_irrefl i), signed_square]
    rw [hOwn, ← Finset.sum_add_distrib]
    apply Eq.trans _ (add_zero _)
    congr 1
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
    have hNot : i ∉ s.erase j := fun h ↦ hi (Finset.mem_of_mem_erase h)
    simp only [insertion_single, insertBasis, ite_eq_right hNot, insert_erase_swap s hne,
      Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add, signed_insert_delete_cancel a hi hj,
      Finsupp.single_zero]

private theorem boundary_insertion_add_insertion_boundary (a : ι → R) (i : ι)
    (z : Finset ι →₀ R) : boundary a (insertion i z) + insertion i (boundary a z) = a i • z := by
  have h : (boundary a).comp (insertion i) + (insertion i).comp (boundary a) =
      a i • (LinearMap.id : (Finset ι →₀ R) →ₗ[R] (Finset ι →₀ R)) := by
    apply Finsupp.lhom_ext
    intro s r
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      insertion_single, boundary_single, map_smul, ← smul_add,
      boundary_insertBasis_add_insertion_basisBoundary]
    rw [smul_comm r (a i), Finsupp.smul_single, smul_eq_mul, mul_one]
  exact DFunLike.congr_fun h z

private theorem insertion_map_grade_le (i : ι) (p : ℕ) :
    (grade R ι p).map (insertion i) ≤ grade R ι (p + 1) := by
  rw [grade, Finsupp.supported_eq_span_single, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  change s.card = p at hs
  rw [insertion_single, one_smul, insertBasis]
  split
  · exact Submodule.zero_mem _
  · rename_i h
    exact Finsupp.single_mem_supported R _ (by
      change (insert i s).card = p + 1
      rw [Finset.card_insert_of_notMem h, hs])

private def gradeInsertion (i : ι) (p : ℕ) : grade R ι p →ₗ[R] grade R ι (p + 1) :=
  ((insertion i).domRestrict (grade R ι p)).codRestrict (grade R ι (p + 1))
    (fun z ↦ insertion_map_grade_le i p (Submodule.mem_map_of_mem z.property))

private theorem gradeInsertion_val (i : ι) (p : ℕ) (z : grade R ι p) :
    (gradeInsertion i p z).val = insertion i z.val := rfl

/-- A unit equation makes every positive-degree Koszul cycle a boundary. -/
theorem range_gradeBoundary_eq_ker_of_exists_isUnit (a : ι → R)
    (hu : ∃ i, IsUnit (a i)) (p : ℕ) :
    LinearMap.range (gradeBoundary a (p + 1)) = LinearMap.ker (gradeBoundary a p) := by
  obtain ⟨i, u, hu⟩ := hu
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (gradeBoundary_comp a p) w)
  · intro hz
    have hz' : boundary a z.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    have hinsert : boundary a (insertion i z.val) = a i • z.val := by
      simpa only [hz', map_zero, add_zero] using boundary_insertion_add_insertion_boundary a i z.val
    refine ⟨(↑u⁻¹ : R) • gradeInsertion i (p + 1) z, ?_⟩
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul, gradeBoundary_coe, gradeInsertion_val, hinsert,
      smul_smul, ← hu, Units.inv_mul, one_smul]

/-- A Koszul chain complex with a unit equation is exact in every positive degree. -/
theorem complex_exactAt_succ_of_exists_isUnit (a : ι → R) (hu : ∃ i, IsUnit (a i)) (p : ℕ) :
    (complex a).ExactAt (p + 1) := by
  have hprev : (ComplexShape.down ℕ).prev (p + 1) = (p + 1) + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hnext : (ComplexShape.down ℕ).next (p + 1) = p :=
    (ComplexShape.down ℕ).next_eq' (by rfl)
  rw [(complex a).exactAt_iff' _ _ _ hprev hnext, ShortComplex.moduleCat_exact_iff_range_eq_ker]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, complex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact range_gradeBoundary_eq_ker_of_exists_isUnit a hu p

end QtSelection.Geometry.Koszul
