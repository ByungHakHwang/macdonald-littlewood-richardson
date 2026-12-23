module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Uniqueness of unitriangular orthogonal families

The difference between two monic vectors lies in the span of the preceding
vectors. Orthogonality and nondegeneracy force the difference to vanish.
-/

@[expose] public section

namespace QtSelection

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A unitriangular change of family spans each strict lower-order ideal. -/
theorem span_Iio_le_of_triangular [Preorder ι] [WellFoundedLT ι] (basis family : ι → V)
    (triangular : ∀ i, family i - basis i ∈ Submodule.span K (basis '' Set.Iio i)) (i : ι) :
    Submodule.span K (basis '' Set.Iio i) ≤ Submodule.span K (family '' Set.Iio i) := by
  have hbasis (j : ι) : basis j ∈ Submodule.span K (family '' Set.Iic j) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have hfamily : family j ∈ Submodule.span K (family '' Set.Iic j) :=
        Submodule.subset_span ⟨j, le_rfl, rfl⟩
      have hsub :
          Submodule.span K (basis '' Set.Iio j) ≤ Submodule.span K (family '' Set.Iic j) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, hk, rfl⟩
        exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (le_of_lt hk)))
          (ih k hk)
      simpa only [sub_sub_cancel] using Submodule.sub_mem _ hfamily (hsub (triangular j))
  apply Submodule.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  exact Submodule.span_mono
    (Set.image_mono (fun _ hk ↦ lt_of_le_of_lt hk hj)) (hbasis j)

/-- A unitriangular orthogonal family is uniquely determined by its
reference basis and a pairing nonzero on the diagonal of the orthogonal
basis. -/
theorem eq_of_triangular_of_orthogonal [PartialOrder ι] [WellFoundedLT ι]
    (B : LinearMap.BilinForm K V) (basis p : Module.Basis ι K V) (q : ι → V)
    (hp : ∀ i, p i - basis i ∈ Submodule.span K (basis '' Set.Iio i))
    (hq : ∀ i, q i - basis i ∈ Submodule.span K (basis '' Set.Iio i))
    (hpOrtho : ∀ i j, i ≠ j → B (p i) (p j) = 0)
    (hqOrtho : ∀ i j, i ≠ j → B (q i) (q j) = 0)
    (hpDiag : ∀ i, B (p i) (p i) ≠ 0) :
    ∀ i, p i = q i := by
  have hpOrtho' : B.iIsOrtho p := fun i j hij ↦ hpOrtho i j hij
  have hB := (LinearMap.BilinForm.iIsOrtho.nondegenerate_iff_not_isOrtho_basis_self
    B p hpOrtho').2 hpDiag
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let difference := p i - q i
    have hmem : difference ∈ Submodule.span K (p '' Set.Iio i) := by
      apply span_Iio_le_of_triangular basis p hp i
      have hsub := Submodule.sub_mem _ (hp i) (hq i)
      simpa only [sub_sub_sub_cancel_right] using hsub
    have hAnn (j : ι) : B difference (p j) = 0 := by
      by_cases hj : j < i
      · calc
          B difference (p j) = B (p i) (p j) - B (q i) (p j) := by
            simp only [difference, map_sub, LinearMap.sub_apply]
          _ = 0 := by rw [hpOrtho i j (ne_of_gt hj), ih j hj, hqOrtho i j (ne_of_gt hj), sub_zero]
      · have hle : Submodule.span K (p '' Set.Iio i) ≤ LinearMap.ker (B.flip (p j)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, hk, rfl⟩
          change B (p k) (p j) = 0
          exact hpOrtho k j (fun heq ↦ hj (heq ▸ hk))
        exact hle hmem
    have htop : ⊤ ≤ LinearMap.ker (B difference) := by
      rw [← p.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hAnn j
    apply sub_eq_zero.mp
    exact hB.1 difference (fun x ↦ htop (Submodule.mem_top : x ∈ (⊤ : Submodule K V)))

end QtSelection
