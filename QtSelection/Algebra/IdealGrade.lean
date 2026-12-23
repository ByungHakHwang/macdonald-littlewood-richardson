module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Regular.Category

/-!
# Lower bounds on ideal grade
-/

public section

open CategoryTheory Ideal IsLocalRing Pointwise RingTheory.Sequence

universe u

namespace QtSelection.Algebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

/-- A lower bound on grade drops by at most one on quotienting by a
regular scalar. -/
theorem le_idealDepth_quotSMulTop {I : Ideal R} {r : R} (hr : IsSMulRegular M r)
    {n : ℕ} (h : (n : ℕ∞) + 1 ≤ I.depth (ModuleCat.of R M)) :
    (n : ℕ∞) ≤ I.depth (ModuleCat.of R (QuotSMulTop r M)) := by
  have hq := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
    (ModuleCat.of R (Shrink.{u} (R ⧸ I))) (ModuleCat.smulShortComplex (ModuleCat.of R M) r)
    hr.smulShortComplex_shortExact
  exact (le_inf ((le_self_add : (n : ℕ∞) ≤ (n : ℕ∞) + 1).trans h)
    (ENat.le_sub_of_add_le_right (by simp : (1 : ℕ∞) ≠ ⊤) h)).trans hq

variable [IsNoetherianRing R] [Module.Finite R M]

/-- An ideal has grade at least `n` if it contains a module-regular list
of length `n`. -/
theorem le_idealDepth_of_regular_list {I : Ideal R} {rs : List R}
    (hIM : I • (⊤ : Submodule R M) < ⊤) (hrs : IsRegular M rs)
    (hmem : ∀ r ∈ rs, r ∈ I) : (rs.length : ℕ∞) ≤ I.depth (ModuleCat.of R M) := by
  rw [Ideal.depth_eq_sSup_length_isRegular I (ModuleCat.of R M) hIM]
  exact le_sSup ⟨rs, hrs, hmem, rfl⟩

/-- Positive ideal grade gives a regular element in that ideal. -/
theorem exists_isSMulRegular_mem_of_one_le_idealDepth {I : Ideal R}
    (hIM : I • (⊤ : Submodule R M) < ⊤) (h : 1 ≤ I.depth (ModuleCat.of R M)) :
    ∃ r ∈ I, IsSMulRegular M r := by
  have hExt : ∀ i < (1 : ℕ), Subsingleton
      (Abelian.Ext (ModuleCat.of R (Shrink.{u} (R ⧸ I))) (ModuleCat.of R M) i) := by
    intro i hi
    exact ModuleCat.subsingleton_ext_of_lt_depth ((by exact_mod_cast hi : (i : ℕ∞) < 1).trans_le h)
  obtain ⟨rs, hlen, hmem, hrs⟩ :=
    ((ModuleCat.exists_isRegular_tfae I 1 (ModuleCat.of R M) hIM).out 2 4).mp hExt
  cases rs with
  | nil => simp at hlen
  | cons r rs => exact ⟨r, hmem r List.mem_cons_self, (isRegular_cons_iff M r rs).mp hrs |>.1⟩

omit [IsNoetherianRing R] in
/-- A proper ideal acts through a proper submodule on a nonzero finite
module over a Noetherian local ring. -/
theorem ideal_smul_top_lt_top_of_ne_top [IsLocalRing R] [Nontrivial M] {I : Ideal R}
    (hI : I ≠ ⊤) : I • (⊤ : Submodule R M) < ⊤ :=
  (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
    ((le_maximalIdeal hI).trans (maximalIdeal_le_jacobson _))).lt_top'

end QtSelection.Algebra
