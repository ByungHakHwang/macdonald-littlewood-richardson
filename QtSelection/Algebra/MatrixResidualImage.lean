import QtSelection.Algebra.NakayamaMaximal
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Images of matrix-valued maps from all maximal residue rings

If a split linear test vanishes on a matrix-valued map, verification over
all maximal residue rings suffices to identify its image with the kernel of
the test over the original coefficient ring.
-/

noncomputable section

open scoped Matrix Pointwise

namespace QtSelection

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] [Fintype ι] [DecidableEq ι]

private theorem matrix_mem_ideal_smul_top_of_map_quotient_eq_zero
    (m : Ideal R) (C : Matrix ι ι R) (hC : C.map (Ideal.Quotient.mk m) = 0) :
    C ∈ m • (⊤ : Submodule R (Matrix ι ι R)) := by
  have h (i j : ι) : C i j ∈ m :=
    Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun X : Matrix ι ι (R ⧸ m) ↦ X i j) hC)
  rw [Matrix.matrix_eq_sum_single C]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hSingle : Matrix.single i j (C i j) = C i j • Matrix.single i j (1 : R) := by
    ext k l
    simp [Matrix.single, smul_eq_mul]
  rw [hSingle]
  exact Submodule.smul_mem_smul (h i j) Submodule.mem_top

/-- Surjectivity onto a split test kernel can be checked by lifting
preimages of individual matrices in every maximal residue ring. -/
theorem range_eq_ker_of_split_matrixTest_of_residualLift
    (μ : M →ₗ[R] Matrix ι ι R) (test : Matrix ι ι R →ₗ[R] N)
    (s : N →ₗ[R] Matrix ι ι R) (hs : test.comp s = LinearMap.id)
    (hRange : LinearMap.range μ ≤ LinearMap.ker test)
    (hLift : ∀ (m : Ideal R), m.IsMaximal → ∀ C ∈ LinearMap.ker test,
      ∃ p : M, (μ p).map (Ideal.Quotient.mk m) = C.map (Ideal.Quotient.mk m)) :
    LinearMap.range μ = LinearMap.ker test := by
  let P := (LinearMap.id : Matrix ι ι R →ₗ[R] Matrix ι ι R) - s.comp test
  have hP (x : Matrix ι ι R) : P x = x - s (test x) := rfl
  have hPfix {x : Matrix ι ι R} (hx : x ∈ LinearMap.ker test) : P x = x := by
    rw [hP, LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  have hProg : LinearMap.range P = LinearMap.ker test := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      rw [LinearMap.mem_ker, hP, map_sub]
      have hsc : test (s (test c)) = test c := LinearMap.congr_fun hs (test c)
      rw [hsc, sub_self]
    · intro hx
      exact ⟨x, hPfix hx⟩
  let : Module.Finite R (Matrix ι ι R) := Module.Finite.of_basis (Matrix.stdBasis R ι ι)
  have hKerFinite : (LinearMap.ker test).FG := hProg ▸ Submodule.fg_range P
  apply le_antisymm hRange
  apply submodule_le_of_le_sup_smul_maximal _ _ hKerFinite
  intro m hm C hC
  obtain ⟨p, hp⟩ := hLift m hm C hC
  have hμ : μ p ∈ LinearMap.range μ := LinearMap.mem_range_self μ p
  have hDiff : C - μ p ∈ LinearMap.ker test := Submodule.sub_mem _ hC (hRange hμ)
  have hDiffMod : (C - μ p).map (Ideal.Quotient.mk m) = 0 := by
    change (Ideal.Quotient.mk m).mapMatrix (C - μ p) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hp.symm
  have hDiffSmul : C - μ p ∈ m • (⊤ : Submodule R (Matrix ι ι R)) :=
    matrix_mem_ideal_smul_top_of_map_quotient_eq_zero m (C - μ p) hDiffMod
  have hmKer : (m • (⊤ : Submodule R (Matrix ι ι R))).map P = m • LinearMap.ker test := by
    rw [Submodule.map_smul'', Submodule.map_top, hProg]
  have hDiffSmulKer : C - μ p ∈ m • LinearMap.ker test := by
    rw [← hmKer]
    exact ⟨C - μ p, hDiffSmul, hPfix hDiff⟩
  exact Submodule.mem_sup.mpr ⟨μ p, hμ, C - μ p, hDiffSmulKer, add_sub_cancel _ _⟩

end QtSelection
