import QtSelection.Geometry.Character.KoszulDifferential
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The graded Koszul chain complex
-/

open CategoryTheory

universe u

noncomputable section

namespace QtSelection.Geometry.Koszul

variable (R : Type u) [CommRing R] (ι : Type u) [LinearOrder ι]

/-- Degree `p` consists of the finite combinations of subsets of size `p`. -/
def grade (p : ℕ) : Submodule R (Finset ι →₀ R) :=
  Finsupp.supported R R {s : Finset ι | s.card = p}

/-- The standard basis in each degree of the Koszul complex. -/
def gradeBasis (p : ℕ) : Module.Basis {s : Finset ι // s.card = p} R (grade R ι p) :=
  Finsupp.basisSingleOne.map (Finsupp.supportedEquivFinsupp (R := R) {s : Finset ι | s.card = p}).symm

instance (p : ℕ) : Module.Free R (grade R ι p) := Module.Free.of_basis (gradeBasis R ι p)

instance [Finite ι] (p : ℕ) : Module.Finite R (grade R ι p) := by
  let : Fintype ι := Fintype.ofFinite ι
  exact Module.Finite.of_basis (gradeBasis R ι p)

variable {R ι}

omit [LinearOrder ι] in
theorem gradeBasis_val {p : ℕ} (s : {s : Finset ι // s.card = p}) :
    (gradeBasis R ι p s).val = Finsupp.single s.val 1 :=
  Finsupp.supportedEquivFinsupp_symm_single _ s 1

private theorem boundary_map_grade_le (a : ι → R) (p : ℕ) :
    (grade R ι (p + 1)).map (boundary a) ≤ grade R ι p := by
  rw [grade, Finsupp.supported_eq_span_single, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro v ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  change s.card = p + 1 at hs
  rw [boundary_single, one_smul, basisBoundary]
  refine Submodule.sum_mem _ fun i hi ↦ Finsupp.single_mem_supported R _ ?_
  change (s.erase i).card = p
  rw [Finset.card_erase_of_mem hi, hs, Nat.add_sub_cancel]

/-- The Koszul boundary maps degree `p + 1` to degree `p`. -/
def gradeBoundary (a : ι → R) (p : ℕ) : grade R ι (p + 1) →ₗ[R] grade R ι p :=
  ((boundary a).domRestrict (grade R ι (p + 1))).codRestrict (grade R ι p)
    (fun z ↦ boundary_map_grade_le a p (Submodule.mem_map_of_mem z.property))

@[simp]
theorem gradeBoundary_coe (a : ι → R) (p : ℕ) (z : grade R ι (p + 1)) :
    (gradeBoundary a p z).val = boundary a z.val := rfl

theorem gradeBoundary_comp (a : ι → R) (p : ℕ) :
    (gradeBoundary a p).comp (gradeBoundary a (p + 1)) = 0 := by
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  exact DFunLike.congr_fun (boundary_comp_boundary a) z.val

/-- The Koszul complex of a finite list of coordinate equations as a chain complex. -/
def complex (a : ι → R) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun p ↦ ModuleCat.of R (grade R ι p))
    (fun p ↦ ModuleCat.ofHom (gradeBoundary a p))
    (by intro p; exact ModuleCat.hom_ext (gradeBoundary_comp a p))

end QtSelection.Geometry.Koszul
