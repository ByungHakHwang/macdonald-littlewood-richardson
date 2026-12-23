import QtSelection.Geometry.DeterminantLaw.AlgebraTensorPower
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalCoproduct
import Mathlib.LinearAlgebra.Determinant

/-!
# Determinant alternation on labelled tautological families

On a product of labelled plane quotients, determinant alternation sends a
product of elements from the respective factors to their determinant in the
chosen basis. Multiplication by the determinant of the labelled evaluations
identifies this map with the signed sum of relabellings. This gives a criterion
for descending the determinant map through a quotient.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (Plane)
open DeterminantLaw

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable (I : Ideal (Plane (R := R)))

local notation "A" => Plane (R := R) ⧸ I
local notation "L" => labelledPlaneRing I ι

/-- A pure product of elements in the labelled factors. -/
def labelledPlaneProduct (a : ι → A) : L := ∏ i, labelledPlaneInclusion I i (a i)

/-- The labelled plane presentation is the tensor power of the original quotient. -/
def labelledPlaneTensorEquiv : L ≃ₐ[R] AlgebraTensorPower R A ι :=
  AlgEquiv.ofAlgHom (labelledPlaneLift I (algebraTensorInclusion R A ι))
    (algebraTensorLift R A ι (labelledPlaneInclusion I)) (by
      apply algebraTensorHom_ext R A ι
      intro i
      rw [AlgHom.comp_assoc, algebraTensorLift_comp, labelledPlaneLift_comp]
      rfl) (by
      apply labelledPlaneHom_ext I
      intro i
      rw [AlgHom.comp_assoc, labelledPlaneLift_comp, algebraTensorLift_comp]
      rfl)

@[simp]
theorem labelledPlaneTensorEquiv_product (a : ι → A) :
    labelledPlaneTensorEquiv I (labelledPlaneProduct I a) = algebraTensorPure R A ι a := by
  change labelledPlaneLift I _ (labelledPlaneProduct I a) = _
  rw [labelledPlaneProduct, map_prod, ← algebraTensorInclusion_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ DFunLike.congr_fun (labelledPlaneLift_comp I _ i) (a i))

/-- Linear maps from the labelled plane ring are determined by pure products. -/
theorem labelledPlaneLinear_ext {M : Type*} [AddCommMonoid M] [Module R M] {f g : L →ₗ[R] M}
    (h : ∀ a, f (labelledPlaneProduct I a) = g (labelledPlaneProduct I a)) : f = g := by
  let e := labelledPlaneTensorEquiv (ι := ι) I
  have he : f.comp e.symm.toLinearMap = g.comp e.symm.toLinearMap := by
    apply algebraTensorLinear_ext R A ι
    intro a
    rw [← labelledPlaneTensorEquiv_product I a]
    change f (e.symm (e (labelledPlaneProduct I a))) =
      g (e.symm (e (labelledPlaneProduct I a)))
    simpa only [AlgEquiv.symm_apply_apply] using h a
  apply LinearMap.ext
  intro q
  simpa only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] using
    DFunLike.congr_fun he (e q)

/-- Relabel the factors of a labelled plane quotient. -/
def labelledPlaneRelabel (σ : Equiv.Perm ι) : L →ₐ[R] L :=
  labelledPlaneLift I (fun i ↦ labelledPlaneInclusion I (σ i))

omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem labelledPlaneRelabel_comp_inclusion (σ : Equiv.Perm ι) (i : ι) :
    (labelledPlaneRelabel I σ).comp (labelledPlaneInclusion I i) =
      labelledPlaneInclusion I (σ i) :=
  labelledPlaneLift_comp I _ i

omit [DecidableEq ι] in
@[simp]
theorem labelledPlaneRelabel_product (σ : Equiv.Perm ι) (a : ι → A) :
    labelledPlaneRelabel I σ (labelledPlaneProduct I a) =
      ∏ i, labelledPlaneInclusion I (σ i) (a i) := by
  rw [labelledPlaneProduct, map_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ DFunLike.congr_fun (labelledPlaneLift_comp I _ i) (a i))

/-- The sum of relabellings weighted by their permutation signs. -/
def labelledPlaneSignedOrbit : L →ₗ[R] L :=
  ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • (labelledPlaneRelabel I σ).toLinearMap

@[simp]
theorem labelledPlaneSignedOrbit_apply (q : L) :
    labelledPlaneSignedOrbit I q = ∑ σ : Equiv.Perm ι,
      Equiv.Perm.sign σ • labelledPlaneRelabel I σ q := by
  simp [labelledPlaneSignedOrbit, Units.smul_def]

variable (b : Module.Basis ι R (Plane (R := R) ⧸ I))

/-- Determinant alternation in the chosen basis of the plane quotient. -/
def labelledPlaneAlternate : L →ₗ[R] R :=
  (PiTensorProduct.lift b.det.toMultilinearMap).comp (labelledPlaneTensorEquiv I).toLinearMap

@[simp]
theorem labelledPlaneAlternate_product (a : ι → A) :
    labelledPlaneAlternate I b (labelledPlaneProduct I a) = b.det a := by
  rw [labelledPlaneAlternate, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    labelledPlaneTensorEquiv_product]
  exact PiTensorProduct.lift.tprod _

/-- The matrix whose row at a label evaluates each of the listed elements in that factor. -/
def labelledPlaneEvaluationMatrix (a : ι → A) : Matrix ι ι L :=
  Matrix.of (fun i j ↦ labelledPlaneInclusion I i (a j))

/-- The determinant of the evaluations of the basis elements. -/
def labelledPlaneVandermonde : L := (labelledPlaneEvaluationMatrix I b).det

omit [DecidableEq ι] in
private theorem labelledPlaneEvaluationMatrix_mul (a : ι → A) :
    labelledPlaneEvaluationMatrix I a = labelledPlaneEvaluationMatrix I b *
      (b.toMatrix a).map (algebraMap R L) := by
  ext i j
  change labelledPlaneInclusion I i (a j) = ∑ k,
    labelledPlaneInclusion I i (b k) * algebraMap R L (b.repr (a j) k)
  calc
    _ = labelledPlaneInclusion I i (∑ k, b.repr (a j) k • b k) := by rw [b.sum_repr]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show labelledPlaneInclusion I i (b.repr (a j) k • b k) =
        b.repr (a j) k • labelledPlaneInclusion I i (b k) from
        (labelledPlaneInclusion I i).toLinearMap.map_smul (b.repr (a j) k) (b k)]
      exact (Algebra.smul_def (b.repr (a j) k) (labelledPlaneInclusion I i (b k))).trans
        (mul_comm _ _)

/-- Multiplying determinant alternation by the evaluation determinant gives the signed orbit. -/
theorem labelledPlaneSignedOrbit_eq (q : L) :
    labelledPlaneSignedOrbit I q = labelledPlaneAlternate I b q • labelledPlaneVandermonde I b := by
  let m : R →ₗ[R] L := LinearMap.id.smulRight (labelledPlaneVandermonde I b)
  have h : labelledPlaneSignedOrbit I = m.comp (labelledPlaneAlternate I b) := by
    apply labelledPlaneLinear_ext I
    intro a
    rw [labelledPlaneSignedOrbit_apply, LinearMap.comp_apply, labelledPlaneAlternate_product]
    change (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      labelledPlaneRelabel I σ (labelledPlaneProduct I a)) = b.det a • labelledPlaneVandermonde I b
    simp only [labelledPlaneRelabel_product]
    change (∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ •
      ∏ i, labelledPlaneEvaluationMatrix I a (σ i) i) = _
    rw [← Matrix.det_apply, labelledPlaneEvaluationMatrix_mul I b, Matrix.det_mul]
    change labelledPlaneVandermonde I b * ((algebraMap R L).mapMatrix (b.toMatrix a)).det = _
    rw [← (algebraMap R L).map_det, ← b.det_apply]
    exact (mul_comm _ _).trans (Algebra.smul_def _ _).symm
  exact DFunLike.congr_fun h q

/-- A sign eigenvector in a quotient lies in the span of the evaluation determinant after
multiplication by the number of permutations. -/
theorem labelledPlaneSign_smul {C : Type*} [CommRing C] [Algebra R C]
    (f : L →ₐ[R] C) (q : L)
    (h : ∀ σ : Equiv.Perm ι, f (labelledPlaneRelabel I σ q) = Equiv.Perm.sign σ • f q) :
    (Fintype.card (Equiv.Perm ι)) • f q =
      labelledPlaneAlternate I b q • f (labelledPlaneVandermonde I b) := by
  calc
    _ = ∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • f (labelledPlaneRelabel I σ q) := by
      simp [h, smul_smul, Int.units_mul_self]
    _ = f (labelledPlaneSignedOrbit I q) := by
      rw [labelledPlaneSignedOrbit_apply, map_sum]
      simp only [Units.smul_def, map_zsmul]
    _ = _ := (congrArg f (labelledPlaneSignedOrbit_eq I b q)).trans
      (f.toLinearMap.map_smul _ _)

/-- A relabelling-stable quotient admits the alternation map when the evaluation determinant
has zero scalar annihilator in the quotient. -/
theorem labelledPlaneAlternate_descends {C : Type*} [CommRing C] [Algebra R C]
    (f : L →ₐ[R] C) (hf : Function.Surjective f)
    (hstable : ∀ (σ : Equiv.Perm ι) {q}, f q = 0 → f (labelledPlaneRelabel I σ q) = 0)
    (hV : Function.Injective (fun r : R ↦ r • f (labelledPlaneVandermonde I b))) :
    ∃ a : C →ₗ[R] R, a.comp f.toLinearMap = labelledPlaneAlternate I b := by
  have hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker (labelledPlaneAlternate I b) := by
    intro q hq
    change f q = 0 at hq
    change labelledPlaneAlternate I b q = 0
    have hz : f (labelledPlaneSignedOrbit I q) = 0 := by
      rw [labelledPlaneSignedOrbit_apply, map_sum]
      apply Finset.sum_eq_zero
      intro σ _
      rw [Units.smul_def, map_zsmul, hstable σ hq, smul_zero]
    apply hV
    change labelledPlaneAlternate I b q • f (labelledPlaneVandermonde I b) =
      (0 : R) • f (labelledPlaneVandermonde I b)
    calc
      _ = f (labelledPlaneAlternate I b q • labelledPlaneVandermonde I b) :=
        (f.toLinearMap.map_smul _ _).symm
      _ = 0 := (congrArg f (labelledPlaneSignedOrbit_eq I b q)).symm.trans hz
      _ = _ := (zero_smul _ _).symm
  refine ⟨f.toLinearMap.liftOfSurjective hf ⟨labelledPlaneAlternate I b, hker⟩, ?_⟩
  apply LinearMap.ext
  intro q
  exact LinearMap.equivOfSurjective_apply hf hker

end QtSelection.Geometry.MonomialChart.Atlas
