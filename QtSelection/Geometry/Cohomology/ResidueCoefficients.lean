import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Lifting finite families of residue-field coefficients

Finitely many linear forms on a fibre can be lifted to the chart ring
after a common nonzero scalar rescaling in the residue field. The
rescaling preserves their nonvanishing loci.
-/

noncomputable section

namespace QtSelection.Geometry.Cohomology

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]

/-- A finite family in the residue field has a common denominator in the
complement of the prime. -/
theorem exists_common_denominator_residueField {ι : Type*} [Fintype ι]
    (a : ι → IsLocalRing.ResidueField (Localization.AtPrime p)) :
    ∃ d : R, d ∉ p ∧ ∃ b : ι → R, ∀ i,
      algebraMap R (IsLocalRing.ResidueField (Localization.AtPrime p)) (b i) =
        algebraMap R (IsLocalRing.ResidueField (Localization.AtPrime p)) d * a i := by
  classical
  let S := Localization.AtPrime p
  let K := IsLocalRing.ResidueField S
  let e := algebraMap R K
  choose h ht using fun i ↦ IsLocalRing.residue_surjective (R := S) (a i)
  have hb (i : ι) : ∃ b : R, ∃ s : p.primeCompl, h i * algebraMap R S s = algebraMap R S b := by
    obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj p.primeCompl (h i)
    exact ⟨b, s, hb⟩
  choose b s hb using hb
  let d := ∏ i, (s i : R)
  have hd : d ∈ p.primeCompl := p.primeCompl.prod_mem fun i _ ↦ (s i).property
  refine ⟨d, hd, fun i ↦ b i * ∏ j ∈ Finset.univ.erase i, (s j : R), ?_⟩
  intro i
  have hbi : a i * e (s i) = e (b i) := by
    change a i * IsLocalRing.residue S (algebraMap R S (s i)) =
      IsLocalRing.residue S (algebraMap R S (b i))
    have H := congrArg (IsLocalRing.residue S) (hb i)
    simpa only [map_mul, ht i] using H
  have hd' : d = (∏ j ∈ Finset.univ.erase i, (s j : R)) * s i :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
  change e (b i * ∏ j ∈ Finset.univ.erase i, (s j : R)) = e d * a i
  rw [hd', map_mul, map_mul, ← hbi]
  ac_rfl

private theorem linearForm_pi_eq_sum {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : (ι → K) →ₗ[K] K) (x : ι → K) :
    (∑ k, f ((Pi.basisFun K ι) k) * x k) = f x := by
  calc
    _ = ∑ k, f (x k • (Pi.basisFun K ι) k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = f (∑ k, x k • (Pi.basisFun K ι) k) := (map_sum f _ _).symm
    _ = f x := congrArg f (by simpa only [Pi.basisFun_repr] using (Pi.basisFun K ι).sum_repr x)

/-- Lift a dual basis of a residue-field subspace to coefficient vectors
over the chart ring, with a common denominator away from the prime. -/
theorem exists_residue_coefficients_dual_on_subspace {ι η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype η]
    (W : Submodule (IsLocalRing.ResidueField (Localization.AtPrime p))
      (ι → IsLocalRing.ResidueField (Localization.AtPrime p)))
    (b : Module.Basis η (IsLocalRing.ResidueField (Localization.AtPrime p)) W) :
    ∃ d : R, d ∉ p ∧ ∃ c : η → ι → R, ∀ i j,
      (∑ k, algebraMap R (IsLocalRing.ResidueField (Localization.AtPrime p)) (c i k) *
        (b j : ι → IsLocalRing.ResidueField (Localization.AtPrime p)) k) =
      algebraMap R (IsLocalRing.ResidueField (Localization.AtPrime p)) d * b.repr (b j) i := by
  classical
  let K := IsLocalRing.ResidueField (Localization.AtPrime p)
  let e := algebraMap R K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let f (i : η) := (b.coord i).comp r
  let a : η × ι → K := fun w ↦ f w.1 (Pi.basisFun K ι w.2)
  obtain ⟨d, hd, c, hc⟩ := exists_common_denominator_residueField p a
  refine ⟨d, hd, fun i k ↦ c (i, k), fun i j ↦ ?_⟩
  calc
    (∑ k, e (c (i, k)) * (b j : ι → K) k) =
        e d * ∑ k, f i (Pi.basisFun K ι k) * (b j : ι → K) k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [hc (i, k)]
      exact mul_assoc _ _ _
    _ = e d * f i (b j : ι → K) := congrArg (fun z ↦ e d * z) (linearForm_pi_eq_sum _ _)
    _ = e d * b.repr (b j) i := by
      change e d * b.repr (r (b j : ι → K)) i = _
      rw [show r (b j : ι → K) = b j from LinearMap.congr_fun hr (b j)]

end QtSelection.Geometry.Cohomology
