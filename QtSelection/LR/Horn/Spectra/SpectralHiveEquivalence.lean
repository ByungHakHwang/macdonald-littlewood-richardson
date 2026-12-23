import QtSelection.LR.Horn.Spectra.IntegralLRSpectralRealization
import QtSelection.LR.Horn.Spectra.IntegralSpectralTableau
import QtSelection.LR.Horn.Spectra.HiveScalarShift
import QtSelection.LR.Horn.Spectra.ScalarShift

/-!
# The spectral and hive boundary equivalences

Hermitian spectra at bounded integral partitions are exactly the
positive LR boundaries. Padded positive semidefinite spectra are
exactly the real positive hive boundaries with the same padding.
-/

noncomputable section

open QtSelection.LR QtSelection.LR.Cone

namespace QtSelection.LR.Horn

/-- Bounded integral spectra are realized precisely when their LR
coefficient is positive. -/
theorem hermitianSpectra_diagramSpectrum_iff_coefficient_pos {n : ℕ} (D E F : YoungDiagram)
    (hD : D.colLen 0 ≤ n) (hE : E.colLen 0 ≤ n) (hF : F.colLen 0 ≤ n) :
    HermitianSpectra (diagramSpectrum (n := n) D) (diagramSpectrum E) (diagramSpectrum F) ↔
      0 < coefficient D E F :=
  ⟨coefficient_pos_of_integral_hermitianSpectra hD hE hF,
    integralHornRealization n D E F hD hE hF⟩

/-- The exact integral equivalence holds also in the two-block form,
where the input partitions can have different height bounds. -/
theorem twoBlockSpectra_diagramSpectrum_iff_coefficient_pos {p q : ℕ} (D E F : YoungDiagram)
    (hD : D.colLen 0 ≤ p) (hE : E.colLen 0 ≤ q) (hF : F.colLen 0 ≤ p+q) :
    TwoBlockSpectra (diagramSpectrum (n := p) D) (diagramSpectrum (n := q) E) (diagramSpectrum F) ↔
      0 < coefficient D E F :=
  ⟨twoBlockIntegralSpectralNecessity p q D E F hD hE hF,
    twoBlockIntegralSpectralRealization p q D E F hD hE hF⟩

/-- For nonnegative inputs, Hermitian spectral realization is equivalent
to the positive hive condition in the same rank. -/
theorem hermitianSpectra_iff_mem_positiveBoundary_of_nonnegative {n : ℕ} {a b c : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    HermitianSpectra a b c ↔ (a,b,c) ∈ positiveBoundary n :=
  ⟨hermitianSpectra_mem_positiveBoundary_of_integralAsymptotic (integralHornAsymptoticNecessity n) ha hb,
    hermitianSpectra_of_mem_positiveBoundary (integralHornRealization n)⟩

/-- Arbitrary real Hermitian boundaries are exactly those of normalized
real hives. Scalar shifts handle signed inputs without changing feasibility. -/
theorem hermitianSpectra_iff_nonempty_hiveFibre {n : ℕ} (a b c : Fin n → ℝ) :
    HermitianSpectra a b c ↔ Nonempty (Hive.Fibre (a,b,c)) := by
  let s := ∑ i, |a i|
  let t := ∑ i, |b i|
  have hNonneg (u : Fin n → ℝ) (i : Fin n) : 0 ≤ u i + ∑ j, |u j| := by
    have h := Finset.single_le_sum (f := fun j ↦ |u j|) (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)
    linarith [neg_abs_le (u i)]
  have ha : ∀ i, 0 ≤ a i+s := hNonneg a
  have hb : ∀ i, 0 ≤ b i+t := hNonneg b
  calc
    HermitianSpectra a b c ↔
        HermitianSpectra (fun i ↦ a i+s) (fun i ↦ b i+t) (fun i ↦ c i+(s+t)) := by
      refine ⟨fun h ↦ hermitianSpectra_add_scalars h s t, fun h ↦ ?_⟩
      have hBack := hermitianSpectra_add_scalars h (-s) (-t)
      have hOut : (fun i ↦ c i + (s+t) + (-s + -t)) = c := by
        funext i
        ring
      simpa only [add_neg_cancel_right, hOut] using hBack
    _ ↔ (fun i ↦ a i+s, fun i ↦ b i+t, fun i ↦ c i+(s+t)) ∈ positiveBoundary n :=
      hermitianSpectra_iff_mem_positiveBoundary_of_nonnegative ha hb
    _ ↔ Nonempty (Hive.Fibre (fun i ↦ a i+s, fun i ↦ b i+t, fun i ↦ c i+(s+t))) :=
      ⟨fun h ↦ (mem_positiveBoundary_iff.mp h).1, fun h ↦ mem_positiveBoundary_iff.mpr ⟨h,ha,hb⟩⟩
    _ ↔ _ := (Hive.nonempty_fibre_scalarShift_iff a b c s t).symm

/-- For real lists of any two lengths, positive semidefinite spectral
realization is equivalent to membership of the padded hive boundary
in the positive hive cone. -/
theorem twoBlockSpectra_iff_mem_positiveBoundary {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (c : Fin (p+q) → ℝ) :
    TwoBlockSpectra a b c ↔ (padSpectrum a, padSpectrum b, c) ∈ positiveBoundary (p+q) := by
  refine ⟨fun h ↦ ?_, twoBlockHiveToSpectral p q a b c⟩
  obtain ⟨ha,hb,_⟩ := twoBlockSpectra_nonnegative h
  exact (hermitianSpectra_iff_mem_positiveBoundary_of_nonnegative
    (padSpectrum_nonneg a ha) (padSpectrum_nonneg b hb)).mp (hermitianSpectra_of_twoBlockSpectra h)

end QtSelection.LR.Horn
