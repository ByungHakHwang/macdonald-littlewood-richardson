import QtSelection.LR.Horn.SpectralHiveNecessity
import QtSelection.LR.Horn.Spectra.DiagramFlagHighestWeight
import QtSelection.LR.Horn.Spectra.DiagramFlagTensorDecomposition
import QtSelection.LR.Horn.Spectra.RessayreMultiplicityOneCriterion
import QtSelection.LR.Horn.Spectra.SpectralBoundaryDualFunctional

/-!
# Littlewood–Richardson positivity of a realized boundary

A nonnegative integral Hermitian sum gives a highest functional on a
stretched tensor flag representation. The simple constituent supporting
this functional has the prescribed output diagram, so its LR coefficient
is positive. Saturation then recovers the undilated diagram triple.
-/

noncomputable section

open scoped Matrix MonoidAlgebra
open TauCeti QtSelection.LR

namespace QtSelection.LR.Horn

private theorem eq_bot_of_height_zero {D : YoungDiagram} (h : D.colLen 0 ≤ 0) : D = ⊥ := by
  apply YoungDiagram.ext
  apply Finset.card_eq_zero.mp
  exact (YoungDiagram.card_eq_sum_range_rowLen D h).trans (Finset.sum_range_zero _)

/-- Every realized integral nonnegative boundary has a positive tableau
coefficient at some positive common stretch. -/
theorem integralHornAsymptoticNecessity (n : ℕ) : IntegralHornAsymptoticNecessity n := by
  cases n with
  | zero =>
    intro D E F hD hE hF _
    obtain rfl := eq_bot_of_height_zero hD
    obtain rfl := eq_bot_of_height_zero hE
    obtain rfl := eq_bot_of_height_zero hF
    refine ⟨1,Nat.one_pos,(coefficient_stretch_pos_iff Nat.one_pos ⊥ ⊥ ⊥).mpr ?_⟩
    rw [coefficient_bot_left]
    simp
  | succ n =>
    intro D E F hD hE hF hSpec
    obtain ⟨d,hd,f,hf,hLower,hDiag⟩ :=
      exists_highestDiagramFlagDual_of_integral_hermitianSpectra D E F hD hE hSpec
    let A := stretch d D
    let B := stretch d E
    let C := stretch d F
    let hA := colLen_zero_stretch_le hd hD
    let hB := colLen_zero_stretch_le hd hE
    let hC := colLen_zero_stretch_le hd hF
    obtain ⟨r,label,⟨e⟩,_⟩ := exists_diagramFlag_tensor_decomposition hA hB
    obtain ⟨ν,hCoeff,q,hq,hCov⟩ := exists_simpleSummand_dual_eigen hA hB label e f hf
    have hEq : YoungDiagram.ofPartition ν.val = C := by
      refine diagram_eq_of_flagRepresentation_dual_highest ν.property hC q hq ?_ ?_
      · intro L hL hDL
        exact fun v ↦ (hCov L 1 (fun w ↦ by simpa only [one_mul] using hLower L hL hDL w) v).trans (one_mul _)
      · intro x hx
        exact hCov (Matrix.diagonal x) _ (hDiag x hx)
    refine ⟨d,hd,?_⟩
    change 0 < coefficient A B C
    rw [← hEq]
    exact hCoeff

/-- The realized integral Hermitian boundary has a positive tableau
coefficient at the given scale. -/
theorem coefficient_pos_of_integral_hermitianSpectra {n : ℕ} {D E F : YoungDiagram}
    (hD : D.colLen 0 ≤ n) (hE : E.colLen 0 ≤ n) (hF : F.colLen 0 ≤ n)
    (hSpec : HermitianSpectra (diagramSpectrum (n := n) D) (diagramSpectrum E) (diagramSpectrum F)) :
    0 < coefficient D E F := by
  obtain ⟨d,hd,hCoeff⟩ := integralHornAsymptoticNecessity n D E F hD hE hF hSpec
  exact (coefficient_stretch_pos_iff hd D E F).mp hCoeff

theorem twoBlockIntegralSpectralNecessity (p q : ℕ) : TwoBlockIntegralSpectralNecessity p q :=
  twoBlockIntegralSpectralNecessity_of_asymptotic (integralHornAsymptoticNecessity (p+q))

theorem twoBlockSpectralToHive (p q : ℕ) : TwoBlockSpectralToHive p q :=
  twoBlockSpectralToHive_of_integralAsymptotic (integralHornAsymptoticNecessity (p+q))

/-- Once the Schubert intersection formula is available, the
multiplicity-one Horn tests suffice for all integral boundaries. -/
theorem ressayreSufficiency_of_intersectionFormula {p q : ℕ}
    (hFormula : TopDegreeSchubertIntersectionFormula (p+q)) : RessayreSufficiency p q :=
  (ressayreSufficiency_iff_integralSpectralNecessity hFormula).mpr (twoBlockIntegralSpectralNecessity p q)

end QtSelection.LR.Horn
