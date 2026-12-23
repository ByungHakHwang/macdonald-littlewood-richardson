import QtSelection.Geometry.Character.ActualPointConormal
import QtSelection.Geometry.HamiltonianFlow.RegularHamiltonianTangency

/-!
# The regular Hamiltonian equation on the actual ambient triple chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas MonomialChart.Representable TraceBridge SymplecticReduction
open Character (hilbertTripleChartLeft hilbertTripleChartRight hilbertTripleChartOutput)
open Algebra.TensorProduct

universe u

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {K : Type u} [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))

local notation "𝒜" => TripleChartRing K D E F
local notation "L" => (hilbertTripleChartLeft (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "R" => (hilbertTripleChartRight (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))
local notation "O" => (hilbertTripleChartOutput (K := K) (A := CoordinateRing K (ferrersWords D))
  (B := CoordinateRing K (ferrersWords E)) (C := CoordinateRing K (ferrersWords F)))

/-- The terms in the three signed trace forms, indexed by the paired matrix entries. -/
abbrev TripleWedgeIndex (n m : ℕ) :=
  (((ULift.{u} (Fin n)) × (ULift.{u} (Fin n))) ⊕ ((ULift.{u} (Fin m)) × (ULift.{u} (Fin m)))) ⊕
    ((ULift.{u} (Fin (n + m))) × (ULift.{u} (Fin (n + m))))

/-- The input trace forms have positive sign and the output trace form has negative sign. -/
def tripleWedgeSign : TripleWedgeIndex.{u} n m → 𝒜 := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- The first coordinates in the signed regular trace two-form. -/
def tripleWedgeX : TripleWedgeIndex.{u} n m → 𝒜 := Sum.elim
  (Sum.elim (fun i ↦ L (coordinateX (ferrersWords D) i.1 i.2))
    (fun i ↦ R (coordinateX (ferrersWords E) i.1 i.2)))
  (fun i ↦ O (coordinateX (ferrersWords F) i.1 i.2))

/-- The second coordinates in the signed regular trace two-form, with transposed indices. -/
def tripleWedgeY : TripleWedgeIndex.{u} n m → 𝒜 := Sum.elim
  (Sum.elim (fun i ↦ L (coordinateY (ferrersWords D) i.2 i.1))
    (fun i ↦ R (coordinateY (ferrersWords E) i.2 i.1)))
  (fun i ↦ O (coordinateY (ferrersWords F) i.2 i.1))

/-- The three pointed derivations of the ambient triple chart. -/
def tripleFerrersPointDerivationEquiv (e : 𝒜 →ₐ[K] K) :
    PointDerivation e ≃ₗ[K] unionGraphChartAmbientTangent L R O e :=
  (tensorPointDerivationEquiv e).trans
    ((tensorPointDerivationEquiv (e.comp includeLeft)).prodCongr (LinearEquiv.refl _ _))

@[simp] theorem tripleFerrersPointDerivationEquiv_apply (e : 𝒜 →ₐ[K] K) (v : PointDerivation e) :
    tripleFerrersPointDerivationEquiv D E F e v = unionGraphChartTangentMap L R O e v := rfl

private theorem pointedChartTraceForm_eq_sum_wedge
    {ι : Type u} [Fintype ι] [DecidableEq ι] {W : ι → ℕ × ℕ}
    (e : CoordinateRing K W →ₐ[K] K) (v w : PointDerivation e) :
    pointedChartTraceForm e v w = ∑ i, ∑ j,
      (v (coordinateX W i j) * w (coordinateY W j i) -
        w (coordinateX W i j) * v (coordinateY W j i)) := by
  rw [pointedChartTraceForm_apply]
  simp only [traceForm_apply, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply,
    ← Finset.sum_sub_distrib]
  rfl

/-- The regular contraction represents exactly the ambient signed trace form
at all rational points in the triple chart. -/
theorem pointedExactWedgeForm_tripleWedge_eq (e : 𝒜 →ₐ[K] K) (v w : PointDerivation e) :
    pointedExactWedgeForm e (tripleWedgeSign (K := K) D E F) (tripleWedgeX (K := K) D E F) (tripleWedgeY (K := K) D E F) v w =
      unionGraphChartSignedPairing L R O e
        (tripleFerrersPointDerivationEquiv D E F e v) (tripleFerrersPointDerivationEquiv D E F e w) := by
  simp only [pointedExactWedgeForm, tripleWedgeSign, tripleWedgeX, tripleWedgeY,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, map_one, map_neg,
    one_mul, neg_mul, unionGraphChartSignedPairing,
    signedTriplePairing_apply, tripleFerrersPointDerivationEquiv_apply, unionGraphChartTangentMap_apply,
    pointedChartTraceForm_eq_sum_wedge, restrictPointDerivation_apply]
  simp_rw [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- At every rational point, the regular signed trace form is nondegenerate. -/
theorem tripleWedge_nondegenerate (e : 𝒜 →ₐ[K] K) (w : PointDerivation e)
    (hW : ∀ v : PointDerivation e,
      pointedExactWedgeForm e (tripleWedgeSign (K := K) D E F) (tripleWedgeX (K := K) D E F) (tripleWedgeY (K := K) D E F) v w = 0) :
    w = 0 := by
  let τ := tripleFerrersPointDerivationEquiv D E F e
  have hPair : (unionGraphChartSignedPairing L R O e).Nondegenerate :=
    signedTriplePairing_nondegenerate
      (pointedChartTraceForm_isAlt (e.comp L)) (pointedChartTraceForm_isAlt (e.comp R))
      (pointedChartTraceForm_isAlt (e.comp O))
      (pointedChartTraceForm_nondegenerate (e.comp L)) (pointedChartTraceForm_nondegenerate (e.comp R))
      (pointedChartTraceForm_nondegenerate (e.comp O))
  apply τ.injective
  rw [map_zero]
  exact hPair.2 (τ w) fun a ↦ by
    obtain ⟨v, rfl⟩ := τ.surjective a
    exact (pointedExactWedgeForm_tripleWedge_eq D E F e v w).symm.trans (hW v)

end QtSelection.Geometry.HamiltonianFlow
