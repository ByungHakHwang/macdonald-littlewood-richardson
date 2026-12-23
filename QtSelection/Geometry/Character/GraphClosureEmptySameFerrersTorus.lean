import QtSelection.Geometry.Character.DiagonalPointConormal
import QtSelection.Geometry.Character.GraphClosureEmptySameFerrersDiagonal
import QtSelection.Geometry.Character.TripleChartTorus

/-!
# Simultaneous torus action on the affine diagonal of the empty-input graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Algebra.TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable

universe u

set_option maxHeartbeats 1000000

variable (K : Type u) [Field K] {n : ℕ} (D : FerrersIndex.{u} n) (a b : Kˣ)

local notation "A" => CoordinateRing K (ferrersWords D)
local notation "R" => PairRing K D D
local notation "σ" => chartScaleEquiv (w := ferrersWords D) a b
local notation "m" => (lmul' K : R →ₐ[K] A)

/-- The same torus element acts on both Ferrers coordinate rings of the pair. -/
def emptyInputSameFerrersPairScale : R ≃ₐ[K] R := Algebra.TensorProduct.congr (σ) (σ)

local notation "τ" => emptyInputSameFerrersPairScale K D a b

/-- The simultaneous torus action commutes with the first factor map. -/
theorem emptyInputSameFerrersPairScale_left :
    (τ).toAlgHom.comp (includeLeft : A →ₐ[K] R) = includeLeft.comp (σ).toAlgHom :=
  (map_comp_includeLeft _ _).trans rfl

/-- The simultaneous torus action commutes with the second factor map. -/
theorem emptyInputSameFerrersPairScale_right :
    (τ).toAlgHom.comp (includeRight : A →ₐ[K] R) = includeRight.comp (σ).toAlgHom :=
  (map_comp_includeRight _ _).trans rfl

/-- The ring map defining the actual affine diagonal intertwines the
pair action and the single Ferrers chart action. -/
theorem emptyInputSameFerrersPairScale_multiplication :
    (m).comp (τ).toAlgHom = (σ).toAlgHom.comp m :=
  diagonalPointTensorEquiv_comp_mul (σ)

/-- The affine diagonal of the graph intertwines the indicated scheme
automorphisms induced by the same torus element. -/
@[reassoc]
theorem emptyInputSameFerrersDiagonalChart_torus :
    Spec.map (CommRingCat.ofHom (σ).toRingHom) ≫ emptyInputSameFerrersDiagonalChart K D =
      emptyInputSameFerrersDiagonalChart K D ≫ Spec.map (CommRingCat.ofHom (τ).toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun f ↦ Spec.map (CommRingCat.ofHom («R» := R) (S := A) f)) (RingHom.ext fun x ↦ ?_)
  exact (DFunLike.congr_fun (emptyInputSameFerrersPairScale_multiplication K D a b) x).symm

/-- A fixed affine point on the single Ferrers chart gives a fixed point of
the ambient pair when evaluated through the affine graph diagonal. -/
theorem emptyInputSameFerrersPairScale_fixesDiagonalPoint (e : A →ₐ[K] K)
    (he : e.comp (σ).toAlgHom = e) : (e.comp m).comp (τ).toAlgHom = e.comp m :=
  diagonalPointTensorEquiv_fixesPoint e (σ) he

end QtSelection.Geometry.Character
