import QtSelection.Geometry.Punctual.ChartBaseMatchingForward
import QtSelection.Geometry.Punctual.ChartMatchingDescent

/-!
# Matching on the affine disjoint union graph
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R (n + m))
local notation "left" => (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)
local notation "right" => (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

/-- For disjoint embedded input families, ordered matching vanishes exactly
when the output is their actual union. The affine base may be nonreduced. -/
theorem orderedChartMatchingIdeal_eq_bot_iff_disjointUnion (hn : 0 < n) (hm : 0 < m)
    (hLeft : Function.Injective left) (hRight : Function.Injective right)
    (hc : IsCoprime (F).ideal (G).ideal) :
    orderedChartMatchingIdeal K D E L R = ⊥ ↔ H = (F).disjointUnion G hc := by
  rw [orderedChartMatchingIdeal_eq_bot_iff]
  constructor
  · rintro ⟨f, hf, _⟩
    exact chartFamily_eq_disjointUnion_of_orderedChartMatching K D E L R hn hm hLeft hRight f hf hc
  · intro hUnion
    obtain ⟨f, hf⟩ := exists_orderedChartMatching_of_chartFamily_eq_disjointUnion K D E L R hn hm
      (Nat.add_pos_left hn m) hc hUnion
    refine ⟨f, hf, fun g hg ↦ ?_⟩
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := orderedChartFiberEval_surjective K L R x
    exact DFunLike.congr_fun (hg.trans hf.symm) p

end QtSelection.Geometry.MonomialChart.Atlas
