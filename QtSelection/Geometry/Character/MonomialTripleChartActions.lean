import QtSelection.Algebra.TensorProductSemiconj
import QtSelection.Geometry.Character.MonomialTripleChartBaseChange
import QtSelection.Geometry.Character.MonomialFiberOfCardActions
import QtSelection.Geometry.Character.OrderedChartBaseChangeActions

/-!
# Native coefficient actions at the monomial triple point
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Punctual Replication
open Column (monomialIsospectralFiberRingOfCardEquiv)

set_option synthInstance.maxHeartbeats 100000

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower tripleChartOutput_isScalarTower
attribute [local instance] monomialTripleBaseChangeHilbertInputRing monomialTripleBaseChangeHilbertInputAlgebra
  monomialTripleBaseChangeHilbertTripleRing monomialTripleBaseChangeHilbertTripleAlgebra
  monomialTripleBaseChangePointAlgebra monomialTripleBaseChangeLeftPointAlgebra monomialTripleBaseChangeMiddlePointAlgebra
  monomialTripleBaseChangeOutputPointAlgebra monomialTripleBaseChangeLeftPointTower monomialTripleBaseChangeMiddlePointTower
  monomialTripleBaseChangeOutputPointTower monomialTripleBaseChangeOrderedInputRing monomialTripleBaseChangeOrderedInputAlgebra
  monomialTripleBaseChangeOrderedTripleRing monomialTripleBaseChangeOrderedTripleAlgebra
  monomialTripleBaseChangeSpecializedInputRing monomialTripleBaseChangeSpecializedInputAlgebra
  monomialTripleBaseChangeSpecializedTripleRing monomialTripleBaseChangeSpecializedTripleAlgebra
  monomialTripleBaseChangeFibreInputRing monomialTripleBaseChangeFibreInputAlgebra
  monomialTripleBaseChangeFibreTripleRing monomialTripleBaseChangeFibreTripleAlgebra

variable (K : Type) [Field K] {n m : ℕ} (D E F : YoungDiagram)
  (hD : D.card = n) (hE : E.card = m) (hF : F.card = n + m)

local notation "L" => monomialFerrersIndexOfCard D hD
local notation "M" => monomialFerrersIndexOfCard E hE
local notation "N" => monomialFerrersIndexOfCard F hF
local notation "R" => TripleChartRing K L M N
local notation "CL" => CoordinateRing K (ferrersWords L)
local notation "CM" => CoordinateRing K (ferrersWords M)
local notation "CN" => CoordinateRing K (ferrersWords N)
local notation "A" => orderedChartFiberRing K L R
local notation "B" => orderedChartFiberRing K M R
local notation "C" => orderedChartFiberRing K N R
local notation "T" => (A ⊗[R] B) ⊗[R] C
local notation "F₁" => monomialIsospectralFiberRing K D
local notation "F₂" => monomialIsospectralFiberRing K E
local notation "F₃" => monomialIsospectralFiberRing K F
local notation "W" => (F₁ ⊗[K] F₂) ⊗[K] F₃
local notation "ext" => monomialOrderedTripleChartBaseChange K D E F hD hE hF

private abbrev nativeRelabel (μ : YoungDiagram) (g : Equiv.Perm (OrderedLabel.{0} μ.card)) :
    monomialIsospectralFiberRing K μ →ₐ[K] monomialIsospectralFiberRing K μ :=
  @orderedChartFiberRelabel K _ μ.card (diagramFerrersIndex μ) K _ (monomialChartPointAlgebra K μ) g

/-- The order labels of the common output are the two named input blocks
with the three cardinality identifications applied. -/
def monomialTripleConsecutiveLabelEquiv :
    OrderedLabel.{0} D.card ⊕ OrderedLabel.{0} E.card ≃ OrderedLabel.{0} F.card :=
  (((monomialLabelOfCardEquiv D hD).symm.sumCongr (monomialLabelOfCardEquiv E hE).symm).trans
    (orderedLabelConsecutiveEquiv n m)).trans (monomialLabelOfCardEquiv F hF)

/-- The actual label operation on the three specialized fibre factors. -/
def monomialTripleChartFibreRelabel (g : OrderedMatchingPerm.{0} n m) : W →ₐ[K] W :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.map (nativeRelabel K D ((monomialLabelOfCardEquiv D hD).permCongr g.1))
      (nativeRelabel K E ((monomialLabelOfCardEquiv E hE).permCongr g.2)))
    (nativeRelabel K F ((monomialLabelOfCardEquiv F hF).permCongr (orderedTripleLabelBlock g)))

set_option maxHeartbeats 1800000 in
/-- The actual ordered chart label action specializes to the three named
fibre label actions. -/
theorem monomialOrderedTripleChartBaseChange_relabel (hn : 0 < n) (hm : 0 < m) (g : OrderedMatchingPerm.{0} n m)
    (k : K) (x : T) :
    ext (k ⊗ₜ[R] orderedTripleChartRelabel K L M N R hn hm (Nat.add_pos_left hn m) g x) =
      monomialTripleChartFibreRelabel K D E F hD hE hF g (ext (k ⊗ₜ[R] x)) := by
  refine Algebra.tmul_semiconj_of_tmul ext (orderedTripleChartRelabel K L M N R hn hm (Nat.add_pos_left hn m) g)
    (monomialTripleChartFibreRelabel K D E F hD hE hF g) k (fun x y w ↦ ?_) x
  simp only [orderedTripleChartRelabel, orderedChartMatchingRelabel, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, monomialOrderedTripleChartBaseChange_tmul,
    orderedChartFiberRelabelEquiv, AlgEquiv.ofAlgHom_apply, orderedChartFiberCoefficientBaseChange_relabel,
    monomialTripleChartFibreRelabel]
  rw [monomialFiberOfCardEquiv_relabel K D hD (hD.symm ▸ hn), monomialFiberOfCardEquiv_relabel K E hE (hE.symm ▸ hm),
    monomialFiberOfCardEquiv_relabel K F hF (hF.symm ▸ Nat.add_pos_left hn m)]
  rfl

/-- The actual torus operation on the three specialized fibre factors. -/
def monomialTripleChartFibreScale (a b : Kˣ) : W →ₐ[K] W :=
  Algebra.TensorProduct.map
    (Algebra.TensorProduct.map (monomialIsospectralFiberScale K D a b) (monomialIsospectralFiberScale K E a b))
    (monomialIsospectralFiberScale K F a b)

set_option maxHeartbeats 1800000 in
/-- A moving coefficient torus fixing the point specializes to the three
actual monomial-fibre torus actions. -/
theorem monomialOrderedTripleChartBaseChange_scale
    (a b : Kˣ) (σ : R →+* R)
    (hl : σ.comp (algebraMap CL R) = (algebraMap CL R).comp (chartScale K (ferrersWords L) a b).toRingHom)
  (hm : σ.comp (algebraMap CM R) = (algebraMap CM R).comp (chartScale K (ferrersWords M) a b).toRingHom)
  (hr : σ.comp (algebraMap CN R) = (algebraMap CN R).comp (chartScale K (ferrersWords N) a b).toRingHom)
    (hPoint : ∀ r, algebraMap R K (σ r) = algebraMap R K r) (k : K) (x : T) :
    ext (k ⊗ₜ[R] orderedTripleChartScaleOver K L M N R a b σ hl hm hr x) =
      monomialTripleChartFibreScale K D E F a b (ext (k ⊗ₜ[R] x)) := by
  refine Algebra.tmul_semiconj_of_tmul ext (orderedTripleChartScaleOver K L M N R a b σ hl hm hr)
    (monomialTripleChartFibreScale K D E F a b) k (fun x y w ↦ ?_) x
  simp only [orderedTripleChartScaleOver_tmul, orderedChartInputScaleOver_tmul,
    monomialOrderedTripleChartBaseChange_tmul, monomialTripleChartFibreScale, Algebra.TensorProduct.map_tmul]
  rw [orderedChartFiberCoefficientBaseChange_scale K L R K a b σ hl
      (monomialChartPointOfCard_scaleFixed K D hD a b) hPoint,
    orderedChartFiberCoefficientBaseChange_scale K M R K a b σ hm
      (monomialChartPointOfCard_scaleFixed K E hE a b) hPoint,
    orderedChartFiberCoefficientBaseChange_scale K N R K a b σ hr
      (monomialChartPointOfCard_scaleFixed K F hF a b) hPoint,
    monomialFiberOfCardEquiv_scale K D hD, monomialFiberOfCardEquiv_scale K E hE,
    monomialFiberOfCardEquiv_scale K F hF]

end QtSelection.Geometry.Character
