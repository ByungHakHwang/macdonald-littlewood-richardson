import QtSelection.Geometry.Character.OrderedChartFiberOverlapDual
import QtSelection.Geometry.Punctual.MatchingQuotientBaseChange
import QtSelection.Geometry.Punctual.OrderedChartQuotient
import QtSelection.Geometry.Punctual.DisjointSignIdeal

/-!
# Ordered matching relations with one nonempty input

When only one input remains, the ordered input and output use the same
labels. Over any coefficient quotient, vanishing of the matching relations
is equivalent to equality of the two affine Hilbert families.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Character Punctual Representable QuadraticChart

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "C" => orderedChartFiberRing K L R
local notation "inputEval" => orderedChartFiberEval K D R
local notation "outputEval" => orderedChartFiberEval K L R
set_option hygiene true

variable (K : Type u) [Field K] {n : ℕ} (D L : FerrersIndex.{u} n)
  (R : Type u) [CommRing R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]

/-- The output relations evaluated on the single ordered input algebra. -/
def singleOrderedChartMatchingIdeal : Ideal A :=
  (RingHom.ker (outputEval).toRingHom).map (inputEval).toRingHom

/-- Relabelling the single input preserves the matching relations. -/
theorem singleOrderedChartMatchingIdeal_map_relabel (hn : 0 < n)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (singleOrderedChartMatchingIdeal K D L R).map (orderedChartFiberRelabel K D R σ).toRingHom =
      singleOrderedChartMatchingIdeal K D L R := by
  let e := renameEquiv R (Equiv.prodCongr σ (Equiv.refl Bool))
  have he (D' : FerrersIndex.{u} n) [Algebra (CoordinateRing K (ferrersWords D')) R] :
      (orderedChartFiberEval K D' R).comp e.toAlgHom =
        (orderedChartFiberRelabel K D' R σ).comp (orderedChartFiberEval K D' R) :=
    orderedChartFiberEval_comp_relabel K D' R σ
  let I := RingHom.ker (outputEval).toRingHom
  have hMem (z : MvPolynomial (OrderedLabel.{u} n × Bool) R) : e z ∈ I ↔ z ∈ I := by
    change (outputEval) (e z) = 0 ↔ (outputEval) z = 0
    have hx : (outputEval) (e z) = orderedChartFiberRelabel K L R σ ((outputEval) z) :=
      DFunLike.congr_fun (he L) z
    rw [hx]
    exact map_eq_zero_iff _ (orderedChartFiberRelabelEquiv K L R hn σ).injective
  have hKer : I.map e.toRingHom = I := by
    ext z
    obtain ⟨x, rfl⟩ := e.surjective z
    constructor
    · intro hz
      obtain ⟨y, hy, hxy⟩ := Ideal.mem_image_of_mem_map_of_surjective e.toRingHom e.surjective hz
      change e y = e x at hxy
      exact (hMem x).2 (e.injective hxy ▸ hy)
    · intro hz
      exact Ideal.mem_map_of_mem e.toRingHom ((hMem x).1 hz)
  change (I.map (inputEval).toRingHom).map (orderedChartFiberRelabel K D R σ).toRingHom =
    I.map (inputEval).toRingHom
  calc
    _ = (I.map e.toRingHom).map (inputEval).toRingHom := by
      rw [Ideal.map_map, Ideal.map_map]
      congr 1
      exact congrArg AlgHom.toRingHom (he D).symm
    _ = _ := by rw [hKer]

section Family

variable [CharZero K] [IsAlgClosed K] [Algebra K R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R n)

/-- The matching ideal vanishes exactly when the two actual affine families coincide. -/
theorem singleOrderedChartMatchingIdeal_eq_bot_iff (hn : 0 < n) :
    singleOrderedChartMatchingIdeal K D L R = ⊥ ↔ H = F := by
  constructor
  · intro h
    obtain ⟨f, hf, _⟩ := (orderedRelationMap_eq_bot_iff_existsUnique_descent
      (inputEval) (outputEval) (orderedChartFiberEval_surjective K L R)).mp h
    let i : OrderedLabel.{u} n := ⟨⟨0, hn⟩⟩
    have hLabel : f.comp (orderedChartFiberLabelEval K L R i) = orderedChartFiberLabelEval K D R i := by
      apply MvPolynomial.algHom_ext
      intro v
      cases v
      · simpa only [AlgHom.comp_apply, orderedChartFiberEval, orderedChartFiberLabelEval, aeval_X] using
          DFunLike.congr_fun hf (X (i, false))
      · simpa only [AlgHom.comp_apply, orderedChartFiberEval, orderedChartFiberLabelEval, aeval_X] using
          DFunLike.congr_fun hf (X (i, true))
    apply AffineFamily.eq_of_ideal_le H F
    intro z hz
    have hH : RingHom.ker (orderedChartFiberLabelEval K L R i).toRingHom = (H).ideal :=
      orderedChartFiberLabelEval_ker K L hn R i
    have hF : RingHom.ker (orderedChartFiberLabelEval K D R i).toRingHom = (F).ideal :=
      orderedChartFiberLabelEval_ker K D hn R i
    rw [← hH] at hz
    rw [← hF]
    change orderedChartFiberLabelEval K L R i z = 0 at hz
    change orderedChartFiberLabelEval K D R i z = 0
    rw [← hLabel, AlgHom.comp_apply, hz, map_zero]
  · intro h
    have hOverlap : Spec.algebraMap D₀ R ≫ ferrersChartInclusion K hn D =
        Spec.algebraMap L₀ R ≫ ferrersChartInclusion K hn L := by
      have hD := chartAffineFamily_toFerrers hn D (IsScalarTower.toAlgHom K D₀ R)
      have hL := chartAffineFamily_toFerrers hn L (IsScalarTower.toAlgHom K L₀ R)
      exact hD.symm.trans ((congrArg (familyToFerrers (S := K) hn) h.symm).trans hL)
    let e := orderedChartFiberOverlapEquiv K D L hn R hOverlap
    have he : e.toAlgHom.comp (outputEval) = (inputEval) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact (congrArg e (aeval_X (orderedChartFiberCoordinate K L R) i)).trans
        ((orderedChartFiberOverlapEquiv_coordinate K D L hn R hOverlap i).trans
          (aeval_X (orderedChartFiberCoordinate K D R) i).symm)
    rw [singleOrderedChartMatchingIdeal, Ideal.map_eq_bot_iff_le_ker]
    intro z hz
    change (outputEval) z = 0 at hz
    change (inputEval) z = 0
    rw [← he, AlgHom.comp_apply, hz, map_zero]

end Family

section CoefficientQuotient

variable (J : Ideal R)

local notation "T" => R ⧸ J
local notation "P" => MvPolynomial (OrderedLabel n × Bool) R
local notation "P₁" => MvPolynomial (OrderedLabel n × Bool) T
local notation "q" => Ideal.Quotient.mk J
local notation "qP" => Ideal.Quotient.mk (J.map (algebraMap R P))
local notation "qA" => Ideal.Quotient.mk (J.map (algebraMap R A))
local notation "qC" => Ideal.Quotient.mk (J.map (algebraMap R C))
local notation "eP" => (quotientEquivQuotientMvPolynomial J : P₁ ≃ₐ[R] (P ⧸ J.map (algebraMap R P)))
local notation "eA" => orderedChartFiberQuotientEquiv K D R J
local notation "eC" => orderedChartFiberQuotientEquiv K L R J

private theorem singlePolynomialQuotient_eval (z : P) : (eP) (MvPolynomial.map q z) = qP z := by
  suffices (eP).toRingHom.comp (MvPolynomial.map q) = qP from DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, MvPolynomial.map_C]
    exact (eP).commutes r
  · intro i
    rw [RingHom.comp_apply, MvPolynomial.map_X]
    exact eval₂Hom_X' _ _ _

private theorem singleOrderedChartFiberQuotientEquiv_eval (z : P) :
    (eA) (orderedChartFiberEval K D T (MvPolynomial.map q z)) = qA ((inputEval) z) := by
  suffices (eA).toRingHom.comp ((orderedChartFiberEval K D T).toRingHom.comp (MvPolynomial.map q)) =
      (qA).comp (inputEval).toRingHom from DFunLike.congr_fun this z
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, orderedChartFiberEval, aeval_C]
    exact (eA).commutes r
  · intro i
    simp [orderedChartFiberEval]

/-- Coefficient quotients preserve the actual single-input matching ideal. -/
theorem singleOrderedChartMatchingIdeal_map_quotient :
    (singleOrderedChartMatchingIdeal K D L R).map qA =
      (singleOrderedChartMatchingIdeal K D L T).map (eA).toRingHom := by
  let l := (eA).toRingHom.comp ((orderedChartFiberEval K D T).toRingHom.comp (eP).symm.toRingHom)
  let r := (eC).toRingHom.comp ((orderedChartFiberEval K L T).toRingHom.comp (eP).symm.toRingHom)
  have hl : l.comp qP = (qA).comp (inputEval).toRingHom := by
    apply RingHom.ext
    intro z
    change (eA) (orderedChartFiberEval K D T ((eP).symm (qP z))) = qA ((inputEval) z)
    rw [← singlePolynomialQuotient_eval, AlgEquiv.symm_apply_apply]
    exact singleOrderedChartFiberQuotientEquiv_eval K D R J z
  have hr : r.comp qP = (qC).comp (outputEval).toRingHom := by
    apply RingHom.ext
    intro z
    change (eC) (orderedChartFiberEval K L T ((eP).symm (qP z))) = qC ((outputEval) z)
    rw [← singlePolynomialQuotient_eval, AlgEquiv.symm_apply_apply]
    exact singleOrderedChartFiberQuotientEquiv_eval K L R J z
  have hKer : RingHom.ker r = (RingHom.ker (orderedChartFiberEval K L T).toRingHom).map (eP).toRingHom := by
    rw [show r = (eC).toRingHom.comp ((orderedChartFiberEval K L T).toRingHom.comp (eP).symm.toRingHom) from rfl,
      RingHom.ker_comp_of_injective _ (eC).injective, ← RingHom.comap_ker]
    exact Ideal.comap_symm (eP).toRingEquiv
  let left := (orderedChartFiberEval K D T).toRingHom
  let right := (orderedChartFiberEval K L T).toRingHom
  have hComp : l.comp (eP).toRingHom = (eA).toRingHom.comp left := by
    apply RingHom.ext
    intro z
    exact congrArg (fun p : P₁ ↦ (eA) (orderedChartFiberEval K D T p))
      ((eP).symm_apply_apply z)
  have hMap : ((RingHom.ker right).map (eP).toRingHom).map l =
      ((RingHom.ker right).map left).map (eA).toRingHom :=
    (Ideal.map_map (eP).toRingHom l).trans
      ((congrArg (fun f ↦ (RingHom.ker right).map f) hComp).trans
        (Ideal.map_map left (eA).toRingHom).symm)
  calc
    _ = (RingHom.ker r).map l :=
      matchingIdeal_map_coefficientQuotient (inputEval) (outputEval)
        (orderedChartFiberEval_surjective K L R) J l r hl hr
    _ = _ := (congrArg (fun I ↦ I.map l) hKer).trans hMap

end CoefficientQuotient

section Projected

variable [CharZero K] [IsAlgClosed K] [Algebra K R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R n)

/-- A perfect functional projects the ordered matching ideal onto the exact
coefficient ideal defining the diagonal of the two Hilbert families. -/
theorem singleOrderedChartProjectedMatchingIdeal_eq_containment
    [Module.Finite R A] [Module.Projective R A] (hn : 0 < n) {p : A →ₗ[R] R}
    (hp : SignIdeal.IsPerfect p) :
    SignIdeal.projectedIdeal p (singleOrderedChartMatchingIdeal K D L R) = (F).containmentIdeal H := by
  have hLe (J : Ideal R) :
      SignIdeal.projectedIdeal p (singleOrderedChartMatchingIdeal K D L R) ≤ J ↔ (F).containmentIdeal H ≤ J := by
    have hk : RingHom.ker (orderedChartFiberQuotientEquiv K D R J).toRingHom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot (orderedChartFiberQuotientEquiv K D R J).toRingHom).mp
        (orderedChartFiberQuotientEquiv K D R J).injective
    rw [SignIdeal.projectedIdeal_le_iff_le_map_of_finiteProjective hp,
      ← (show RingHom.ker (Ideal.Quotient.mk (J.map (algebraMap R A))) = _ from Ideal.mk_ker),
      ← Ideal.map_eq_bot_iff_le_ker,
      singleOrderedChartMatchingIdeal_map_quotient,
      Ideal.map_eq_bot_iff_le_ker, hk, le_bot_iff,
      singleOrderedChartMatchingIdeal_eq_bot_iff K D L (R ⧸ J) hn,
      chartAffineFamily_coefficientQuotient K D R hn J, chartAffineFamily_coefficientQuotient K L R hn J,
      AffineFamily.containmentIdeal_le_iff_containsModulo]
    exact ⟨fun h ↦ (congrArg AffineFamily.ideal h).le, AffineFamily.eq_of_ideal_le _ _⟩
  exact le_antisymm ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)

end Projected

end QtSelection.Geometry.MonomialChart.Atlas
