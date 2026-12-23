import QtSelection.Geometry.MonomialChart.Atlas.CycleForm
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Ordered points and the cycle coefficient fibre product

Taking the product of the linear cycle factors gives an ordered-point
morphism to the coefficient space. The fibre product with the Ferrers
coefficient morphism is taken as a scheme; it uses the equations in this
coefficient presentation.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

/-- The label set for an ordered list of `n` points. -/
abbrev OrderedLabel (n : ℕ) := ULift.{u} (Fin n)

/-- Forget the labels of an ordered list of points and retain multiplicities. -/
def orderedCycle {R : Type u} {n : ℕ} (p : OrderedLabel.{u} n → R × R) : Multiset (R × R) :=
  (Finset.univ : Finset (OrderedLabel.{u} n)).val.map p

theorem card_orderedCycle {R : Type u} {n : ℕ} (p : OrderedLabel.{u} n → R × R) :
    (orderedCycle p).card = n := by
  simp [orderedCycle]

/-- The product of the linear cycle factors of an ordered list. -/
def orderedPointForm {R : Type u} [CommRing R] {n : ℕ}
    (p : OrderedLabel.{u} n → R × R) : Polynomial (MvPolynomial Bool R) :=
  CycleForm.cyclePolynomial (orderedCycle p)

theorem orderedPointForm_eq_diagonal {R : Type u} [CommRing R] {n : ℕ}
    (p : OrderedLabel.{u} n → R × R) :
    orderedPointForm p =
      CycleForm.form (Matrix.diagonal (fun i ↦ (p i).1)) (Matrix.diagonal (fun i ↦ (p i).2)) :=
  (CycleForm.form_diagonal_eq_cyclePolynomial _ _).symm

theorem orderedPointForm_map {R T : Type u} [CommRing R] [CommRing T] {n : ℕ}
    (g : R →+* T) (p : OrderedLabel.{u} n → R × R) :
    (orderedPointForm p).map (MvPolynomial.map g) =
      orderedPointForm (fun i ↦ (g (p i).1, g (p i).2)) := by
  rw [orderedPointForm_eq_diagonal, orderedPointForm_eq_diagonal, ← CycleForm.form_map]
  simp only [Matrix.diagonal_map (map_zero g)]

/-- Over a domain the ordered form determines the multiset of points. -/
theorem orderedPointForm_eq_iff {K : Type u} [CommRing K] [IsDomain K] {n : ℕ}
    (p q : OrderedLabel.{u} n → K × K) :
    orderedPointForm p = orderedPointForm q ↔ orderedCycle p = orderedCycle q :=
  CycleForm.cyclePolynomial_injective.eq_iff

variable (S : Type u) [CommRing S]

/-- Coordinates for the two entries of each labelled point. -/
abbrev OrderedCoordinateRing (n : ℕ) := MvPolynomial (OrderedLabel.{u} n × Bool) S

/-- Affine space of ordered plane points. -/
abbrev orderedPointSpace (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (OrderedCoordinateRing S n))

/-- The structural morphism of the ordered point space. -/
def orderedPointToBase (n : ℕ) : orderedPointSpace S n ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (OrderedCoordinateRing S n)))

/-- The coordinate pair of the universal labelled point. -/
def universalOrderedPoint {n : ℕ} (i : OrderedLabel.{u} n) : OrderedCoordinateRing S n ×
    OrderedCoordinateRing S n :=
  (MvPolynomial.X (i, false), MvPolynomial.X (i, true))

/-- The coefficient functions of the product of the universal linear factors. -/
def orderedCycleCoefficientHom (n : ℕ) :
    MvPolynomial (CycleIndex.{u} n) S →ₐ[S] OrderedCoordinateRing S n :=
  MvPolynomial.aeval (fun p ↦ cycleCoefficient p (orderedPointForm (universalOrderedPoint S)))

/-- The morphism that sends an ordered list of points to its cycle coefficients. -/
def orderedCycleMap (n : ℕ) : orderedPointSpace S n ⟶ cycleCoefficientSpace S n :=
  Spec.map (CommRingCat.ofHom (orderedCycleCoefficientHom S n).toRingHom)

@[reassoc]
theorem orderedCycleMap_comp_toBase (n : ℕ) :
    orderedCycleMap S n ≫ cycleCoefficientToBase S n = orderedPointToBase S n :=
  spec_algHom_comp_algebraMap (orderedCycleCoefficientHom S n)

/-- The ordered coefficient fibre product of the plane Hilbert morphism. -/
abbrev orderedCoefficientFiberProduct {n : ℕ} (hn : 0 < n) : Scheme.{u} :=
  Limits.pullback (ferrersCycleMap S hn) (orderedCycleMap S n)

section Points

variable {R : Type u} [CommRing R] [Algebra S R] {n : ℕ}

/-- Evaluation at an ordered list of points over a coefficient algebra. -/
def orderedPointEval (p : OrderedLabel.{u} n → R × R) : OrderedCoordinateRing S n →ₐ[S] R :=
  MvPolynomial.aeval (fun i ↦ if i.2 then (p i.1).2 else (p i.1).1)

/-- The affine base point of the ordered point space determined by a list. -/
def orderedPointOf (p : OrderedLabel.{u} n → R × R) :
    Spec (CommRingCat.of R) ⟶ orderedPointSpace S n :=
  Spec.map (CommRingCat.ofHom (orderedPointEval S p).toRingHom)

/-- Ordered affine points commute with base change. -/
theorem orderedPointOf_natural {T : Type u} [CommRing T] [Algebra S T] (g : R →ₐ[S] T)
    (p : OrderedLabel.{u} n → R × R) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ orderedPointOf S p =
      orderedPointOf S (fun i ↦ (g (p i).1, g (p i).2)) := by
  have h : g.comp (orderedPointEval S p) = orderedPointEval S (fun i ↦ (g (p i).1, g (p i).2)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [orderedPointEval]
  exact (spec_algHom_comp g (orderedPointEval S p)).trans
    (congrArg (fun f : _ →ₐ[S] T ↦ Spec.map (CommRingCat.ofHom f.toRingHom)) h)

/-- Select the labels `σ i` of an ordered point. -/
def orderedSelectMap {a b : ℕ} (σ : OrderedLabel.{u} a → OrderedLabel.{u} b) :
    orderedPointSpace S b ⟶ orderedPointSpace S a :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := S)
    fun i : OrderedLabel.{u} a × Bool ↦ (σ i.1, i.2)).toRingHom)

theorem orderedPointOf_comp_orderedSelectMap {a b : ℕ} (σ : OrderedLabel.{u} a → OrderedLabel.{u} b)
    (p : OrderedLabel.{u} b → R × R) :
    orderedPointOf S p ≫ orderedSelectMap S σ = orderedPointOf S (p ∘ σ) := by
  have h : (orderedPointEval S p).comp (MvPolynomial.rename fun i : OrderedLabel.{u} a × Bool ↦ (σ i.1, i.2)) =
      orderedPointEval S (p ∘ σ) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, j⟩
    cases j <;> simp [orderedPointEval]
  exact (spec_algHom_comp (orderedPointEval S p) _).trans
    (congrArg (fun f : _ →ₐ[S] R ↦ Spec.map (CommRingCat.ofHom f.toRingHom)) h)

theorem eval_orderedCycleCoefficientHom (p : OrderedLabel.{u} n → R × R) :
    (orderedPointEval S p).comp (orderedCycleCoefficientHom S n) =
      MvPolynomial.aeval (fun a ↦ cycleCoefficient a (orderedPointForm p)) := by
  have hForm :
      (orderedPointForm (universalOrderedPoint (n := n) S)).map
          (MvPolynomial.map (orderedPointEval S p).toRingHom) = orderedPointForm p := by
    rw [orderedPointForm_map]
    congr 1
    funext i
    apply Prod.ext <;> simp [universalOrderedPoint, orderedPointEval]
  apply MvPolynomial.algHom_ext
  intro a
  simp only [orderedCycleCoefficientHom, AlgHom.comp_apply, MvPolynomial.aeval_X]
  rw [← hForm]
  simp only [cycleCoefficient, Polynomial.coeff_map, MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

@[reassoc]
theorem orderedPointOf_comp_orderedCycleMap (p : OrderedLabel.{u} n → R × R) :
    orderedPointOf S p ≫ orderedCycleMap S n =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval
        (fun a : CycleIndex.{u} n ↦ cycleCoefficient a (orderedPointForm p)) :
          MvPolynomial (CycleIndex.{u} n) S →ₐ[S] R).toRingHom) := by
  unfold orderedPointOf orderedCycleMap
  rw [spec_algHom_comp, eval_orderedCycleCoefficientHom]

/-- A chart point and an ordered point have the same coefficients exactly when
their characteristic forms agree. -/
theorem chartOrderedPoint_compatible_iff (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) (p : OrderedLabel.{u} n → R × R) :
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D) ≫
        ferrersCycleMap S hn = orderedPointOf S p ≫ orderedCycleMap S n ↔
    (pointOfHom f).cycleForm = orderedPointForm p := by
  rw [Category.assoc, ferrersChartInclusion_comp_ferrersCycleMap, orderedPointOf_comp_orderedCycleMap]
  unfold chartCycleMap
  rw [spec_algHom_comp, eval_cycleCoefficientHom, Spec.map_inj]
  constructor
  · intro h
    rw [MatrixPoint.cycleForm, orderedPointForm_eq_diagonal]
    apply cycleForm_eq_of_coefficients (n := n) (by simp) (by simp)
    intro a
    have hEval := congrArg (fun g : CommRingCat.of (MvPolynomial (CycleIndex.{u} n) S) ⟶
        CommRingCat.of R ↦ g.hom (MvPolynomial.X a)) h
    simpa only [MatrixPoint.cycleForm, orderedPointForm_eq_diagonal, CommRingCat.hom_ofHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] using hEval
  · intro h
    rw [h]

/-- If a chart point has a cycle with rational support, a list gives the same
coefficients exactly when it enumerates that multiset, with multiplicity. -/
theorem chartOrderedPoint_sameCycle_iff [IsDomain R] (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R) (p : OrderedLabel.{u} n → R × R)
    (C : Multiset (R × R)) (hC : (pointOfHom f).cycleForm = CycleForm.cyclePolynomial C) :
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D) ≫
        ferrersCycleMap S hn = orderedPointOf S p ≫ orderedCycleMap S n ↔
    orderedCycle p = C := by
  rw [chartOrderedPoint_compatible_iff, hC, orderedPointForm]
  exact CycleForm.cyclePolynomial_injective.eq_iff.trans eq_comm

end Points

end QtSelection.Geometry.MonomialChart.Atlas
