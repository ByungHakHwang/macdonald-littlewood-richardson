import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.CompatibleChartCover
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Zero
import QtSelection.Geometry.MonomialChart.Atlas.Smooth

/-!
# A matrix-point lifting criterion for the nested Hilbert scheme
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

section Chart

variable (S : Type u) [CommRing S] {n m : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)

local notation "Pair" => PairRing S D E
local notation "Nested" => nestedChartRing S D E

private abbrev quotientAlgebra {A : Type u} [CommRing A] [Algebra S A] (I : Ideal A) :
    Algebra S (A ⧸ I) := Ideal.Quotient.algebra S

private def quotientAlgHom {A : Type u} [CommRing A] [Algebra S A] (I : Ideal A) :
    A →ₐ[S] A ⧸ I := Ideal.Quotient.mkₐ S I

instance nestedChartRing_algebra : Algebra S Nested :=
  @quotientAlgebra S _ Pair inferInstance inferInstance (nestedChartIdeal S D E)

/-- The quotient homomorphism defining the nested chart. -/
def nestedChartQuotient : Pair →ₐ[S] Nested :=
  @quotientAlgHom S _ Pair inferInstance inferInstance (nestedChartIdeal S D E)

private theorem ker_quotientAlgHom {A : Type u} [CommRing A] [Algebra S A] (I : Ideal A) :
    RingHom.ker (quotientAlgHom S I).toRingHom = I := Ideal.mk_ker

instance nestedChartRing_finitePresentation : Algebra.FinitePresentation S Nested := by
  let _ : Algebra.FinitePresentation S Pair :=
    Algebra.FinitePresentation.trans S (CoordinateRing S (ferrersWords D)) Pair
  apply Algebra.FinitePresentation.of_surjective (R := S) (A := Pair) (B := Nested)
    (f := nestedChartQuotient S D E)
  · intro x
    refine Quotient.inductionOn' x (fun a ↦ ?_)
    exact ⟨a, rfl⟩
  · unfold nestedChartQuotient
    rw [ker_quotientAlgHom]
    exact nestedChartIdeal_fg S D E

section Points

variable {R : Type u} [CommRing R] [Algebra S R]

def pairFirstPoint (f : Pair →ₐ[S] R) : MatrixPoint R (ferrersWords D) :=
  pointOfHom (f.comp (Algebra.TensorProduct.includeLeft (R := S)))

def pairSecondPoint (f : Pair →ₐ[S] R) : MatrixPoint R (ferrersWords E) :=
  pointOfHom (f.comp (Algebra.TensorProduct.includeRight (R := S)))

private theorem pointOfHom_ideal {A : Type u} [CommRing A] [Algebra S A]
    {ι : Type u} [Fintype ι] [DecidableEq ι] {w : ι → ℕ × ℕ}
    (f : CoordinateRing S w →ₐ[S] A) :
    (pointOfHom f).toOperators.ideal = (homEquivChartIdeal f).val := rfl

theorem pairFirstPoint_ideal (hn : 0 < n) (f : Pair →ₐ[S] R) :
    (pairFirstPoint S D E f).toOperators.ideal = ((firstPairFamily S D E).baseChange f.toRingHom).ideal := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
  let a : CoordinateRing S (ferrersWords D) →ₐ[S] Pair := Algebra.TensorProduct.includeLeft (R := S)
  have he := homEquivChartIdeal_comp (S := S) (R := Pair) (T := R) (exponents := ferrersWords D) f a hi
  rw [pairFirstPoint, pointOfHom_ideal, AffineFamily.baseChange_ideal, firstPairFamily,
    chartAffineFamily, ChartIdeal.toAffineFamily_ideal]
  exact he

theorem pairSecondPoint_ideal (hm : 0 < m) (f : Pair →ₐ[S] R) :
    (pairSecondPoint S D E f).toOperators.ideal = ((secondPairFamily S D E).baseChange f.toRingHom).ideal := by
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hm E
  let a : CoordinateRing S (ferrersWords E) →ₐ[S] Pair := Algebra.TensorProduct.includeRight (R := S)
  have he := homEquivChartIdeal_comp (S := S) (R := Pair) (T := R) (exponents := ferrersWords E) f a hi
  rw [pairSecondPoint, pointOfHom_ideal, AffineFamily.baseChange_ideal, secondPairFamily,
    chartAffineFamily, ChartIdeal.toAffineFamily_ideal]
  exact he

theorem pairFirstPoint_productMap (P : MatrixPoint R (ferrersWords D)) (Q : MatrixPoint R (ferrersWords E)) :
    pairFirstPoint S D E (Algebra.TensorProduct.productMap (homOfPoint (S := S) P) (homOfPoint (S := S) Q)) = P := by
  unfold pairFirstPoint
  rw [Algebra.TensorProduct.productMap_left, pointOfHom_homOfPoint]

theorem pairSecondPoint_productMap (P : MatrixPoint R (ferrersWords D)) (Q : MatrixPoint R (ferrersWords E)) :
    pairSecondPoint S D E (Algebra.TensorProduct.productMap (homOfPoint (S := S) P) (homOfPoint (S := S) Q)) = Q := by
  unfold pairSecondPoint
  rw [Algebra.TensorProduct.productMap_right, pointOfHom_homOfPoint]

theorem nestedChartIdeal_le_ker_iff_points (hn : 0 < n) (hm : 0 < m) (f : Pair →ₐ[S] R) :
    nestedChartIdeal S D E ≤ RingHom.ker (R := Pair) (S := R) f.toRingHom ↔
      (pairSecondPoint S D E f).toOperators.ideal ≤ (pairFirstPoint S D E f).toOperators.ideal := by
  rw [pairFirstPoint_ideal S D E hn, pairSecondPoint_ideal S D E hm]
  exact nestedChartIdeal_le_ker_iff S D E hn hm f.toRingHom

end Points

private theorem formallySmooth_quotient_of_lift {A : Type u} [CommRing A] [Algebra S A]
    (J : Ideal A)
    (h : ∀ ⦃R : Type u⦄ [CommRing R] [Algebra S R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ f : A →ₐ[S] R ⧸ I, J ≤ RingHom.ker f.toRingHom →
        ∃ g : A →ₐ[S] R, J ≤ RingHom.ker g.toRingHom ∧ (Ideal.Quotient.mkₐ S I).comp g = f) :
    Algebra.FormallySmooth S (A ⧸ J) := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro R _ _ I hI q
  let f := q.comp (Ideal.Quotient.mkₐ S J)
  have hf : J ≤ RingHom.ker f.toRingHom := by
    intro x hx
    apply RingHom.mem_ker.mpr
    change q (Ideal.Quotient.mk J x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  obtain ⟨g, hg, hq⟩ := h I hI f hf
  let q' := Ideal.Quotient.liftₐ J g (fun x hx ↦ RingHom.mem_ker.mp (hg hx))
  refine ⟨q', ?_⟩
  apply Ideal.Quotient.algHom_ext S
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, hq]

/-- Lifting compatible matrix points across square-zero quotients proves
formal smoothness of the actual nested chart coordinate ring. -/
theorem nestedChart_formallySmooth_of_matrixPoint_lifts (hn : 0 < n) (hm : 0 < m)
    (hLift : ∀ ⦃R : Type u⦄ [CommRing R] [Algebra S R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (P : MatrixPoint (R ⧸ I) (ferrersWords D)) (Q : MatrixPoint (R ⧸ I) (ferrersWords E)),
      Q.toOperators.ideal ≤ P.toOperators.ideal →
      ∃ (P' : MatrixPoint R (ferrersWords D)) (Q' : MatrixPoint R (ferrersWords E)),
        P'.map (Ideal.Quotient.mk I) = P ∧ Q'.map (Ideal.Quotient.mk I) = Q ∧
        Q'.toOperators.ideal ≤ P'.toOperators.ideal) :
    Algebra.FormallySmooth S Nested := by
  apply formallySmooth_quotient_of_lift S (A := Pair) (nestedChartIdeal S D E)
  intro R _ _ I hI f hf
  let q := Ideal.Quotient.mkₐ S I
  obtain ⟨P', Q', hP', hQ', hPQ'⟩ := hLift I hI (pairFirstPoint S D E f) (pairSecondPoint S D E f)
    ((nestedChartIdeal_le_ker_iff_points S D E hn hm f).mp hf)
  let f' : Pair →ₐ[S] R :=
    Algebra.TensorProduct.productMap (homOfPoint (S := S) P') (homOfPoint (S := S) Q')
  have hf' : nestedChartIdeal S D E ≤ RingHom.ker (R := Pair) (S := R) f'.toRingHom := by
    apply (nestedChartIdeal_le_ker_iff_points S D E hn hm f').mpr
    rw [pairFirstPoint_productMap, pairSecondPoint_productMap]
    exact hPQ'
  refine ⟨f', hf', ?_⟩
  apply Algebra.TensorProduct.ext
  · apply homEquivMatrixPoint.injective
    change pointOfHom ((q.comp f').comp (Algebra.TensorProduct.includeLeft (R := S))) =
      pairFirstPoint S D E f
    rw [AlgHom.comp_assoc, pointOfHom_comp]
    change (pairFirstPoint S D E f').map (Ideal.Quotient.mk I) = pairFirstPoint S D E f
    rw [pairFirstPoint_productMap]
    exact hP'
  · apply homEquivMatrixPoint.injective
    change pointOfHom ((q.comp f').comp (Algebra.TensorProduct.includeRight (R := S))) =
      pairSecondPoint S D E f
    rw [AlgHom.comp_assoc, pointOfHom_comp]
    change (pairSecondPoint S D E f').map (Ideal.Quotient.mk I) = pairSecondPoint S D E f
    rw [pairSecondPoint_productMap]
    exact hQ'

/-- The nested chart structure map to the coefficient base. -/
def nestedChartToBase : Spec (CommRingCat.of Nested) ⟶ Spec (CommRingCat.of S) :=
  Spec.algebraMap S Nested

private theorem nestedChartAmbientInclusion_over_base (hn : 0 < n) (hm : 0 < m) :
    nestedChartAmbientInclusion S D E hn hm ≫ pullback.fst _ _ ≫ hilbertToBase S n =
      Spec.map (CommRingCat.ofHom (algebraMap S Pair)) := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m => exact chartPairInclusion_over_base S D E hn hm

theorem nestedChartToGlobal_over_base (hn : 0 < n) (hm : 0 < m) :
    nestedChartToGlobal S D E hn hm ≫ nestedHilbertToBase S n m = nestedChartToBase S D E := by
  rw [nestedHilbertToBase, nestedChartToGlobal_inclusion_assoc, nestedChartAmbientInclusion_over_base]
  change Spec.map (CommRingCat.ofHom (nestedChartQuotient S D E).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap S Pair)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem nestedChartToBase_smooth (h : Algebra.FormallySmooth S Nested) :
    Smooth (nestedChartToBase S D E) := by
  rw [nestedChartToBase, HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth.{u})]
  exact RingHom.smooth_algebraMap.mpr ⟨h, nestedChartRing_finitePresentation S D E⟩

end Chart

section Global

variable (S : Type u) [CommRing S] [Algebra ℚ S]

/-- Formally smooth compatible Ferrers charts give smoothness of the actual
consecutive nested scheme. The empty first member gives the length-one
Hilbert scheme. -/
theorem nestedHilbertToBase_smooth_of_compatibleCharts (n : ℕ)
    (h : 0 < n → ∀ (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1)),
      D.down.val.cells ⊆ E.down.val.cells →
        Algebra.FormallySmooth S (nestedChartRing S D E)) :
    Smooth (nestedHilbertToBase S n (n + 1)) := by
  cases n with
  | zero =>
    rw [nestedHilbertToBase_eq_second, ← Category.assoc, ← nestedHilbertZeroLeftIso_hom]
    change Smooth ((nestedHilbertZeroLeftIso S 1).hom ≫ hilbertToBase S 1)
    let _ : Smooth (hilbertToBase S 1) := hilbertToBase_smooth S 1
    exact smooth_comp _ _
  | succ n =>
    let hn : 0 < n + 1 := Nat.zero_lt_succ n
    let C := compatibleNestedChartOpenCover S hn
    let _ : ∀ j, IsAffine (C.X j) := by
      intro j
      change CompatibleNestedFerrersPair.{u} (n + 1) at j
      exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (nestedChartRing S j.val.1 j.val.2))))
    refine HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Smooth.{u})
      (f := nestedHilbertToBase S (n + 1) (n + 2)) C (fun j ↦ ?_)
    have hj : Smooth (C.f j ≫ nestedHilbertToBase S (n + 1) (n + 2)) := by
      change CompatibleNestedFerrersPair.{u} (n + 1) at j
      change Smooth (nestedChartToGlobal S j.val.1 j.val.2 hn (Nat.zero_lt_succ (n + 1)) ≫
        nestedHilbertToBase S (n + 1) (n + 2))
      rw [nestedChartToGlobal_over_base]
      exact nestedChartToBase_smooth S j.val.1 j.val.2 (h hn j.val.1 j.val.2 j.property)
    exact (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth.{u})).mp hj

end Global

end QtSelection.Geometry.MonomialChart.Atlas
