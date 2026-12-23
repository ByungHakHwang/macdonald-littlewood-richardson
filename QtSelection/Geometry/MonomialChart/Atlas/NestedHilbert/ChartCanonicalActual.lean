import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalLocal
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartDerivationOverlap
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualPoint

/-!
# The local canonical line in the actual affine family quotient
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.NestedCommutator

open MonomialChart QuadraticChart

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {e : Option ι → ℕ × ℕ} (P : AdaptedNestedPoint R e)
  {n m : ℕ} (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
  (h : G.ideal ≤ F.ideal)
  (hBig : P.largerPoint.toOperators.ideal = G.ideal)
  (hSmall : P.smallerPoint.toOperators.ideal = F.ideal)

private theorem adaptedResidualQuotient_compat_family
    (z : Plane (R := R) ⧸ P.largerPoint.toOperators.ideal) :
    AffineFamily.containmentQuotient F G h (Ideal.quotientEquivAlgOfEq R hBig z) =
      Ideal.quotientEquivAlgOfEq R hSmall (adaptedResidualQuotient P z) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.quotientEquivAlgOfEq_mk, AffineFamily.containmentQuotient_mk]
  exact (Ideal.quotientEquivAlgOfEq_mk R hSmall q).symm

/-- The residual line in adapted coordinates is the kernel of the
quotient map of the embedded finite families. -/
def adaptedResidualLineEquivFamily : AdaptedResidualLine P ≃ₗ[R] AffineFamily.containmentKernel F G h := by
  let e := (Ideal.quotientEquivAlgOfEq R hBig).toLinearEquiv
  have he (z : Plane (R := R) ⧸ P.largerPoint.toOperators.ideal) :
      e z ∈ AffineFamily.containmentKernel F G h ↔ z ∈ AdaptedResidualLine P := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change AffineFamily.containmentQuotient F G h (Ideal.quotientEquivAlgOfEq R hBig z) = 0 ↔
      adaptedResidualQuotient P z = 0
    rw [adaptedResidualQuotient_compat_family P F G h hBig hSmall]
    exact (Ideal.quotientEquivAlgOfEq R hSmall).toLinearEquiv.map_eq_zero_iff
  apply e.ofSubmodules _ _
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (he y).2 hy
  · intro hx
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, (he y).1 hx, rfl⟩

/-- A frame change for the same embedded pair acts by the identity on its
actual quotient kernel. -/
theorem adaptedResidualLineEquivFamily_transition
    {e' : Option ι → ℕ × ℕ} (Q : AdaptedNestedPoint R e')
    (hBig' : Q.largerPoint.toOperators.ideal = G.ideal)
    (hSmall' : Q.smallerPoint.toOperators.ideal = F.ideal) (y : AdaptedResidualLine P) :
    adaptedResidualLineEquivFamily Q F G h hBig' hSmall'
        (adaptedResidualLineTransition P Q (hBig.trans hBig'.symm) (hSmall.trans hSmall'.symm) y) =
      adaptedResidualLineEquivFamily P F G h hBig hSmall y := by
  apply Subtype.ext
  change Ideal.quotientEquivAlgOfEq R hBig' ((adaptedResidualLineTransition P Q
      (hBig.trans hBig'.symm) (hSmall.trans hSmall'.symm) y).val) =
    Ideal.quotientEquivAlgOfEq R hBig y.val
  rw [adaptedResidualLineTransition_apply]
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective y.val
  rw [← hq, Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientEquivAlgOfEq_mk, Ideal.quotientEquivAlgOfEq_mk]

end QtSelection.Geometry.NestedCommutator

namespace QtSelection.Geometry.MonomialChart.Atlas

open NestedCommutator

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "hm" => Nat.succ_pos n
local notation "j" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f)) ≫ nestedChartToGlobal S D E hn (hm)
local notation "A" => (j) ≫ nestedHilbertInclusion S n (n + 1)
local notation "F" => nestedHilbertFirstFamily S n (n + 1) (A)
local notation "G" => nestedHilbertSecondFamily S n (n + 1) (A)
local notation "h" => nestedHilbert_affinePoint_containment S n (j)
local notation "P" => adaptedNestedChartPointEquiv S D E ix hs hn (hm) (R := R) f
set_option hygiene true

variable (S : Type u) [CommRing S] [Algebra ℚ S] {n : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
  (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin n)) ≃ ULift.{u} (Fin (n + 1)))
  (hs : ∀ i : ULift.{u} (Fin n), ferrersWords E (ix (some i)) = ferrersWords D i)
  (hn : 0 < n)
  {R : Type u} [CommRing R] [Algebra S R] [IsLocalRing R]
  (f : AlgHom S (nestedChartRing S D E) R)

/-- The adapted model of the residual module agrees with the kernel
of restriction between the actual affine Hilbert families. -/
def chartPointResidualLineEquivFamily :
    AdaptedResidualLine P ≃ₗ[R] AffineFamily.containmentKernel (F) (G) (h) := by
  have hb : (P).largerPoint.toOperators.ideal = (G).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_largerIdeal S D E ix hs hn (hm) f
  have hs' : (P).smallerPoint.toOperators.ideal = (F).ideal := by
    simpa only [nestedChartAmbientPoint, Category.assoc] using
      adaptedNestedChartPoint_smallerIdeal S D E ix hs hn (hm) f
  exact adaptedResidualLineEquivFamily P (F) (G) (h) hb hs'

end QtSelection.Geometry.MonomialChart.Atlas
