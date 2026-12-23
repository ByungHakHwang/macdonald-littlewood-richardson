import QtSelection.Geometry.CycleForm.BlockPencil
import QtSelection.Geometry.GeometricPoints
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRingEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalVandermonde

/-!
# Distinct ordered points over an affine Hilbert chart

A Hilbert point and a list with the same cycle form lift to the reduced
ordered chart. When the list is injective, the lift belongs to the
principal open of the evaluation determinant.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial Representable

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "ReducedRing" => reducedOrderedChartRing S D

section FieldLift

variable {K : Type u} [Field K] [Algebra S K]
variable (f : CoordinateRing S (ferrersWords D) →ₐ[S] K) (p : OrderedLabel.{u} n → K × K)
variable (hCycle : (pointOfHom (S := S) (exponents := ferrersWords D) f).cycleForm = orderedPointForm p)

include hCycle in
private theorem orderedChartFieldLift_compatible :
    f.toRingHom.comp (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
      (orderedPointEval S p).toRingHom.comp (orderedCycleCoefficientHom S n).toRingHom := by
  have h : f.comp (cycleCoefficientHom S n (ferrersWords D)) =
      (orderedPointEval S p).comp (orderedCycleCoefficientHom S n) := by
    rw [eval_cycleCoefficientHom, eval_orderedCycleCoefficientHom, hCycle]
  exact congrArg (fun g : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] K ↦ g.toRingHom) h

/-- A compatible Hilbert point and ordered list define a point of the reduced ordered chart. -/
def reducedOrderedChartFieldLift : ReducedRing →+* K :=
  reducedOrderedChartRingLift S D f.toRingHom (orderedPointEval S p).toRingHom
    (orderedChartFieldLift_compatible S D f p hCycle)

@[simp]
theorem reducedOrderedChartFieldLift_input (a : ChartRing) :
    reducedOrderedChartFieldLift S D f p hCycle (algebraMap ChartRing ReducedRing a) = f a := by
  change reducedOrderedChartFieldLift S D f p hCycle
    (Ideal.Quotient.mk _ (orderedChartInputHom S D a)) = f a
  rw [reducedOrderedChartFieldLift, reducedOrderedChartRingLift_mk]
  exact DFunLike.congr_fun (orderedChartRingLift_comp_input S D _ _
    (orderedChartFieldLift_compatible S D f p hCycle)) a

@[simp]
theorem reducedOrderedChartFieldLift_points (q : OrderedCoordinateRing S n) :
    reducedOrderedChartFieldLift S D f p hCycle (Ideal.Quotient.mk _ (orderedChartPointHom S D q)) =
      orderedPointEval S p q := by
  rw [reducedOrderedChartFieldLift, reducedOrderedChartRingLift_mk]
  exact DFunLike.congr_fun (orderedChartRingLift_comp_points S D _ _
    (orderedChartFieldLift_compatible S D f p hCycle)) q

/-- Distinctness of the ordered list makes the evaluation determinant nonzero at the lift. -/
theorem reducedOrderedChartFieldLift_vandermonde_ne_zero (hn : 0 < n) (hp : Function.Injective p) :
    reducedOrderedChartFieldLift S D f p hCycle (reducedOrderedChartVandermonde S D hn) ≠ 0 := by
  let : Algebra ChartRing K := f.toRingHom.toAlgebra
  let g : ReducedRing →ₐ[ChartRing] K :=
    ⟨reducedOrderedChartFieldLift S D f p hCycle, reducedOrderedChartFieldLift_input S D f p hCycle⟩
  have hg : reducedOrderedChartFieldPoint S D g = p := by
    funext i
    apply Prod.ext
    · change reducedOrderedChartFieldLift S D f p hCycle
        (Ideal.Quotient.mk _ (orderedChartPointHom S D (X (i, false)))) = (p i).1
      rw [reducedOrderedChartFieldLift_points]
      simp [orderedPointEval]
    · change reducedOrderedChartFieldLift S D f p hCycle
        (Ideal.Quotient.mk _ (orderedChartPointHom S D (X (i, true)))) = (p i).2
      rw [reducedOrderedChartFieldLift_points]
      simp [orderedPointEval]
  exact (reducedOrderedChartVandermonde_ne_zero_iff S D hn g).mpr (hg.symm ▸ hp)

include hCycle in
/-- The prime of a field-valued Hilbert point with a distinct ordered list belongs to the image
of the evaluation determinant's basic open. -/
theorem mem_reducedOrderedChartVandermonde_image_of_field (hn : 0 < n) (hp : Function.Injective p) :
    PrimeSpectrum.comap f.toRingHom (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) ∈
      PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
        (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) := by
  let g := reducedOrderedChartFieldLift S D f p hCycle
  let k : PrimeSpectrum K := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨PrimeSpectrum.comap g k, ?_, ?_⟩
  · rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    change g (reducedOrderedChartVandermonde S D hn) ∉ (⊥ : Ideal K)
    rw [Ideal.mem_bot]
    exact reducedOrderedChartFieldLift_vandermonde_ne_zero S D f p hCycle hn hp
  · rw [← PrimeSpectrum.comap_comp_apply]
    have h : g.comp (algebraMap ChartRing ReducedRing) = f.toRingHom :=
      RingHom.ext (reducedOrderedChartFieldLift_input S D f p hCycle)
    rw [h]

end FieldLift

local instance chartGeometricResidueAlgebra (x : PrimeSpectrum ChartRing) :
    Algebra S (AlgebraicClosure x.asIdeal.ResidueField) :=
  ((geometricResidueMap x).comp (algebraMap S ChartRing)).toAlgebra

/-- Specialize the universal Ferrers chart to an algebraic closure of a prime's residue field. -/
def chartGeometricResidueHom (x : PrimeSpectrum ChartRing) :
    ChartRing →ₐ[S] AlgebraicClosure x.asIdeal.ResidueField :=
  ⟨geometricResidueMap x, fun _ ↦ rfl⟩

@[simp]
theorem chartGeometricResidueHom_comap_bot (x : PrimeSpectrum ChartRing) :
    PrimeSpectrum.comap (chartGeometricResidueHom S D x).toRingHom
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (AlgebraicClosure x.asIdeal.ResidueField)) = x := by
  apply PrimeSpectrum.ext
  ext a
  change geometricResidueMap x a ∈ (⊥ : Ideal (AlgebraicClosure x.asIdeal.ResidueField)) ↔ a ∈ x.asIdeal
  rw [Ideal.mem_bot]
  have hres : algebraMap ChartRing x.asIdeal.ResidueField a = 0 ↔ a ∈ x.asIdeal := by
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  change algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField)
    (algebraMap ChartRing x.asIdeal.ResidueField a) = 0 ↔ a ∈ x.asIdeal
  rw [← map_zero (algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField)),
    (algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField)).injective.eq_iff, hres]

/-- Above a prime, an injective list with the geometric residue cycle supplies a point of
the distinct-label open. -/
theorem mem_reducedOrderedChartVandermonde_image_of_geometricResidue (hn : 0 < n)
    (x : PrimeSpectrum ChartRing)
    (p : OrderedLabel.{u} n → (AlgebraicClosure x.asIdeal.ResidueField) × (AlgebraicClosure x.asIdeal.ResidueField))
    (hCycle : (pointOfHom (chartGeometricResidueHom S D x)).cycleForm = orderedPointForm p)
    (hp : Function.Injective p) :
    x ∈ PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
      (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) := by
  simpa only [chartGeometricResidueHom_comap_bot] using
    mem_reducedOrderedChartVandermonde_image_of_field S D (chartGeometricResidueHom S D x) p hCycle hn hp

/-- A geometric cycle with no repeated point determines a point of the distinct-label open
above its Hilbert prime. -/
theorem mem_reducedOrderedChartVandermonde_image_of_geometricCycle_nodup (hn : 0 < n)
    (x : PrimeSpectrum ChartRing)
    (c : Multiset (AlgebraicClosure x.asIdeal.ResidueField × AlgebraicClosure x.asIdeal.ResidueField))
    (hcard : c.card = n) (hnodup : c.Nodup)
    (hCycle : (pointOfHom (chartGeometricResidueHom S D x)).cycleForm = CycleForm.cyclePolynomial c) :
    x ∈ PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
      (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) := by
  obtain ⟨p, hp⟩ := exists_orderedCycle_eq c hcard
  apply mem_reducedOrderedChartVandermonde_image_of_geometricResidue S D hn x p
  · simpa only [orderedPointForm, hp] using hCycle
  · exact Fintype.nodup_map_univ_iff_injective.mp (show (orderedCycle p).Nodup from hp.symm ▸ hnodup)

/-- A separable characteristic polynomial of a linear projection of the geometric fibre
supplies a point of the distinct-label open above the Hilbert prime. -/
theorem mem_reducedOrderedChartVandermonde_image_of_geometricPencil_separable (hn : 0 < n)
    (x : PrimeSpectrum ChartRing) (s : AlgebraicClosure x.asIdeal.ResidueField)
    (hs : ((pointOfHom (chartGeometricResidueHom S D x)).x +
      s • (pointOfHom (chartGeometricResidueHom S D x)).y).charpoly.Separable) :
    x ∈ PrimeSpectrum.comap (algebraMap ChartRing ReducedRing) ''
      (PrimeSpectrum.basicOpen (reducedOrderedChartVandermonde S D hn) : Set (PrimeSpectrum ReducedRing)) := by
  let P := pointOfHom (chartGeometricResidueHom S D x)
  obtain ⟨c, hcard, hc⟩ := CycleForm.exists_cycle_of_commute P.x P.y P.commute
  have hmap : (P.x + s • P.y).charpoly = CycleForm.blockPolynomial c s := by
    simpa only [CycleForm.form_map_pencilSpecialization, CycleForm.cyclePolynomial_map_pencilSpecialization] using
      congrArg (Polynomial.map (CycleForm.pencilSpecialization s)) hc
  have hroots : (CycleForm.blockPolynomial c s).roots = c.map (CycleForm.pencilValue s) := by
    simpa only [CycleForm.blockPolynomial, Multiset.map_map, Function.comp_def] using
      Polynomial.roots_multiset_prod_X_sub_C (c.map (CycleForm.pencilValue s))
  have hnodup := Polynomial.nodup_roots hs
  change ((P.x + s • P.y).charpoly).roots.Nodup at hnodup
  rw [hmap, hroots] at hnodup
  exact mem_reducedOrderedChartVandermonde_image_of_geometricCycle_nodup S D hn x c
    (by simpa using hcard) (Multiset.Nodup.of_map _ hnodup) hc

end QtSelection.Geometry.MonomialChart.Atlas
