import QtSelection.Geometry.CycleForm.Degree
import QtSelection.Geometry.MonomialChart.Atlas.Ferrers
import QtSelection.Geometry.MonomialChart.Representable.CycleForm

/-!
# The cycle coefficient morphism of the Ferrers atlas

The coefficients of the characteristic form of multiplication by the two
coordinates are regular chart functions and agree on the overlaps.
Homogeneity makes the number of coefficient functions finite.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

/-- An exponent of the characteristic variable and a monomial in the two pencil variables. -/
abbrev CycleIndex (n : ℕ) := ULift.{u} {p : ℕ × (Bool →₀ ℕ) // p.1 + p.2 false + p.2 true = n}

instance {n : ℕ} : Finite (CycleIndex.{u} n) := by
  let f (i : CycleIndex.{u} n) : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
    (⟨i.down.val.1, by have := i.down.property; omega⟩,
      ⟨i.down.val.2 false, by have := i.down.property; omega⟩,
      ⟨i.down.val.2 true, by have := i.down.property; omega⟩)
  refine Finite.of_injective f (fun i j h ↦ ULift.ext (Subtype.ext (Prod.ext ?_ ?_)))
  · exact congrArg (fun p ↦ p.1.val) h
  · apply Finsupp.ext
    intro b
    cases b
    · exact congrArg (fun p ↦ p.2.1.val) h
    · exact congrArg (fun p ↦ p.2.2.val) h

/-- Read the coefficient of an index in a characteristic form. -/
def cycleCoefficient {R : Type u} [CommRing R] {n : ℕ} (p : CycleIndex.{u} n)
    (F : Polynomial (MvPolynomial Bool R)) : R :=
  (F.coeff p.down.val.1).coeff p.down.val.2

/-- Coefficients in degree `n` suffice to compare characteristic forms of size `n`. -/
theorem cycleForm_eq_of_coefficients {R ι κ : Type u} [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}
    {x y : Matrix ι ι R} {x' y' : Matrix κ κ R}
    (hι : Fintype.card ι = n) (hκ : Fintype.card κ = n)
    (h : ∀ p : CycleIndex.{u} n,
      cycleCoefficient p (CycleForm.form x y) = cycleCoefficient p (CycleForm.form x' y')) :
    CycleForm.form x y = CycleForm.form x' y' :=
  CycleForm.form_ext (hι.trans hκ.symm) (fun k d hd ↦ h ⟨⟨(k, d), hd.trans hι⟩⟩)

variable (S : Type u) [CommRing S]

/-- The affine space of coefficients of a homogeneous characteristic form of degree `n`. -/
abbrev cycleCoefficientSpace (n : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial (CycleIndex.{u} n) S))

/-- The coefficient space is defined over the original base. -/
def cycleCoefficientToBase (n : ℕ) : cycleCoefficientSpace S n ⟶ Spec (CommRingCat.of S) :=
  Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (CycleIndex.{u} n) S)))

section Chart

variable {ι : Type u} [Fintype ι] [DecidableEq ι] (n : ℕ) (w v : ι → ℕ × ℕ)

/-- Send each polynomial coordinate to the indicated coefficient of the universal form. -/
def cycleCoefficientHom : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] CoordinateRing S w :=
  MvPolynomial.aeval (fun p ↦ cycleCoefficient p (universalCycleForm S w))

theorem eval_cycleCoefficientHom {R : Type u} [CommRing R] [Algebra S R]
    (f : CoordinateRing S w →ₐ[S] R) :
    f.comp (cycleCoefficientHom S n w) =
      MvPolynomial.aeval (fun p ↦ cycleCoefficient p (pointOfHom f).cycleForm) := by
  apply MvPolynomial.algHom_ext
  intro p
  simp only [cycleCoefficientHom, AlgHom.comp_apply, MvPolynomial.aeval_X]
  rw [← eval_universalCycleForm f]
  simp only [cycleCoefficient, Polynomial.coeff_map, MvPolynomial.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem cycleCoefficientHom_overlap :
    (overlapInclusion S w v).comp (cycleCoefficientHom S n w) =
      (otherChartOnOverlap S w v).comp (cycleCoefficientHom S n v) := by
  apply MvPolynomial.algHom_ext
  intro p
  have h := congrArg (cycleCoefficient p) (universalCycleForm_overlap S w v)
  simpa only [cycleCoefficientHom, AlgHom.comp_apply, MvPolynomial.aeval_X, cycleCoefficient,
    Polynomial.coeff_map, MvPolynomial.coeff_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] using h

/-- The characteristic form defines a morphism on each monomial chart. -/
def chartCycleMap : chart S w ⟶ cycleCoefficientSpace S n :=
  Spec.map (CommRingCat.ofHom (cycleCoefficientHom S n w).toRingHom)

theorem chartCycleMap_overlap :
    inclusion S w v ≫ chartCycleMap S n w =
      (transition S w v ≫ inclusion S v w) ≫ chartCycleMap S n v := by
  rw [transition_comp_inclusion]
  unfold inclusion chartCycleMap
  rw [spec_algHom_comp, spec_algHom_comp, cycleCoefficientHom_overlap]

@[reassoc]
theorem chartCycleMap_comp_toBase :
    chartCycleMap S n w ≫ cycleCoefficientToBase S n = chartToBase S w :=
  spec_algHom_comp_algebraMap (cycleCoefficientHom S n w)

end Chart

/-- The characteristic forms of all Ferrers charts give a single coefficient morphism. -/
def ferrersCycleMap {n : ℕ} (hn : 0 < n) : ferrersScheme S hn ⟶ cycleCoefficientSpace S n :=
  Multicoequalizer.desc (glueData S ferrersWords (ferrersWords_hasOne hn)).toGlueData.diagram _
    (fun D ↦ chartCycleMap S n (ferrersWords D))
    (fun p ↦ chartCycleMap_overlap S n (ferrersWords p.1) (ferrersWords p.2))

@[reassoc]
theorem ferrersChartInclusion_comp_ferrersCycleMap {n : ℕ} (hn : 0 < n)
    (D : FerrersIndex.{u} n) :
    ferrersChartInclusion S hn D ≫ ferrersCycleMap S hn = chartCycleMap S n (ferrersWords D) :=
  Multicoequalizer.π_desc _ _ _ _ _

@[reassoc]
theorem ferrersCycleMap_comp_toBase {n : ℕ} (hn : 0 < n) :
    ferrersCycleMap S hn ≫ cycleCoefficientToBase S n = ferrersToBase S hn := by
  apply Multicoequalizer.hom_ext
  intro D
  change FerrersIndex.{u} n at D
  change ferrersChartInclusion S hn D ≫ ferrersCycleMap S hn ≫ cycleCoefficientToBase S n =
    ferrersChartInclusion S hn D ≫ ferrersToBase S hn
  rw [ferrersChartInclusion_comp_ferrersCycleMap_assoc, chartCycleMap_comp_toBase,
    chartInGlued_comp_gluedToBase]

end QtSelection.Geometry.MonomialChart.Atlas
