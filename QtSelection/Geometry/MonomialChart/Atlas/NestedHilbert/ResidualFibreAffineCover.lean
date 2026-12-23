import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualRelativeChartBase
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ResidualDimensionBound
import QtSelection.Geometry.Cohomology.ResidualSocleCoverLines
import Mathlib.AlgebraicGeometry.Fiber

/-!
# Affine opens of the ordered nested incidence cover a residue fibre

A collection of linear functionals that detects every line over the
residue field and its field extensions lifts to a collection of ambient
affine opens covering the scheme-theoretic fibre.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u v

set_option backward.isDefEq.respectTransparency false

variable (S R : Type u) [CommRing S] [Algebra ℚ S] [CommRing R] [Algebra S R] (k : ℕ)
variable (x : Spec (CommRingCat.of R) ⟶ isospectralHilbertScheme S (Nat.succ_pos (k + 1)))
variable (G : AffineFamily PlaneVar R (k + 2)) (c : PlaneVar → R)
variable {ι : Type u} [Fintype ι]
variable (b : Module.Basis ι R (MvPolynomial PlaneVar R ⧸ G.ideal))
local notation "P" => pullback x (orderedNestedFirstToLarge S k)
local notation "π" => pullback.fst x (orderedNestedFirstToLarge S k)

/-- Functionals detecting the residue lines give ambient affine opens
covering the fibre of the ordered nested projection after affine base change. -/
theorem exists_orderedResidualFibreAffineOpenCover_of_functionals
    (hx : x ≫ isospectralToResidualAmbient S (k + 1) =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R (k + 1) ≫
        (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom)
    (p : PrimeSpectrum R)
    {η : Type v} (ℓ : η → (MvPolynomial PlaneVar R ⧸ G.ideal) →ₗ[R] R)
    (hCover : ∀ (T : Type u) [Field T] [Algebra R T] [Algebra p.asIdeal.ResidueField T]
      [IsScalarTower R p.asIdeal.ResidueField T]
      (L : ResidualSubline (G.baseChange (algebraMap R T)) (fun s ↦ algebraMap R T (c s))),
        ∃ i : η, Function.Bijective ((residualSublineChartFunctional G b (ℓ i) T).comp L.line.subtype)) :
    ∃ V : η → (P : Scheme.{u}).Opens, (∀ i, IsAffineOpen (V i)) ∧
      (∀ y : (π).fiber p, ∃ i, (π).fiberι p y ∈ V i) := by
  let Cmp := orderedRelativeResidualComparison S k x G c hx
  let j (i : η) := orderedRelativeResidualChartInclusion S k x G c b (ℓ i) hx
  refine ⟨fun i ↦ (j i).opensRange, fun i ↦ isAffineOpen_opensRange (j i), ?_⟩
  intro y
  let F := (π).fiber p
  let T : Type u := F.residueField y
  let _ : Field T := inferInstanceAs (Field (F.residueField y))
  let κ := p.asIdeal.ResidueField
  let r : Spec (CommRingCat.of T) ⟶ F := F.fromSpecResidueField y
  let e := Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of R) p).inv
  let ρ := (π).fiberToSpecResidueField p
  let g : κ →+* T := (Spec.preimage (r ≫ ρ ≫ e)).hom
  let _ : Algebra κ T := g.toAlgebra
  let _ : Algebra R T := (g.comp (algebraMap R κ)).toAlgebra
  let _ : IsScalarTower R κ T := IsScalarTower.of_algebraMap_eq' rfl
  let a := r ≫ (π).fiberι p
  have hg : Spec.map (CommRingCat.ofHom g) = r ≫ ρ ≫ e :=
    Spec.map_preimage _
  have ha : a ≫ (π) = Spec.algebraMap R T := by
    change (r ≫ (π).fiberι p) ≫ (π) = _
    rw [Category.assoc, Scheme.Hom.fiber_fac, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    calc
      _ = (r ≫ ρ ≫ e) ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ)) := by
        change r ≫ ρ ≫ e ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ)) = _
        simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ)) :=
        congrArg (· ≫ Spec.map (CommRingCat.ofHom (algebraMap R κ))) hg.symm
      _ = _ := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
  have ha' : (a ≫ Cmp) ≫ fixedNestedResidualFiberToBase G c = Spec.algebraMap R T := by
    change (a ≫ orderedRelativeResidualComparison S k x G c hx) ≫ fixedNestedResidualFiberToBase G c = _
    rw [Category.assoc, orderedRelativeResidualComparison_comp_toBase S R k x G c hx]
    exact ha
  let L := fixedNestedResidualFiber_affinePointEquivSubline G c T ⟨a ≫ Cmp, ha'⟩
  obtain ⟨i, hi⟩ := hCover T L
  refine ⟨i, ?_⟩
  let t : PrimeSpectrum T := IsLocalRing.closedPoint T
  have ht : t ∈ relativeResidualFunctionalOpen G c b (ℓ i) (a ≫ Cmp) ha' := by
    rw [mem_relativeResidualFunctionalOpen_iff]
    intro h
    obtain ⟨w, hw⟩ := hi.surjective 1
    have hone : (1 : T) ∈ t.asIdeal := h ⟨w, hw⟩
    exact t.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
  have hp := orderedRelativeResidualChartOpen_preimage S k x G c b (ℓ i) hx a ha'
  rw [← hp] at ht
  change a t ∈ (j i).opensRange at ht
  change (π).fiberι p (r t) ∈ (j i).opensRange at ht
  have hr : r t = y := Scheme.fromSpecResidueField_apply (X := F) y t
  rwa [hr] at ht

include b in
/-- A bound on the residue-field socle dimension bounds the size of an
ambient affine cover of the fibre. -/
theorem exists_orderedResidualFibreAffineOpenCover_of_finrank_le
    (hx : x ≫ isospectralToResidualAmbient S (k + 1) =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R (k + 1) ≫
        (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom)
    (p : PrimeSpectrum R) (r : ℕ)
    (hd : Module.finrank p.asIdeal.ResidueField
      (residualPointSocle (G.baseChange (algebraMap R p.asIdeal.ResidueField))
        (fun s ↦ algebraMap R p.asIdeal.ResidueField (c s))) ≤ r) :
    ∃ V : Fin r → (P : Scheme.{u}).Opens, (∀ i, IsAffineOpen (V i)) ∧
      (∀ y : (π).fiber p, ∃ i, (π).fiberι p y ∈ V i) := by
  classical
  let K := p.asIdeal.ResidueField
  let G' := G.baseChange (algebraMap R K)
  let c' : PlaneVar → K := fun i ↦ algebraMap R K (c i)
  let W := residualPointSocle G' c'
  let d := Module.finrank K W
  let e : Module.Basis (Fin d) K W := Module.finBasis K W
  obtain ⟨ℓ, hℓ⟩ := exists_residualSubline_chart_cover_over_residue_extensions G c b p.asIdeal e
  obtain ⟨V, hV, hCover⟩ := exists_orderedResidualFibreAffineOpenCover_of_functionals
    S R k x G c b hx p ℓ hℓ
  let U (i : Fin r) := if h : i.val < d then V ⟨i.val, h⟩ else ⊥
  refine ⟨U, ?_, fun y ↦ ?_⟩
  · intro i
    dsimp only [U]
    split
    · exact hV _
    · exact isAffineOpen_bot _
  · obtain ⟨i, hi⟩ := hCover y
    refine ⟨⟨i.val, i.isLt.trans_le hd⟩, ?_⟩
    change (π).fiberι p y ∈ (if h : i.val < d then V ⟨i.val, h⟩ else ⊥)
    simpa only [dite_eq_left i.isLt] using hi

include b in
/-- In length at least four, at most two fewer ambient affine opens
suffice to cover any fibre of the ordered nested projection. -/
theorem exists_orderedResidualFibreAffineOpenCover
    (hx : x ≫ isospectralToResidualAmbient S (k + 1) =
      fixedNestedResidualTarget G c ≫ nestedResidualAmbientCoefficientMap S R (k + 1) ≫
        (nestedHilbertResidualAmbientIsoPlane S (k + 1)).hom)
    (p : PrimeSpectrum R) (hk : 3 < k + 2) :
    ∃ V : Fin k → (P : Scheme.{u}).Opens, (∀ i, IsAffineOpen (V i)) ∧
      (∀ y : (π).fiber p, ∃ i, (π).fiberι p y ∈ V i) := by
  classical
  let K := p.asIdeal.ResidueField
  let G' := G.baseChange (algebraMap R K)
  let c' : PlaneVar → K := fun i ↦ algebraMap R K (c i)
  let W := residualPointSocle G' c'
  let d := Module.finrank K W
  have hW : W = residualAxisAnnihilator K (MvPolynomial PlaneVar K ⧸ G'.ideal)
      (Ideal.Quotient.mk G'.ideal (X .x) - algebraMap K _ (c' .x))
      (Ideal.Quotient.mk G'.ideal (X .y) - algebraMap K _ (c' .y)) := by
    ext z
    change z ∈ residualPointSocle G' c' ↔ _
    rw [mem_residualPointSocle, mem_residualAxisAnnihilator]
    have hc (r : K) : Ideal.Quotient.mk G'.ideal (C r) =
        algebraMap K (MvPolynomial PlaneVar K ⧸ G'.ideal) r := rfl
    constructor
    · intro h
      exact ⟨by simpa only [map_sub, hc] using h .x, by simpa only [map_sub, hc] using h .y⟩
    · rintro ⟨hx, hy⟩ s
      cases s
      · simpa only [map_sub, hc] using hx
      · simpa only [map_sub, hc] using hy
  have hd : d ≤ k := by
    have h := planeFamily_residualProjectiveDimension_lt (K := K) G' c' hk
    rw [← hW] at h
    change d - 1 < k + 2 - 2 at h
    omega
  exact exists_orderedResidualFibreAffineOpenCover_of_finrank_le S R k x G c b hx p k hd

end QtSelection.Geometry.MonomialChart.Atlas
