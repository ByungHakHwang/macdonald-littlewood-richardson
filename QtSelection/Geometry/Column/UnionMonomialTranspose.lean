import QtSelection.Geometry.Column.MonomialTransposePoint
import QtSelection.Geometry.Replication.ActualTangentSubmodule

/-!
# Transposition of monomial points on the actual union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open Replication
open QuadraticChart (PlaneVar swapXY swapXY_comp)

universe u

variable (S : Type u) [CommRing S]

/-- Exchange the two coordinate variables of the plane over the coefficient ring. -/
def planeAxisExchange : PlaneCoordinateAutomorphism S :=
  AlgEquiv.ofAlgHom (swapXY S) (swapXY S) swapXY_comp swapXY_comp

@[simp] theorem planeAxisExchange_symm : (planeAxisExchange S).symm = planeAxisExchange S := by
  apply AlgEquiv.ext
  intro p
  rfl

variable {S} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "π" => globalUnionGraphClosureToBase S hn hm hsum

/-- A plane coordinate automorphism acts on the graph closure over the base. -/
@[reassoc] theorem coordinateChangeUnionClosure_over_base (e : PlaneCoordinateAutomorphism S) :
    coordinateChangeUnionClosure hn hm e ≫ π = π := by
  change coordinateChangeUnionClosure hn hm e ≫ (globalUnionGraphMap S hn hm hsum).imageι ≫
    pullback.snd _ _ ≫ ferrersToBase S hsum = _
  rw [coordinateChangeUnionClosure_imageι_assoc]
  change (globalUnionGraphMap S hn hm hsum).imageι ≫
    (coordinateChangeUnionTransform e n m).ambientMorphism hn hm hn hm ≫
      pullback.snd _ _ ≫ ferrersToBase S hsum = _
  rw [AffineUnionTransform.ambientMorphism_snd_assoc,
      affineFamilyTransformFerrersMorphism_over_base]

private theorem smoothLocus_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

/-- Coordinate automorphisms of the graph closure preserve its smooth locus over the base. -/
theorem coordinateChangeUnionClosure_preimage_smoothLocus [IsNoetherianRing S]
    (e : PlaneCoordinateAutomorphism S) :
    coordinateChangeUnionClosure hn hm e ⁻¹ᵁ (π).smoothLocus = (π).smoothLocus := by
  let i := coordinateChangeUnionClosureIso hn hm e
  change i.hom ⁻¹ᵁ (π).smoothLocus = (π).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq]
  exact smoothLocus_congr (show i.hom ≫ π = π from coordinateChangeUnionClosure_over_base hn hm e)

/-- A source point is smooth over the base exactly when its coordinate transform is. -/
theorem coordinateChangeUnionClosure_mem_smoothLocus [IsNoetherianRing S]
    (e : PlaneCoordinateAutomorphism S) (x : globalUnionGraphClosure S hn hm hsum) :
    coordinateChangeUnionClosure hn hm e x ∈ (π).smoothLocus ↔ x ∈ (π).smoothLocus := by
  change x ∈ coordinateChangeUnionClosure hn hm e ⁻¹ᵁ (π).smoothLocus ↔ _
  rw [coordinateChangeUnionClosure_preimage_smoothLocus hn hm e]

end QtSelection.Geometry.MonomialChart.Atlas

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas
open QuadraticChart (PlaneVar swapXY)

universe u

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m)

/-- Transposing the three diagrams preserves their cardinalities. -/
theorem GraphDiagramSizes.transpose (h : GraphDiagramSizes D n m) :
    GraphDiagramSizes (fun i ↦ (D i).transpose) n m :=
  ⟨(YoungDiagram.card_transpose _).trans h.1, (YoungDiagram.card_transpose _).trans h.2.1,
    (YoungDiagram.card_transpose _).trans h.2.2⟩

private theorem namedDiagramAffineFamily_coordinateChange_axisExchange (μ : YoungDiagram) {r : ℕ}
    (h : μ.card = r) (h' : μ.transpose.card = r) :
    (h ▸ namedDiagramAffineFamily K μ : AffineFamily PlaneVar K r).coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap K K) (planeAxisExchange K)) =
      (h' ▸ namedDiagramAffineFamily K μ.transpose : AffineFamily PlaneVar K r) := by
  subst r
  change (namedDiagramAffineFamily K μ).coordinateChange
    (PolynomialCoordinateChange.extend (RingHom.id K) (planeAxisExchange K)) = _
  rw [PolynomialCoordinateChange.extend_id]
  apply AffineFamily.ext
  simp only [AffineFamily.coordinateChange_ideal]
  have hCast {a b : ℕ} (e : a = b) (F : AffineFamily PlaneVar K a) :
      (e ▸ F : AffineFamily PlaneVar K b).ideal = F.ideal := by
    cases e
    rfl
  rw [hCast]
  let e := (planeAxisExchange K).toRingEquiv
  exact (Ideal.map_comap_of_equiv (I := (namedDiagramAffineFamily K μ).ideal) e).trans
    (namedDiagramAffineFamily_comap_swapXY K μ)

local notation "hsum" => Nat.add_pos_left hn m
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum

/-- The monomial point depends only on the three diagrams. -/
theorem globalGraphMonomialPoint_eq_of_diagrams {E : Role → YoungDiagram}
    (h : GraphDiagramSizes D n m) (h' : GraphDiagramSizes E n m) (he : D = E) :
    globalGraphMonomialPoint K D hn hm h = globalGraphMonomialPoint K E hn hm h' := by
  subst E
  rfl

/-- The actual coordinate automorphism of the ambient scheme transposes each monomial ideal. -/
theorem globalGraphMonomialPoint_axisExchange (h : GraphDiagramSizes D n m) :
    globalGraphMonomialPoint K D hn hm h ≫ coordinateChangeUnionAmbient hn hm (planeAxisExchange K) =
      globalGraphMonomialPoint K (fun i ↦ (D i).transpose) hn hm (h.transpose D) := by
  rw [globalGraphMonomialPoint, coordinateChangeUnionAmbient_apply, globalGraphMonomialPoint,
    namedDiagramAffineFamily_coordinateChange_axisExchange K _ h.1 ((h.transpose D).1),
    namedDiagramAffineFamily_coordinateChange_axisExchange K _ h.2.1 ((h.transpose D).2.1),
    namedDiagramAffineFamily_coordinateChange_axisExchange K _ h.2.2 ((h.transpose D).2.2)]

/-- Transposition preserves the lift of a monomial point to the actual union graph. -/
theorem globalGraphMonomialPoint_axisExchange_factor (h : GraphDiagramSizes D n m)
    (p : Spec (CommRingCat.of K) ⟶ Γ) (hp : p ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (p ≫ coordinateChangeUnionClosure hn hm (planeAxisExchange K)) ≫ j =
      globalGraphMonomialPoint K (fun i ↦ (D i).transpose) hn hm (h.transpose D) := by
  rw [Category.assoc, coordinateChangeUnionClosure_imageι, ← Category.assoc, hp,
    globalGraphMonomialPoint_axisExchange]

/-- The actual scheme automorphism transposes both a monomial graph lift and its smoothness. -/
theorem globalGraphMonomialPoint_axisExchange_smooth (h : GraphDiagramSizes D n m)
    (p : Spec (CommRingCat.of K) ⟶ Γ) (hp : p ≫ j = globalGraphMonomialPoint K D hn hm h)
    (x : Spec (CommRingCat.of K)) (hs : p x ∈ (π).smoothLocus) :
    (p ≫ coordinateChangeUnionClosure hn hm (planeAxisExchange K)) ≫ j =
      globalGraphMonomialPoint K (fun i ↦ (D i).transpose) hn hm (h.transpose D) ∧
    (p ≫ coordinateChangeUnionClosure hn hm (planeAxisExchange K)) x ∈
      (π).smoothLocus := by
  refine ⟨globalGraphMonomialPoint_axisExchange_factor K D hn hm h p hp, ?_⟩
  rw [Scheme.Hom.comp_apply]
  exact (coordinateChangeUnionClosure_mem_smoothLocus hn hm (planeAxisExchange K) (p x)).mpr hs

end QtSelection.Geometry.Replication
