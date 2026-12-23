import QtSelection.Geometry.RowPolynomial.FixedGraphRowSupport

/-!
# Littlewood–Richardson support of the monomial union graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open Character MonomialChart.Atlas Replication RowPolynomials
open QtSelection.LR.Horn


private theorem exists_fieldPointLift_of_mem_range {K : Type} [Field K]
    {X Y : Scheme} (j : X ⟶ Y) [IsClosedImmersion j]
    (p : Spec (CommRingCat.of K) ⟶ Y)
    (hp : p (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃ z : Spec (CommRingCat.of K) ⟶ X, z ≫ j = p := by
  obtain ⟨x, hx⟩ := hp
  let φ := j.residueFieldMap x
  have hSurj : Function.Surjective φ := by
    have hComp : Function.Surjective (j.stalkMap x ≫ X.residue x) :=
      (X.residue_surjective x).comp (j.stalkMap_surjective x)
    rw [← Scheme.residue_residueFieldMap j x] at hComp
    intro b
    obtain ⟨a, ha⟩ := hComp b
    exact ⟨Y.residue (j x) a, ha⟩
  let : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨φ.hom.injective, hSurj⟩
  let e := Y.residueFieldCongr hx
  let ψ := Scheme.descResidueField (Scheme.stalkClosedPointTo p)
  refine ⟨Spec.map (inv φ ≫ e.hom ≫ ψ) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Category.assoc, ← j.SpecMap_residueFieldMap_fromSpecResidueField x,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc, Spec.map_comp_assoc,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]

variable {n m : ℕ} (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m)
variable (hs : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left hs)
local notation "M" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right hs))
local notation "N" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right hs))
local notation "p" => monomialTripleChartPoint ℂ D hs
local notation "pΓ" => globalGraphMonomialPoint ℂ D hn hm hs
local notation "G" => globalUnionGraphMap ℂ hn hm hsum
local notation "jΓ" => Scheme.Hom.imageι (globalUnionGraphMap ℂ hn hm hsum)

/-- For positive input lengths, a monomial triple lifted to the actual graph
closure has positive Littlewood–Richardson coefficient. -/
theorem coefficient_pos_of_monomialGraphPoint
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ hsum)] (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : RessayreSufficiency ((D .left).colLen 0) ((D .right).colLen 0))
    (z : Spec (CommRingCat.of ℂ) ⟶ globalUnionGraphClosure ℂ hn hm hsum)
    (hz : z ≫ jΓ = pΓ) :
    0 < LR.coefficient (D .left) (D .right) (D .output) := by
  have hFixed (t : ℂˣ) (a : TripleChartRing ℂ L M N) :
      p (tripleChartScale ℂ L M N 1 t a) = p a :=
    DFunLike.congr_fun (monomialTripleChartPoint_comp_tripleChartScale ℂ D hs 1 t) a
  have hDiv := fixedGraphRows_hornDivisibilities L M N hn hm hsum hSocle p hFixed z
    (hz.trans (monomialTripleChartPoint_factor ℂ D hs hn hm).symm)
  have hSize : (D .output).card = (D .left).card + (D .right).card := by
    rw [hs.1, hs.2.1, hs.2.2]
  refine coefficient_pos_of_affine_horn_row_dvd (D .left) (D .right) (D .output) hSize hCone
    (fixedTripleRowsLeft L M N p hFixed) (fixedTripleRowsRight L M N p hFixed)
    (fixedTripleRowsOutput L M N p hFixed) ?_ ?_ ?_ hDiv
  · intro i
    rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]
  · intro i
    rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]
  · intro i
    rw [← rowLen_degreeDiagram, fixedChartRows_degreeDiagram]

/-- For positive input lengths, membership of the monomial point in the
topological closure of the disjoint-union graph implies LR positivity. -/
theorem coefficient_pos_of_monomialGraphMembership
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ hsum)] (hSocle : punctualOrderedFiberSocleOne ℂ)
    (hCone : RessayreSufficiency ((D .left).colLen 0) ((D .right).colLen 0))
    (hp : pΓ (IsLocalRing.closedPoint ℂ) ∈ closure (Set.range (G))) :
    0 < LR.coefficient (D .left) (D .right) (D .output) := by
  rw [← range_globalUnionGraphClosure ℂ hn hm hsum] at hp
  obtain ⟨z, hz⟩ := exists_fieldPointLift_of_mem_range jΓ (pΓ) hp
  exact coefficient_pos_of_monomialGraphPoint D hn hm hs hSocle hCone z hz

end QtSelection.Geometry.HamiltonianFlow
