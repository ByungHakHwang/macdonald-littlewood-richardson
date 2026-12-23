import QtSelection.Geometry.AffineFamily.InvariantResidualLineBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedLargerAffine

/-!
# Affine charts of the actual fixed-larger incidence
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "Y" => fixedLargerNested S A G
local notation "p" => fixedLargerNestedToBase S A G
local notation "Mtx" => residualSublineShiftMatrix G (fun _ ↦ 0) basis
local notation "affineRing" j => InvariantLineChartRing (Mtx) j
local notation "GT" => G.baseChange (algebraMap A T)
local notation "E" => fixedLargerNestedPointEquivSubfamily S A G T
set_option hygiene true

variable (S A : Type u) [CommRing S] [CommRing A] [Algebra S A] {n : ℕ}
  (G : AffineFamily PlaneVar A (n + 1))
  {ι : Type u} [Fintype ι] [DecidableEq ι]
  (basis : Module.Basis ι A (Plane (R := A) ⧸ G.ideal))

variable (T : Type u) [CommRing T] [Algebra S T] [Algebra A T] [IsScalarTower S A T]

/-- A point of the actual nested incidence lies in the invariant chart
when the indicated coordinate trivializes its residual line. -/
abbrev FixedLargerInvariantChartPoint (j : ι) :=
  {z : FixedLargerNestedPoint S A G T //
    Function.Bijective (lineCoordinate (invariantResidualCoordinateLine G basis ((E) z)).line j)}

/-- The invariant-chart functor on affine points is represented by its
explicit polynomial quotient ring. -/
def fixedLargerInvariantChartPointEquiv (j : ι) :
    FixedLargerInvariantChartPoint S A G basis T j ≃ ((affineRing j) →ₐ[A] T) :=
  ((E).subtypeEquiv (fun _ ↦ invariantResidualCoordinateLine_chart_iff G basis j _)).trans
    (invariantResidualChartPointEquiv G basis T j)

variable (j : ι)

/-- The universal invariant line defines an actual map from the chart
spectrum to the nested incidence. -/
def fixedLargerInvariantChartMap : Spec (CommRingCat.of (affineRing j)) ⟶ Y :=
  ((fixedLargerInvariantChartPointEquiv S A G basis (affineRing j) j).symm
    (AlgHom.id A (affineRing j))).val.val

@[reassoc]
theorem fixedLargerInvariantChartMap_overBase :
    fixedLargerInvariantChartMap S A G basis j ≫ p = Spec.algebraMap A (affineRing j) :=
  ((fixedLargerInvariantChartPointEquiv S A G basis (affineRing j) j).symm
    (AlgHom.id A (affineRing j))).val.property

/-- Base-changing the universal map classifies the actual normalized line
with the coefficients read by the given chart-algebra map. -/
theorem fixedLargerInvariantChartMap_comp (g : (affineRing j) →ₐ[A] T) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫ fixedLargerInvariantChartMap S A G basis j =
      ((fixedLargerInvariantChartPointEquiv S A G basis T j).symm g).val.val := by
  let z := ((fixedLargerInvariantChartPointEquiv S A G basis (affineRing j) j).symm
    (AlgHom.id A (affineRing j))).val
  let zg : FixedLargerNestedPoint S A G T := ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ z.val, by
    rw [Category.assoc, z.property, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    exact congrArg (fun f : A →+* T ↦ Spec.map (CommRingCat.ofHom f)) (AlgHom.comp_algebraMap g)⟩
  let y := ((fixedLargerInvariantChartPointEquiv S A G basis T j).symm g).val
  have hNat := fixedLargerNestedPointEquivSubfamily_baseChange_val S A G (affineRing j) g z
  change ((E) zg).val = _ at hNat
  have hEq : zg = y := by
    apply (E).injective
    apply subfamily_eq_of_containmentKernel_eq (GT)
    apply Submodule.comap_injective_of_surjective
      (f := (residualSublineChartBasis G basis T).equivFun.symm.toLinearMap)
      (residualSublineChartBasis G basis T).equivFun.symm.surjective
    rw [← invariantResidualCoordinateLine_eq_comap, ← invariantResidualCoordinateLine_eq_comap]
    let FT := (fixedLargerNestedPointEquivSubfamily S A G (affineRing j)) z
    let : Algebra (affineRing j) T := g.toRingHom.toAlgebra
    let : IsScalarTower A (affineRing j) T :=
      IsScalarTower.of_algebraMap_eq' (AlgHom.comp_algebraMap g).symm
    have hh : (GT).ideal ≤ (FT.val.baseChange (algebraMap (affineRing j) T)).ideal :=
      hNat ▸ ((E) zg).property
    have hEqFamily : (E) zg = (⟨FT.val.baseChange (algebraMap (affineRing j) T), hh⟩ : ContainedSubfamily (GT)) :=
      Subtype.ext hNat
    rw [hEqFamily, ← invariantResidualCoordinateLine_baseChange G basis FT hh]
    have hy := invariantResidualChartPointEquiv_symm_line G basis j g
    rw [show (E) y =
      ((invariantResidualChartPointEquiv G basis T j).symm g).val from
      (E).apply_symm_apply ((invariantResidualChartPointEquiv G basis T j).symm g).val]
    rw [hy]
    have hz := invariantResidualChartPointEquiv_symm_line G basis j (AlgHom.id A (affineRing j))
    have hFT : FT = ((invariantResidualChartPointEquiv G basis (affineRing j) j).symm
        (AlgHom.id A (affineRing j))).val :=
      (fixedLargerNestedPointEquivSubfamily S A G (affineRing j)).apply_symm_apply _
    rw [← hFT] at hz
    rw [hz, lineBaseChange_span_singleton]
    rfl
  exact congrArg Subtype.val hEq

/-- The coefficient-preserving map read from a factorization through the affine chart. -/
def factorChartAlgHom (z : FixedLargerNestedPoint S A G T)
    (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (affineRing j)))
    (hv : v ≫ fixedLargerInvariantChartMap S A G basis j = z.val) : (affineRing j) →ₐ[A] T := by
  let q := (Spec.preimage v).hom
  refine ⟨q, fun a ↦ ?_⟩
  have he : Spec.map (CommRingCat.ofHom q) ≫ Spec.algebraMap A (affineRing j) = Spec.algebraMap A T := by
    rw [show Spec.map (CommRingCat.ofHom q) = v from Spec.map_preimage v,
      ← fixedLargerInvariantChartMap_overBase S A G basis j, ← Category.assoc, hv, z.property]
  rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at he
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) a

omit [Algebra S T] [IsScalarTower S A T] in
theorem factorChartAlgHom_map (z : FixedLargerNestedPoint S A G T)
    (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (affineRing j)))
    (hv : v ≫ fixedLargerInvariantChartMap S A G basis j = z.val) :
    Spec.map (CommRingCat.ofHom (factorChartAlgHom S A G basis T j z v hv).toRingHom) = v :=
  Spec.map_preimage v

/-- A factorization through this chart makes its coordinate invertible
on the residual line. -/
theorem fixedLargerInvariantChartMap_factor_condition (z : FixedLargerNestedPoint S A G T)
    (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (affineRing j)))
    (hv : v ≫ fixedLargerInvariantChartMap S A G basis j = z.val) :
    Function.Bijective (lineCoordinate (invariantResidualCoordinateLine G basis ((E) z)).line j) := by
  let e := fixedLargerInvariantChartPointEquiv S A G basis T j
  let g := factorChartAlgHom S A G basis T j z v hv
  have hComp := fixedLargerInvariantChartMap_comp S A G basis T j g
  rw [factorChartAlgHom_map, hv] at hComp
  have hz : (e.symm g).val = z := Subtype.ext hComp.symm
  exact hz ▸ (e.symm g).property

/-- Factoring uniquely through the actual chart is exactly the condition
that its coordinate is invertible on the residual line. -/
theorem fixedLargerInvariantChartMap_existsUnique_factor (z : FixedLargerNestedPoint S A G T) :
    (∃! v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (affineRing j)),
      v ≫ fixedLargerInvariantChartMap S A G basis j = z.val) ↔
      Function.Bijective (lineCoordinate (invariantResidualCoordinateLine G basis ((E) z)).line j) := by
  let e := fixedLargerInvariantChartPointEquiv S A G basis T j
  constructor
  · rintro ⟨v, hv, _⟩
    exact fixedLargerInvariantChartMap_factor_condition S A G basis T j z v hv
  · intro hz
    let x : FixedLargerInvariantChartPoint S A G basis T j := ⟨z, hz⟩
    let g := e x
    let v := Spec.map (CommRingCat.ofHom g.toRingHom)
    have hv : v ≫ fixedLargerInvariantChartMap S A G basis j = z.val := by
      rw [fixedLargerInvariantChartMap_comp S A G basis T j g]
      exact congrArg (fun w : FixedLargerInvariantChartPoint S A G basis T j ↦ w.val.val)
        (e.symm_apply_apply x)
    refine ⟨v, hv, fun w hw ↦ ?_⟩
    let k := factorChartAlgHom S A G basis T j z w hw
    have hComp := fixedLargerInvariantChartMap_comp S A G basis T j k
    rw [factorChartAlgHom_map, hw] at hComp
    have hk : e.symm k = x := Subtype.ext (Subtype.ext hComp.symm)
    have hk' : k = g := (e.apply_symm_apply k).symm.trans (congrArg e hk)
    calc
      w = Spec.map (CommRingCat.ofHom k.toRingHom) := (factorChartAlgHom_map S A G basis T j z w hw).symm
      _ = v := by rw [hk']

end QtSelection.Geometry.MonomialChart.Atlas
