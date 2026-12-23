import QtSelection.Geometry.Character.MonomialMatchingSignEuler
import QtSelection.Geometry.Character.ActualGraphMatchingTransport
import QtSelection.Geometry.Character.FramedPointTorEulerBaseChange

/-!
# Comparing the affine sign Euler trace with the original graph stalk
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Replication MonomialChart.Atlas MonomialChart.Representable Koszul QtSelection.Macdonald

set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
set_option hygiene false
local notation "X" => monomialFerrersIndexOfCard D hD
local notation "Y" => monomialFerrersIndexOfCard E hE
local notation "Z" => monomialFerrersIndexOfCard L hL
local notation "R" => TripleChartRing K X Y Z
local notation "CL" => CoordinateRing K (ferrersWords X)
local notation "CM" => CoordinateRing K (ferrersWords Y)
local notation "CN" => CoordinateRing K (ferrersWords Z)
local notation "h" => Nat.add_pos_left hn m
local notation "family" => (fun t : Role ↦ match t with
  | .left => D
  | .right => E
  | .output => L)
local notation "sizes" => (And.intro hD (And.intro hE hL))
local notation "ι" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "p" => monomialTripleChartPoint K (family) (sizes)
local notation "geometricA" => (Units.map (RingHom.toMonoidHom l) (Units.mk0 qParameter qParameter_ne_zero))⁻¹
local notation "geometricB" => Units.map (RingHom.toMonoidHom l) (Units.mk0 tParameter tParameter_ne_zero)
local notation "a" => (geometricA)⁻¹
local notation "b" => (geometricB)⁻¹
local notation "I" => graphClosureChartIdeal K X Y Z R hn hm h
local notation "J" => RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.stalkMap (ι) (z (IsLocalRing.closedPoint K))))
local notation "f" => actualGraphChartGermRingHom K X Y Z hn hm z germ
set_option hygiene true

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D E L : YoungDiagram) (hD : D.card = n) (hE : E.card = m) (hL : L.card = n + m)
variable (hn : 0 < n) (hm : 0 < m)

local instance monomialEulerStalkInputRing : CommRing (CL ⊗[K] CM) :=
  @Algebra.TensorProduct.instCommRing K CL CM inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialEulerStalkInputAlgebra : Algebra K (CL ⊗[K] CM) :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL) («B» := CM)
local instance monomialEulerStalkChartRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K (CL ⊗[K] CM) CN
    inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialEulerStalkChartAlgebra : Algebra K R :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL ⊗[K] CM) («B» := CN)

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]
variable [Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

variable (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
variable (germ : ActualGraphChartGerm K (monomialFerrersIndexOfCard D hD) (monomialFerrersIndexOfCard E hE)
  (monomialFerrersIndexOfCard L hL) hn hm z)

variable (l : QTField →+* K)

local notation "S" => ambientStalkAtGraphPoint K hn hm h z

set_option maxHeartbeats 3000000 in
/-- Flat base change from the actual monomial chart to the original graph
stalk preserves its weighted sign Euler trace in each finite truncation. -/
theorem monomialMatchingSignEulerTrace_eq_actualGraphStalk
    (hSocle : punctualOrderedFiberSocleOne K)
    (hz : z ≫ ι = globalGraphMonomialPoint K (family) hn hm sizes) (r : ℕ) :
    let g := monomialGraphMatchingSignAction K X Y Z hn hm z germ (family) sizes geometricA geometricB hz
    monomialMatchingSignEulerTrace K D E L hD hE hL hn hm a b r =
      actualGraphWeightedPointEulerTrace K (family) hn hm sizes z l hz g r := by
  let : Algebra K S := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let θ := (actualGraphStalkPointAlgebraHom K (family) hn hm sizes z hz).comp
    (actualAmbientToGraphStalk K hn hm z)
  let α := tripleChartScale K X Y Z a b
  let β := actualAmbientStalkTorusAlgEquiv K (family) hn hm sizes z geometricA geometricB hz
  let h₁ := tripleChartScale_algebraMap_left K X Y Z a b
  let h₂ := tripleChartScale_algebraMap_middle K X Y Z a b
  let h₃ := tripleChartScale_algebraMap_output K X Y Z a b
  let v := orderedChartMatchingQuotientSignScale K X Y Z R a b α.toRingHom hn hm
    (h₁ := h₁) (h₂ := h₂) (h₃ := h₃)
  let g := monomialGraphMatchingSignAction K X Y Z hn hm z germ (family) sizes geometricA geometricB hz
  let w := orderedMatchingDeterminantWeight K X Y a b
  have hOpen : IsOpenImmersion (hilbertChartTriple K X Y Z R hn hm h) := by
    rw [hilbertChartTriple_eq_chartTripleInclusion]
    infer_instance
  obtain ⟨i, hi⟩ := graphClosureChart_exists_weightedSignFrame_of_flat_of_socle K X Y Z R hn hm h
    hOpen hSocle a b α.toRingHom h₁ h₂ h₃
  obtain ⟨j, hj⟩ := monomialGraphMatchingSignAction_exists_quotientFrame K X Y Z hn hm z germ (family) sizes
    hSocle geometricA geometricB hz
  have hw : IsUnit (algebraMap K R w) := by
    apply IsUnit.map (algebraMap K R)
    exact ((a).isUnit.pow _).mul ((b).isUnit.pow _)
  have hj' : (g (j.inv (1 : S ⧸ J)) : monomialGraphMatchingSignModule K X Y Z hn hm z germ) =
      f (algebraMap K R w) • j.inv (1 : S ⧸ J) := by
    rw [actualGraphChartGermRingHom_algebraMap K X Y Z hn hm z germ]
    apply j.toLinearEquiv.injective
    change j.hom (g (j.inv (1 : S ⧸ J))) = j.hom (algebraMap K S w • j.inv (1 : S ⧸ J))
    have hScalar := j.hom.hom.map_smul (algebraMap K S w) (j.inv (1 : S ⧸ J))
    change j.hom (algebraMap K S w • j.inv (1 : S ⧸ J)) =
      algebraMap K S w • j.hom (j.inv (1 : S ⧸ J)) at hScalar
    rw [ModuleCat.hom_inv_apply] at hScalar
    exact hj.trans ((mul_one (Ideal.Quotient.mk J (algebraMap K S w))).symm.trans hScalar.symm)
  have hPoint : θ.toRingHom.comp f = (p).toRingHom := by
    rw [actualGraphStalkPointAlgebraHom_comp_ambientToGraph]
    exact actualGraphChartGermRingHom_comp_eval K X Y Z hn hm z germ (p).toRingHom
      ((monomialTripleChartPoint_factor K (family) sizes hn hm).trans hz.symm)
  have hA : ∀ r, (θ.toRingHom.comp f) (α r) = (θ.toRingHom.comp f) r := by
    rw [hPoint]
    exact monomialTripleChartPoint_eval_scale K a b D E L hD hE hL
  have hB : ∀ r, θ.toRingHom (β r) = θ.toRingHom r :=
    AlgHom.congr_fun (actualAmbientStalkTorusAlgEquiv_fixed_point K (family) hn hm sizes z geometricA geometricB hz)
  have hsR : (θ.toRingHom.comp f).comp (algebraMap K R) = RingHom.id K := by
    rw [hPoint]
    exact RingHom.ext fun k ↦ ((p).commutes k).trans (Algebra.algebraMap_self_apply k)
  have hsS : θ.toRingHom.comp (algebraMap K S) = RingHom.id K :=
    RingHom.ext fun k ↦ (θ.commutes k).trans (Algebra.algebraMap_self_apply k)
  have hComp : ∀ r, f (α r) = β (f r) :=
    actualGraphChartGermRingHom_scale K X Y Z hn hm z germ (family) sizes geometricA geometricB hz
  have hTrace := pointTorEuler_eq_of_cyclicFrames_flatBaseChange (f) θ.toRingHom
    (actualGraphChartGermRingHom_flat K X Y Z hn hm z germ) hsR hsS
    α.toRingEquiv β.toRingEquiv hComp hA hB v g I J
    (actualGraphChartGermRingHom_map_graphIdeal K X Y Z hn hm z germ).symm i j
    (algebraMap K R w) hw hi hj' r
  have hTransport (x : R →+* K) (hx : θ.toRingHom.comp f = x)
      (hFix : ∀ r, x (α r) = x r) :
      let : Algebra R K := x.toAlgebra
      let : Algebra S K := θ.toRingHom.toAlgebra
      pointTorSemilinearEulerTrace K R α.toRingEquiv hFix v r =
        pointTorSemilinearEulerTrace K S β.toRingEquiv hB g r := by
    subst x
    exact hTrace
  exact hTransport (p).toRingHom hPoint (monomialTripleChartPoint_eval_scale K a b D E L hD hE hL)

end QtSelection.Geometry.Character
