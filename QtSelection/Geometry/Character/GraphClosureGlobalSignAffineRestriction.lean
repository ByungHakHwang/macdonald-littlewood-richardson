import QtSelection.Geometry.Character.GraphClosureGlobalSignAffineAction
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartRestriction
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartScalars
import QtSelection.Geometry.Character.GraphClosureGlobalSignFrames
import QtSelection.Geometry.Character.GraphClosureGlobalSignSectionEquiv

/-!
# Native affine coordinates for the restriction of the sign eigensheaves
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.Canonical
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false
set_option maxHeartbeats 1500000

section Weighted

variable {X : Scheme.{u}} {M : X.Modules} (W : X.Opens)
  {G : Type u} [Finite G] (ρ : G → End M) (χ : G → ℤ)
  {R T : Type u} [CommRing R] [AddCommGroup T] [Module R T]
  (scalar : Γ(X, W) ≃+* R)

local instance : RingHomInvPair scalar.toRingHom scalar.symm.toRingHom := RingHomInvPair.of_ringEquiv scalar
local instance : RingHomInvPair scalar.symm.toRingHom scalar.toRingHom := RingHomInvPair.of_ringEquiv scalar.symm

variable (e : Γ(M, W) ≃ₛₗ[scalar.toRingHom] T) (action : G → T →ₗ[R] T)
  (hAction : ∀ g x, e ((ρ g).asHom.app W x) = action g (e x))
  (weight : G → R) (hWeight : ∀ g, (χ g : R) = weight g)

include hAction hWeight

omit [Finite G] in
private theorem mem_weightedSignSpace_iff (x : Γ(M, W)) :
    x ∈ schemeModuleSectionSignSpace ρ χ W ↔
      e x ∈ SignIdeal.commonCharacterEigenspace action weight := by
  rw [mem_schemeModuleSectionSignSpace, SignIdeal.mem_commonCharacterEigenspace]
  have hs (g : G) : e (χ g • x) = weight g • e x := by
    rw [← hWeight g, map_zsmul, Int.cast_smul_eq_zsmul]
  constructor
  · intro hx g
    rw [← hAction, hx g, hs]
  · intro hx g
    apply e.injective
    rw [hAction, hx g, hs]

private def weightedSignSectionsEquiv : Γ(schemeModuleSignEigensheaf ρ χ, W) ≃ₛₗ[scalar.toRingHom]
    SignIdeal.commonCharacterEigenspace action weight := by
  let s := schemeModuleSignEigensheafSectionsEquiv ρ χ W
  let v := mem_weightedSignSpace_iff W ρ χ scalar e action hAction weight hWeight
  let a : schemeModuleSectionSignSpace ρ χ W ≃ₛₗ[scalar.toRingHom]
      SignIdeal.commonCharacterEigenspace action weight :=
    { toFun := fun x ↦ ⟨e x.val, (v x.val).mp x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, (v _).mpr (by simpa only [e.apply_symm_apply] using y.property)⟩
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smulₛₗ e _ _) }
  exact s.trans a

private theorem weightedSignSectionsEquiv_apply_coe (x : Γ(schemeModuleSignEigensheaf ρ χ, W)) :
    (weightedSignSectionsEquiv W ρ χ scalar e action hAction weight hWeight x : T) =
      e ((schemeModuleSignEigensheafι ρ χ).app W x) := by
  change e ((schemeModuleSignEigensheafSectionsEquiv ρ χ W x).val) = _
  rw [schemeModuleSignEigensheafSectionsEquiv_apply_coe]

end Weighted

section Chart

variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
  (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords E)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
  [chartOpen : IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

local notation "LeftRing" => orderedChartFiberRing K D R
local notation "RightRing" => orderedChartFiberRing K E R
local notation "InputRing" => LeftRing ⊗[R] RightRing
local notation "MatchIdeal" => orderedChartMatchingIdeal K D E L R
local notation "chart" => hilbertChartTriple K D E L R hn hm h
local notation "V" => (chart).opensRange
local notation "Ambient" => unionGraphAmbient K hn hm h
local notation "ChartScalar" => Γ(Ambient, V)
local notation "InputSign" => graphOrderedInputSignSheaf K hn hm h
local notation "MatchingSign" => graphOrderedMatchingSignSheaf K hn hm h
local notation "restriction" => graphOrderedSignRestriction K hn hm h
local notation "eScalar" => graphAmbientCoefficientEquiv (R := R) (chart)
local notation "Perms" => graphSignBlockPerm K n m
local notation "χ" => graphBlockSign K (n := n) (m := m)
local notation "ρIn" => (fun g : Perms ↦ graphOrderedInputModuleAction g.1 g.2 K hn hm h)
local notation "ρOut" => (fun g : Perms ↦ graphOrderedMatchingModuleAction g.1 g.2 K hn hm h)

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra

local instance : RingHomInvPair (eScalar).toRingHom (eScalar).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (eScalar)
local instance : RingHomInvPair (eScalar).symm.toRingHom (eScalar).toRingHom :=
  RingHomInvPair.of_ringEquiv (eScalar).symm

/-- The native affine coordinates on both sign spaces and the formula for the
restriction of sign sections in those coordinates. -/
structure GraphOrderedSignChartCoordinates where
  input : Γ(InputSign, V) ≃ₛₗ[(eScalar).toRingHom] graphChartInputSignSpace K D E R hn hm
  matching : Γ(MatchingSign, V) ≃ₛₗ[(eScalar).toRingHom]
    orderedChartMatchingQuotientSignSpace K D E L R hn hm
  restriction_apply_coe : ∀ x : Γ(InputSign, V),
    (matching ((restriction).app V x) : InputRing ⧸ MatchIdeal) =
      Ideal.Quotient.mk MatchIdeal (input x : InputRing)

omit [Field K] [Algebra ℚ K] [Algebra K R] in
private theorem chart_int_sign (g : Perms) : ((χ) g : R) = orderedMatchingBlockSign R g :=
  Int.cast_mul _ _

/-- The native sign sections of the input algebra in tensor coordinates. -/
def graphOrderedInputSignChartSectionsEquiv :
    Γ(InputSign, V) ≃ₛₗ[(eScalar).toRingHom] graphChartInputSignSpace K D E R hn hm := by
  let e := graphOrderedInputChartSectionsSemilinearEquiv K D E L R hn hm h
  let lin (g : Perms) := (orderedChartMatchingRelabel K D E R hn hm g.1 g.2).toLinearMap
  have action (g : Perms) (x : Γ(graphOrderedInputModule K hn hm h, V)) :
      e (((ρIn) g).asHom.app V x) = lin g (e x) :=
    graphOrderedInputModuleAction_app_chart K D E L R hn hm h g.1 g.2 x
  exact weightedSignSectionsEquiv V (ρIn) (χ) (eScalar) e lin action
    (orderedMatchingBlockSign R) (chart_int_sign K R)

omit [Algebra ℚ K] [Algebra K R] [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R] in
private theorem orderedChartMatchingQuotientRelabel_pair (g : Perms) :
    orderedChartMatchingQuotientRelabel K D E L R hn hm g =
      orderedChartMatchingQuotientRelabel K D E L R hn hm (g.1, g.2) :=
  rfl

private theorem graphOrderedMatchingSemilinear_action_app (g : Perms)
    (x : Γ(graphOrderedMatchingModule K hn hm h, V)) :
    graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h
        ((graphOrderedMatchingModuleAction g.1 g.2 K hn hm h).asHom.app V x) =
      (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap
        (graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h x) := by
  rw [graphOrderedMatchingChartSectionsSemilinearEquiv_apply,
    graphOrderedMatchingChartSectionsSemilinearEquiv_apply, AlgEquiv.toLinearMap_apply,
    orderedChartMatchingQuotientRelabel_pair K D E L R hn hm g]
  exact graphOrderedMatchingModuleAction_app_chart K D E L R hn hm h g.1 g.2 x

/- The action notation is a lambda, so its application stays a beta-redex in the statements
of the generic sign lemmas. `congrArg` reduces it outside the coercion of the equivalence. -/
private theorem graphOrderedMatchingSemilinear_action (g : Perms)
    (x : Γ(graphOrderedMatchingModule K hn hm h, V)) :
    graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h (((ρOut) g).asHom.app V x) =
      (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap
        (graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h x) :=
  (@congrArg _ _ ((ρOut) g) (graphOrderedMatchingModuleAction g.1 g.2 K hn hm h)
    (fun a ↦ graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h (a.asHom.app V x))
    rfl).trans (graphOrderedMatchingSemilinear_action_app K D E L R hn hm h g x)

/-- The native sign sections of the matching algebra in quotient coordinates. -/
def graphOrderedMatchingSignChartSectionsEquiv :
    Γ(MatchingSign, V) ≃ₛₗ[(eScalar).toRingHom] orderedChartMatchingQuotientSignSpace K D E L R hn hm := by
  let e := graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h
  let lin (g : Perms) := (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap
  have action (g : Perms) (x : Γ(graphOrderedMatchingModule K hn hm h, V)) :
      e (((ρOut) g).asHom.app V x) = lin g (e x) :=
    graphOrderedMatchingSemilinear_action K D E L R hn hm h g x
  exact weightedSignSectionsEquiv V (ρOut) (χ) (eScalar) e lin action
    (orderedMatchingBlockSign R) (chart_int_sign K R)

@[simp]
theorem graphOrderedInputSignChartSectionsEquiv_apply_coe (x : Γ(InputSign, V)) :
    (graphOrderedInputSignChartSectionsEquiv K D E L R hn hm h x : InputRing) =
    graphOrderedInputChartSectionsEquiv K D E L R hn hm h
      ((schemeModuleSignEigensheafι (ρIn) (χ)).app V x) :=
  weightedSignSectionsEquiv_apply_coe V (ρIn) (χ) (eScalar)
    (graphOrderedInputChartSectionsSemilinearEquiv K D E L R hn hm h)
    (fun g ↦ (orderedChartMatchingRelabel K D E R hn hm g.1 g.2).toLinearMap)
    (fun g z ↦ graphOrderedInputModuleAction_app_chart K D E L R hn hm h g.1 g.2 z)
    (orderedMatchingBlockSign R) (chart_int_sign K R) x

@[simp]
theorem graphOrderedMatchingSignChartSectionsEquiv_apply_coe (x : Γ(MatchingSign, V)) :
    (graphOrderedMatchingSignChartSectionsEquiv K D E L R hn hm h x : InputRing ⧸ MatchIdeal) =
    graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h
      ((schemeModuleSignEigensheafι (ρOut) (χ)).app V x) :=
  weightedSignSectionsEquiv_apply_coe V (ρOut) (χ) (eScalar)
    (graphOrderedMatchingChartSectionsSemilinearEquiv K D E L R hn hm h)
    (fun g ↦ (orderedChartMatchingQuotientRelabel K D E L R hn hm g).toLinearMap)
    (graphOrderedMatchingSemilinear_action K D E L R hn hm h)
    (orderedMatchingBlockSign R) (chart_int_sign K R) x

private theorem graphOrderedSignChartCoordinates_restriction_apply_coe (x : Γ(InputSign, V)) :
    (graphOrderedMatchingSignChartSectionsEquiv K D E L R hn hm h ((restriction).app V x) :
        InputRing ⧸ MatchIdeal) =
      Ideal.Quotient.mk MatchIdeal (graphOrderedInputSignChartSectionsEquiv K D E L R hn hm h x : InputRing) := by
  rw [graphOrderedMatchingSignChartSectionsEquiv_apply_coe, graphOrderedInputSignChartSectionsEquiv_apply_coe]
  exact graphOrderedSignRestriction_app_chart_quotient K D E L R hn hm h x

/-- Actual local section comparisons carry the native global sign restriction
to the quotient of the ordered input coordinate algebra. -/
def graphOrderedSignChartCoordinates : GraphOrderedSignChartCoordinates K D E L R hn hm h where
  input := graphOrderedInputSignChartSectionsEquiv K D E L R hn hm h
  matching := graphOrderedMatchingSignChartSectionsEquiv K D E L R hn hm h
  restriction_apply_coe := graphOrderedSignChartCoordinates_restriction_apply_coe K D E L R hn hm h

end Chart
end QtSelection.Geometry.Character
