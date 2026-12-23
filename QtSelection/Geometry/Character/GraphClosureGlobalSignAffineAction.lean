import QtSelection.Geometry.Character.GraphClosureGlobalSignChartAction
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient
import QtSelection.Geometry.Punctual.OrderedMatchingSignEigenspace

/-!
# Geometric block actions on the actual ordered matching charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.MonomialChart.Atlas
open QtSelection.Geometry.MonomialChart.Representable
open scoped TensorProduct

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false

section Mono
variable (K : Type u) [Field K] [Algebra ℚ K] {n m : ℕ}
  (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

/-- The ambient Hilbert point and the two ordered inputs determine the ordered
matching triple, including on non-reduced test schemes. -/
instance orderedUnionTripleToInputsOverAmbient_mono :
    Mono (orderedUnionTripleToInputsOverAmbient K hn hm h) where
  right_cancellation {W} i j e := by
    have hi : i ≫ orderedUnionTripleToInput K hn hm h =
        j ≫ orderedUnionTripleToInput K hn hm h := by
      have he := congrArg (fun q : W ⟶ orderedGraphInputsOverAmbient K hn hm h ↦
        q ≫ pullback.fst (isospectralPairToHilbert K hn hm) _) e
      simpa only [Category.assoc, orderedUnionTripleToInputsOverAmbient, pullback.lift_fst] using he
    have ha : i ≫ orderedUnionTripleToAmbient K hn hm h =
        j ≫ orderedUnionTripleToAmbient K hn hm h := by
      simpa only [Category.assoc, orderedUnionTripleToInputsOverAmbient_toAmbient] using
        congrArg (fun q ↦ q ≫ orderedGraphInputsToAmbient K hn hm h) e
    have ho : i ≫ orderedUnionTripleToOutput K hn hm h =
        j ≫ orderedUnionTripleToOutput K hn hm h := by
      apply isospectral_hom_ext K h
      · have he := congrArg (fun q : W ⟶ unionGraphAmbient K hn hm h ↦
          q ≫ pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h)) ha
        rw [Category.assoc i, Category.assoc j, orderedUnionTripleToAmbient_snd K hn hm h] at he
        simpa only [Category.assoc] using he
      · calc
          _ = i ≫ orderedUnionTripleToOrdered K hn hm h := by
            simpa only [Category.assoc] using congrArg (i ≫ ·)
              (orderedUnionTripleToOrdered_eq_output K hn hm h).symm
          _ = j ≫ orderedUnionTripleToOrdered K hn hm h := by
            simpa only [Category.assoc, orderedUnionTripleToOrdered] using
              congrArg (fun q ↦ q ≫ isospectralPairAppend K hn hm) hi
          _ = _ := by
            simpa only [Category.assoc] using congrArg (j ≫ ·)
              (orderedUnionTripleToOrdered_eq_output K hn hm h)
    apply (cancel_mono (orderedUnionTripleIso K hn hm h).hom).mp
    apply pullback.hom_ext
    · simpa only [Category.assoc, orderedUnionTripleToInput] using hi
    · simpa only [Category.assoc, orderedUnionTripleToOutput] using ho

end Mono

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
  (σ : Equiv.Perm (OrderedLabel.{u} n)) (τ : Equiv.Perm (OrderedLabel.{u} m))

local notation "MatchIdeal" => orderedChartMatchingIdeal K D E L R
local notation "chart" => hilbertChartTriple K D E L R hn hm h
local notation "inputChart" => graphOrderedInputChart K D E L R hn hm h
local notation "matchChart" => graphOrderedMatchingChart K D E L R hn hm h
local notation "projection" => orderedUnionTripleToInputsOverAmbient K hn hm h
local notation "inputRelabel" => orderedGraphInputsBlockRelabel σ τ K hn hm h
local notation "matchRelabel" => orderedUnionTripleBlockRelabel σ τ K hn hm h
local notation "relabelU" => orderedChartMatchingRelabel K D E R hn hm σ τ
local notation "relabelQ" => orderedChartMatchingQuotientRelabel K D E L R hn hm (σ, τ)
local notation "specU" => Spec.map (CommRingCat.ofHom (relabelU).toRingHom)
local notation "specQ" => Spec.map (CommRingCat.ofHom (relabelQ).toRingHom)
local notation "specQuotient" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk MatchIdeal))

attribute [local instance] QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputCommRing
  QtSelection.Geometry.MonomialChart.Atlas.orderedChartInputAlgebra

/-- On the actual input chart, relabelling is the tensor product of the two
coordinate relabellings. -/
theorem graphOrderedInputChart_relabel : (specU) ≫ inputChart = (inputChart) ≫ inputRelabel := by
  apply pullback.hom_ext
  · simp only [Category.assoc, graphOrderedInputChart_toInput, orderedGraphInputsBlockRelabel,
      pullback.map, pullback.lift_fst, ← Category.assoc (inputChart), graphOrderedInputChart_toInput]
    exact orderedGraphTensorChart_relabel K D E R hn hm σ τ (affineOrderedInputPair K D E R hn hm)
      (affineOrderedInputPair_fst_spec K D E R hn hm) (affineOrderedInputPair_snd_spec K D E R hn hm)
  · change ((specU) ≫ inputChart) ≫ orderedGraphInputsToAmbient K hn hm h =
      ((inputChart) ≫ inputRelabel) ≫ orderedGraphInputsToAmbient K hn hm h
    rw [Category.assoc, Category.assoc, orderedGraphInputsBlockRelabel_toAmbient,
      graphOrderedInputChart_toAmbient]
    exact spec_algHom_comp_algebraMap_assoc (relabelU).toAlgHom _

omit [Algebra ℚ K] [Algebra K R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R] in
private theorem spec_matchingQuotient_relabel : (specQ) ≫ specQuotient = (specQuotient) ≫ specU := by
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

/-- The native matching-chart action is relabelling of the quotient of the
input tensor ring. -/
theorem graphOrderedMatchingChart_relabel : (specQ) ≫ matchChart = (matchChart) ≫ matchRelabel := by
  apply (cancel_mono (projection)).mp
  calc
    _ = (specQ) ≫ specQuotient ≫ inputChart := by
      rw [Category.assoc, graphOrderedMatchingChart_quotient_square]
    _ = (specQuotient) ≫ (specU) ≫ inputChart := by
      rw [← Category.assoc, spec_matchingQuotient_relabel, Category.assoc]
    _ = (specQuotient) ≫ (inputChart) ≫ inputRelabel := by rw [graphOrderedInputChart_relabel]
    _ = (matchChart) ≫ (projection) ≫ inputRelabel := by
      rw [← Category.assoc, graphOrderedMatchingChart_quotient_square, Category.assoc]
    _ = _ := by
      rw [← orderedUnionTripleBlockRelabel_toInputsOverAmbient, Category.assoc]

variable [IsOpenImmersion (hilbertChartTriple K D E L R hn hm h)]

/-- The global input endomorphism acts on affine sections by the native
coordinate relabelling. -/
theorem graphOrderedInputModuleAction_app_chart
    (x : Γ(graphOrderedInputModule K hn hm h, (chart).opensRange)) :
    graphOrderedInputChartSectionsEquiv K D E L R hn hm h
      ((graphOrderedInputModuleAction σ τ K hn hm h).asHom.app (chart).opensRange x) =
    relabelU (graphOrderedInputChartSectionsEquiv K D E L R hn hm h x) :=
  graphChartSections_mapOver (graphOrderedInputChart_isPullback K D E L R hn hm h)
    (graphOrderedInputChart_isPullback K D E L R hn hm h) (inputRelabel)
    (orderedGraphInputsBlockRelabel_toAmbient σ τ K hn hm h) (relabelU).toRingHom
    (graphOrderedInputChart_relabel K D E L R hn hm h σ τ) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

/-- The global matching endomorphism acts on affine sections by the native
quotient relabelling. -/
theorem graphOrderedMatchingModuleAction_app_chart
    (x : Γ(graphOrderedMatchingModule K hn hm h, (chart).opensRange)) :
    graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h
      ((graphOrderedMatchingModuleAction σ τ K hn hm h).asHom.app (chart).opensRange x) =
    relabelQ (graphOrderedMatchingChartSectionsEquiv K D E L R hn hm h x) :=
  graphChartSections_mapOver (graphOrderedMatchingChart_isPullback K D E L R hn hm h)
    (graphOrderedMatchingChart_isPullback K D E L R hn hm h) (matchRelabel)
    (orderedUnionTripleBlockRelabel_toAmbient σ τ K hn hm h) (relabelQ).toRingHom
    (graphOrderedMatchingChart_relabel K D E L R hn hm h σ τ) rfl
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) x

end QtSelection.Geometry.Character
