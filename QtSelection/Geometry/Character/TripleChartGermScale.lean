import QtSelection.Geometry.Character.ChartScaleOrientation
import QtSelection.Geometry.Character.AffineGermScalars
import QtSelection.Geometry.Character.ActualGraphTripleChartQuotient

/-!
# The actual torus and coefficient maps in localized Ferrers coordinates
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication Algebra.TensorProduct

set_option maxSynthPendingDepth 4
set_option maxRecDepth 3000

variable (K : Type u) [Field K] {n m : ℕ}
variable (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))

local notation "R" => TripleChartRing K L M N

/-- The first chart's coefficient map into the triple chart. -/
def tripleChartLeftFactor : CoordinateRing K (ferrersWords L) →ₐ[K] R :=
  includeLeft.comp includeLeft

/-- The second chart's coefficient map into the triple chart. -/
def tripleChartMiddleFactor : CoordinateRing K (ferrersWords M) →ₐ[K] R :=
  includeLeft.comp includeRight

/-- The output chart's coefficient map into the triple chart. -/
def tripleChartOutputFactor : CoordinateRing K (ferrersWords N) →ₐ[K] R := includeRight

/-- Triple scaling restricts to the first chart's scale. -/
theorem tripleChartScale_comp_leftFactor (a b : Kˣ) :
    (tripleChartScale K L M N a b).toAlgHom.comp (tripleChartLeftFactor K L M N) =
      (tripleChartLeftFactor K L M N).comp (chartScale K (ferrersWords L) a b) := by
  unfold tripleChartLeftFactor
  rw [← AlgHom.comp_assoc]
  change ((Algebra.TensorProduct.map (Algebra.TensorProduct.map _ _) _).comp includeLeft).comp includeLeft = _
  rw [map_comp_includeLeft, AlgHom.comp_assoc, map_comp_includeLeft, ← AlgHom.comp_assoc]
  rfl

/-- Triple scaling restricts to the second chart's scale. -/
theorem tripleChartScale_comp_middleFactor (a b : Kˣ) :
    (tripleChartScale K L M N a b).toAlgHom.comp (tripleChartMiddleFactor K L M N) =
      (tripleChartMiddleFactor K L M N).comp (chartScale K (ferrersWords M) a b) := by
  unfold tripleChartMiddleFactor
  rw [← AlgHom.comp_assoc]
  change ((Algebra.TensorProduct.map (Algebra.TensorProduct.map _ _) _).comp includeLeft).comp includeRight = _
  rw [map_comp_includeLeft, AlgHom.comp_assoc, map_comp_includeRight, ← AlgHom.comp_assoc]
  rfl

/-- Triple scaling restricts to the output chart's scale. -/
theorem tripleChartScale_comp_outputFactor (a b : Kˣ) :
    (tripleChartScale K L M N a b).toAlgHom.comp (tripleChartOutputFactor K L M N) =
      (tripleChartOutputFactor K L M N).comp (chartScale K (ferrersWords N) a b) := by
  change (Algebra.TensorProduct.map (Algebra.TensorProduct.map _ _) _).comp includeRight = _
  rw [map_comp_includeRight]
  rfl

variable (hn : 0 < n) (hm : 0 < m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "Y" => unionGraphAmbient K hn hm hsum
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "c" => chartTripleInclusion K L M N hn hm hsum
local notation "π" => pullback.snd (inputPairToBase K hn hm) (ferrersToBase K hsum) ≫ ferrersToBase K hsum
local notation "S[" z "]" => ambientStalkAtGraphPoint K hn hm hsum z
local notation "T[" p "]" => Localization.AtPrime (PrimeSpectrum.asIdeal p)
local notation "cp" => IsLocalRing.closedPoint K
local notation "germ[" e "]" => RingHom.comp (RingEquiv.toRingHom (RingEquiv.symm e)) (algebraMap R _)

/-- The comparison from the original ambient stalk to the chart
localization preserves the coefficient field. -/
theorem ambientStalkChartGerm_symm_scalar (z : Spec (CommRingCat.of K) ⟶ X)
    (p : PrimeSpectrum R) (e : S[z] ≃+* T[p])
    (hγ : Spec.map (CommRingCat.ofHom (germ[e])) ≫ c = (Y).fromSpecStalk (j (z cp))) (k : K) :
    let := actualAmbientStalkAlgebra K hn hm z
    e.symm (algebraMap K T[p] k) = algebraMap K S[z] k := by
  let := actualAmbientStalkAlgebra K hn hm z
  let a := CommRingCat.ofHom (germ[e])
  let f := CommRingCat.ofHom (algebraMap K R)
  have hs := affineGerm_comp_scalar (π) (j (z cp)) (c) f
    (chartTripleInclusion_over_base K L M N hn hm hsum) a hγ
  have hs' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs) k
  change e.symm (algebraMap R T[p] (algebraMap K R k)) = algebraMap K S[z] k at hs'
  exact (congrArg e.symm (IsScalarTower.algebraMap_apply K R T[p] k)).trans hs'

/-- The ambient torus conjugated to the localization agrees on every
chart numerator with the chart scaling at the inverse parameters. -/
theorem ambientStalkChartGerm_scale (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)
    (z : Spec (CommRingCat.of K) ⟶ X) (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (p : PrimeSpectrum R) (e : S[z] ≃+* T[p])
    (hγ : Spec.map (CommRingCat.ofHom (germ[e])) ≫ c = (Y).fromSpecStalk (j (z cp)))
    (a b : Kˣ) :
    let σ := actualAmbientStalkTorus K D hn hm h z a b hz
    (e.symm.trans (σ.trans e)).toRingHom.comp (algebraMap R T[p]) =
      (algebraMap R T[p]).comp (tripleChartScale K L M N a⁻¹ b⁻¹).toRingHom := by
  let σ := actualAmbientStalkTorus K D hn hm h z a b hz
  let θ := tripleChartScale K L M N a⁻¹ b⁻¹
  have hComm := actualAmbientStalkTorus_comp_chartGerm K L M N hn hm D h z hz (germ[e]) hγ a b
  apply RingHom.ext
  intro r
  have hr := DFunLike.congr_fun hComm r
  change σ (e.symm (algebraMap R T[p] r)) = e.symm (algebraMap R T[p] (θ r)) at hr
  change e (σ (e.symm (algebraMap R T[p] r))) = algebraMap R T[p] (θ r)
  rw [hr, RingEquiv.apply_symm_apply]

end QtSelection.Geometry.Character
