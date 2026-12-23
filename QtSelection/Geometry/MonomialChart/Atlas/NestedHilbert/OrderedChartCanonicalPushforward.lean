import QtSelection.Geometry.Canonical.AffineDualPushforward
import QtSelection.Geometry.Cohomology.OpenImmersionPushforwardBaseChange
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedChartCanonicalPullback

/-!
# The twisted relative dual on an actual ordered nested chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Character Cohomology QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2300000

set_option hygiene false
local notation "B" => CoordinateRing K (ferrersWords D)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "S" => reducedOrderedChartRing K D
local notation "hn" => Nat.succ_pos k
local notation "hm" => Nat.succ_pos (k + 1)
local notation "X" => Spec (CommRingCat.of R)
local notation "Y" => Spec (CommRingCat.of A)
local notation "Z" => orderedNestedFirstScheme K k
local notation "j" => nestedChartToGlobal K D E hn hm
local notation "a" => orderedNestedFirstToNested K k
local notation "b" => Spec.algebraMap R A
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "P" => (Scheme.Modules.pushforward a).obj (O[Z])
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K]
  (k : ℕ) (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [hFlat : Flat (isospectralToHilbert K (Nat.succ_pos k))]

/-- The universal actual nested point of this ordered affine chart. -/
abbrev orderedNestedTensorChartBasePoint :=
  Spec.map (CommRingCat.ofHom (AlgHom.id K R).toRingHom) ≫ j

local notation "point" => orderedNestedTensorChartBasePoint K k D E
local notation "ambient" => point ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Small" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) ambient
local notation "Large" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) ambient
local notation "Contained" => nestedHilbert_affinePoint_containment K (k + 1) point
local notation "Residual" => AffineFamily.containmentKernel (Small) (Large) (Contained)
local notation "DetDual" => Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Large).ideal))

/-- The native affine ordered chart is the actual open base change of the ordered incidence. -/
theorem orderedNestedTensorChart_isPullback : IsPullback b c j a := by
  apply (IsPullback.of_hasPullback j a).of_iso' (orderedNestedCompatibleChartTensorIso K k D E).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa using orderedNestedCompatibleChartTensorIso_inv_fst K k D E
  · simp [orderedNestedTensorChartInclusion]
  · simp
  · simp

/-- The image of a single ordered tensor chart is the inverse image of its
ordinary chart. -/
theorem orderedNestedTensorChartInclusion_opensRange : (c).opensRange = a ⁻¹ᵁ (j).opensRange := by
  simpa only [TopologicalSpace.Opens.map_top, Scheme.Hom.image_top_eq_opensRange] using
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (orderedNestedTensorChart_isPullback K k D E) (⊤ : (X).Opens)

/-- Direct image from the actual ordered incidence restricts to direct
image from its ordered tensor chart, naturally in the module. The range
equation is a named theorem, so this value has no abstracted proof. -/
def orderedNestedTensorChartPushforwardRestrictNatIso :
    Scheme.Modules.pushforward a ⋙ Scheme.Modules.restrictFunctor j ≅
      Scheme.Modules.restrictFunctor c ⋙ Scheme.Modules.pushforward b :=
  pushforwardRestrictIsoOfOpenSquare a b j c
    (orderedNestedTensorChartInclusion_comp_forget K k D E)
    (orderedNestedTensorChartInclusion_opensRange K k D E)

/-- Direct image from the actual ordered incidence restricts to direct
image from its ordered tensor chart. -/
def orderedNestedTensorChartPushforwardRestrictIso (M : (Z).Modules) :
    ((Scheme.Modules.pushforward a).obj M).restrict j ≅
      (Scheme.Modules.pushforward b).obj (M.restrict c) :=
  (orderedNestedTensorChartPushforwardRestrictNatIso K k D E).app M

/-- The restriction isomorphism is natural in the module. -/
theorem orderedNestedTensorChartPushforwardRestrictIso_naturality
    {M₀ M₁ : (Z).Modules} (t : M₀ ⟶ M₁) :
    (Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.pushforward a).map t) ≫
        (orderedNestedTensorChartPushforwardRestrictIso K k D E M₁).hom =
      (orderedNestedTensorChartPushforwardRestrictIso K k D E M₀).hom ≫
        (Scheme.Modules.pushforward b).map ((Scheme.Modules.restrictFunctor c).map t) :=
  (orderedNestedTensorChartPushforwardRestrictNatIso K k D E).hom.naturality t

/-- The actual finite direct image restricts to the direct image of the
ordered tensor chart, with its structure module. -/
def orderedNestedTensorChartPushforwardUnitIso :
    (P).restrict j ≅ (Scheme.Modules.pushforward b).obj (O[Y]) :=
  orderedNestedTensorChartPushforwardRestrictIso K k D E (O[Z]) ≪≫
    (Scheme.Modules.pushforward b).mapIso (Scheme.Modules.restrictUnitIso c)

omit [IsAlgClosed K] in
include hFlat in
private theorem smallerOrderedChart_projective : Module.Projective B S := by
  let : Module.Finite B S := reducedOrderedChartRing_finite K D hn
  let : Module.Flat B S := reducedOrderedChartRing_flat_of_isospectralToHilbert_flat K D hn
  let : Algebra.FiniteType K B := Algebra.FiniteType.quotient K (equationIdeal K (ferrersWords D))
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let : Module.FinitePresentation B S := Module.finitePresentation_of_finite B S
  exact Module.Flat.projective_of_finitePresentation

omit [IsAlgClosed K] in
include hFlat in
/-- The affine ordered tensor ring is projective over the smaller-flat
ordinary nested chart. -/
theorem orderedNestedTensorChart_projective : Module.Projective R A := by
  let : Module.Projective B S := smallerOrderedChart_projective K k D
  let : Module B R := (nestedChartSmallerCoeffAlgebra K D E).toModule
  let : SMul B R := (nestedChartSmallerCoeffAlgebra K D E).toSMul
  let : IsScalarTower B R R := ⟨fun r x y ↦ by
    change ((algebraMap B R r) * x) * y = algebraMap B R r * (x * y)
    exact mul_assoc _ _ _⟩
  exact Module.Projective.tensorProduct (R₀ := B) («R» := R) (M := R) (N := S)

/-- The ordered-algebra-linear determinant identity used in the canonical
comparison on a compatible nested Ferrers chart. -/
def orderedNestedTensorChartDeterminantEquiv (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m) :
    (A ⊗[R] DetDual) ≃ₗ[A] (A ⊗[R] Module.Dual R (Residual)) ⊗[A] affineAlgebraDual R A := by
  let F : AffineFamily PlaneVar B (k + 1) := chartAffineFamily (AlgHom.id K B) (by simp)
  have ha : ambient = nestedChartAmbientPoint K D E hn hm (AlgHom.id K R) :=
    Category.assoc _ _ _
  have hf : F.baseChange (algebraMap B R) = Small := by
    rw [ha]
    exact (nestedChartFirstFamily_eq_baseChange K D E hn).symm
  let : Module.Finite B S := reducedOrderedChartRing_finite K D hn
  let : Module.Projective B S := smallerOrderedChart_projective K k D
  exact AffineFamily.containmentDeterminantDualEquiv_of_smaller_chart (Small) (Large) (Contained)
    F hf (reducedOrderedChartDeterminantDualEquiv_of_punctualSocle_le K D hn hSocle)

/-- On the compatible Ferrers chart, the dual of the actual finite direct
image tensored with the nested canonical module is the direct image of the
pulled-back larger tautological determinant dual. -/
def orderedNestedTensorChartCanonicalPushforwardIso
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
    (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i)
    (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m) :
    schemeModuleTensor (schemeModuleInternalHom ((P).restrict j) (O[X])) ((ω).restrict j) ≅
      (Scheme.Modules.pushforward b).obj
        ((Scheme.Modules.pullback b).obj (tilde (ModuleCat.of R DetDual))) := by
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Projective R A := orderedNestedTensorChart_projective K k D E
  let w := ModuleCat.of R (Module.Dual R (Residual))
  let d := ModuleCat.of R DetDual
  let eDual : schemeModuleInternalHom ((P).restrict j) (O[X]) ≅
      schemeModuleInternalHom ((Scheme.Modules.pushforward b).obj (O[Y])) (O[X]) :=
    (schemeModuleInternalHomFunctor (O[X])).mapIso (orderedNestedTensorChartPushforwardUnitIso K k D E).symm.op
  let eω : ((ω).restrict j) ≅ tilde w := nestedCanonicalSheafChartIso K D E hDE ix hs hn
  let e := affinePushforwardDualTensorIsoOfDeterminant R A w d (orderedNestedTensorChartDeterminantEquiv K k D E hSocle)
  exact schemeModuleTensorCongrIso («X» := X) eDual eω ≪≫ e

section LargerFerrers

open AffineFamily QtSelection.Algebra

local notation "C" => CoordinateRing K (ferrersWords E)

/-- The larger Ferrers coefficient homomorphism of the nested chart. -/
def nestedChartLargerCoeffHom : C →ₐ[K] R :=
  (nestedChartQuotient K D E).comp (Algebra.TensorProduct.includeRight («R» := K))

local instance : Algebra C R := (nestedChartLargerCoeffHom K k D E).toRingHom.toAlgebra

/-- The universal finite family on the larger Ferrers chart. -/
def largerFerrersUniversalFamily : AffineFamily PlaneVar C ((k + 1) + 1) :=
  chartAffineFamily (AlgHom.id K C) (by simp)

local notation "UniversalLarge" => largerFerrersUniversalFamily K k E
local notation "DetLarge" => ⋀[C]^((k + 1) + 1) (MvPolynomial PlaneVar C ⧸ (UniversalLarge).ideal)
local notation "β" => Spec.algebraMap C R

/-- The dual determinant of the universal larger Ferrers family. -/
def largerFerrersDeterminantDualSheaf : (Spec (CommRingCat.of C)).Modules :=
  tilde (ModuleCat.of C (Module.Dual C DetLarge))

omit [Algebra ℚ K] [IsAlgClosed K] hFlat in
/-- The larger family of the nested chart is the scalar extension of
the universal family on its larger Ferrers chart. -/
theorem nestedChartSecondFamily_eq_baseChange :
    Large = (UniversalLarge).baseChange (algebraMap C R) := by
  have ha : ambient = Spec.map (CommRingCat.ofHom (nestedChartQuotient K D E).toRingHom) ≫
      nestedChartAmbientInclusion K D E hn hm := by
    unfold orderedNestedTensorChartBasePoint
    rw [show (AlgHom.id K R).toRingHom = RingHom.id R from rfl]
    rw [show CommRingCat.ofHom (RingHom.id R) = 𝟙 (CommRingCat.of R) from rfl, Spec.map_id,
      Category.id_comp, nestedChartToGlobal_inclusion]
    rfl
  rw [ha, nestedHilbertSecondFamily_baseChange, nestedHilbertSecondFamily_chartPair]
  let f : C →ₐ[K] PairRing K D E := Algebra.TensorProduct.includeRight («R» := K)
  have hg : secondPairFamily K D E = chartAffineFamily f (by simp) := rfl
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hm E
  rw [hg, ← chartAffineFamily_comp _ _ _ hi]
  exact chartAffineFamily_eq_baseChange (nestedChartLargerCoeffHom K k D E) _ hi

/-- The larger projection of the actual ordered nested chart is expressed
by the larger Ferrers coefficient homomorphism. -/
@[reassoc]
theorem orderedNestedTensorChartInclusion_comp_largeHilbert :
    c ≫ orderedNestedFirstToLarge K k ≫ isospectralToHilbert K hm =
      b ≫ β ≫ ferrersChartInclusion K hm E := by
  rw [orderedNestedFirstToLarge_toHilbert, ← Category.assoc c,
    orderedNestedTensorChartInclusion_comp_forget, Category.assoc]
  congr 1
  change j ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1) ≫ pullback.snd _ _ = _
  rw [nestedChartToGlobal_inclusion_assoc]
  change Spec.map (CommRingCat.ofHom (nestedChartQuotient K D E).toRingHom) ≫
    chartPairInclusion K D E hn hm ≫ pullback.snd _ _ = _
  rw [chartPairInclusion_snd, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

/-- Pulling back the larger Ferrers determinant gives the dual determinant
of the larger family on the ordinary nested Ferrers chart. -/
def nestedChartLargerDeterminantPullbackIso :
    (Scheme.Modules.pullback β).obj (largerFerrersDeterminantDualSheaf K k E) ≅
      tilde (ModuleCat.of R DetDual) := by
  let T := Module.Dual C DetLarge
  let V := ModuleCat.of C T
  let e : R ⊗[C] T ≃ₗ[R] DetDual :=
    containmentSmallerChartCoefficientDualEquiv (Large) (UniversalLarge)
      (nestedChartSecondFamily_eq_baseChange K k D E).symm
  let eM : ModuleCat.of R (R ⊗[C] T) ≅ ModuleCat.of R DetDual := e.toModuleIso
  exact tildePullbackAffineIso (CommRingCat.ofHom (algebraMap C R)) V ≪≫
    (tilde.functor (CommRingCat.of R)).mapIso (extendScalarsAlongAlgebraMapIso C R V ≪≫ eM)

/-- The twisted relative dual on the actual ordered nested chart is the
direct image of the line pulled back from the larger Ferrers chart. -/
def orderedNestedTensorChartCanonicalLargerFerrersPushforwardIso
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
    (hs : ∀ i : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some i)) = ferrersWords D i)
    (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m) :
    schemeModuleTensor (schemeModuleInternalHom ((P).restrict j) (O[X])) ((ω).restrict j) ≅
      (Scheme.Modules.pushforward b).obj
        ((Scheme.Modules.pullback (b ≫ β)).obj (largerFerrersDeterminantDualSheaf K k E)) :=
  orderedNestedTensorChartCanonicalPushforwardIso K k D E hDE ix hs hSocle ≪≫
    (Scheme.Modules.pushforward b).mapIso
      ((Scheme.Modules.pullback b).mapIso (nestedChartLargerDeterminantPullbackIso K k D E).symm ≪≫
        (Scheme.Modules.pullbackComp b β).app _)

end LargerFerrers

end QtSelection.Geometry.MonomialChart.Atlas
