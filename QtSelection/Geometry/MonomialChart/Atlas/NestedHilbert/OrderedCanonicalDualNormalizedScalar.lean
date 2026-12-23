import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualChartAction
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedCanonicalDualNormalizedGluing
import QtSelection.Geometry.Character.HaimanFerrersTwistedDualPullbackAction

/-!
# Equivariance of the normalized ordered determinant comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.MonomialChart.Atlas

open Canonical Cohomology Character QuadraticChart Representable
open scoped TensorProduct

universe u

set_option quotPrecheck false
set_option maxHeartbeats 850000

set_option hygiene false
local notation "N" => nestedHilbertScheme K (k + 1) ((k + 1) + 1)
local notation "Z" => orderedNestedFirstScheme K k
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "Y" => Spec (CommRingCat.of A)
local notation "j" => nestedChartToGlobal K D E (Nat.succ_pos k) (Nat.succ_pos (k + 1))
local notation "b" => Spec.algebraMap R A
local notation "a" => orderedNestedFirstToNested K k
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K (Nat.succ_pos (k + 1))
local notation "O[" V "]" => SheafOfModules.unit (V).ringCatSheaf
local notation "ω" => nestedHilbertCanonicalSheaf K (k + 1)
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "G" => (Scheme.Modules.pullback (g)).obj (L)
local notation "q₀" => orderedNestedTensorChartBasePoint K k D E
local notation "qA" => (q₀) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1)
local notation "Q₁" => nestedHilbertFirstFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "Q₂" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1) (qA)
local notation "hQ" => nestedHilbert_affinePoint_containment K (k + 1) (q₀)
local notation "W" => ModuleCat.of R (Module.Dual R (AffineFamily.containmentKernel (Q₁) (Q₂) (hQ)))
local notation "H" => ModuleCat.of R (Module.Dual R (⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (Q₂).ideal)))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [Flat (isospectralToHilbert K (Nat.succ_pos k))]

section SourceAction

variable {X₀ Y₀ : Scheme.{u}} (i₀ : Y₀ ⟶ X₀) [IsOpenImmersion i₀]
  {m w : X₀.Modules} {m' w' : Y₀.Modules}
  (eM : m.restrict i₀ ≅ m') (eW : w.restrict i₀ ≅ w')

local notation "M₀" => (schemeModuleTensor (schemeModuleInternalHom m (O[X₀])) w).restrict i₀
local notation "M₁" => schemeModuleTensor (schemeModuleInternalHom m' (O[Y₀])) w'
local notation "Res₀" => Scheme.Modules.restrictFunctor i₀

private theorem chartSourceAction_precomp {p : m ⟶ m} {q : m' ⟶ m'} {e : (M₀) ≅ (M₁)}
    (he : e = schemeModuleDualTensorOpenChartIso i₀ eM eW)
    (h : (Res₀).map p ≫ eM.hom = eM.hom ≫ q) :
    (Res₀).map (schemeModuleTwistedDualPrecomp w p) ≫ e.hom =
      e.hom ≫ schemeModuleTwistedDualPrecomp w' q := by
  rw [he]
  exact schemeModuleDualTensorOpenChartIso_precomp_of_intertwine i₀ eM eW p q h

end SourceAction

variable (hDE : D.down.val.cells ⊆ E.down.val.cells)
  (ix : Option (ULift.{u} (Fin (k + 1))) ≃ ULift.{u} (Fin ((k + 1) + 1)))
  (hs : ∀ t : ULift.{u} (Fin (k + 1)), ferrersWords E (ix (some t)) = ferrersWords D t)
  (hSocle : ∀ m ≤ k + 1, punctualOrderedFiberSocleOneAt K m)

local notation "Res" => Scheme.Modules.restrictFunctor (j)

/-- Multiplication on the ordered algebra in its affine chart coordinates. -/
private theorem orderedNestedChartUnit_scalar (r : Γ(Z, ⊤)) :
    (Res).map ((Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (O[Z]) r)) ≫
        (orderedNestedTensorChartPushforwardUnitIso K k D E).hom =
      (orderedNestedTensorChartPushforwardUnitIso K k D E).hom ≫
        affinePushforwardScalar R A (O[Y]) (orderedNestedChartScalarCoordinate K k D E r) := by
  rw [← orderedNestedChartStructureScalar_restrict_global K k D E r]
  simp only [orderedNestedChartStructureScalar, Category.assoc, Iso.inv_hom_id, Category.comp_id]

section Affine

variable (R₀ A₀ : Type u) [CommRing R₀] [CommRing A₀] [Algebra R₀ A₀]
  [Module.Finite R₀ A₀] [Module.Projective R₀ A₀]

local notation "T₀" => Spec (CommRingCat.of A₀)
local notation "b₀" => Spec.algebraMap R₀ A₀
local notation "X₀" => Spec (CommRingCat.of R₀)
local notation "P₀" => (Scheme.Modules.pushforward (b₀)).obj (O[T₀])

private theorem affineDeterminant_precomp (U V : ModuleCat.{u} R₀)
    (δ : (A₀ ⊗[R₀] V) ≃ₗ[A₀] (A₀ ⊗[R₀] U) ⊗[A₀] affineAlgebraDual R₀ A₀) (z : A₀) :
    schemeModuleTwistedDualPrecomp («X» := (X₀)) («M» := (P₀))
      (tilde («R» := CommRingCat.of R₀) U) (affinePushforwardScalar R₀ A₀ (O[T₀]) z) ≫
        (affinePushforwardDualTensorIsoOfDeterminant R₀ A₀ U V δ).hom =
      (affinePushforwardDualTensorIsoOfDeterminant R₀ A₀ U V δ).hom ≫
        affinePushforwardScalar R₀ A₀ ((Scheme.Modules.pullback (b₀)).obj (tilde V)) z :=
  affinePushforwardDualTensorIsoOfDeterminant_scalar R₀ A₀ U V δ z

end Affine

local notation "sourceScalar" => fun r : Γ(Z, ⊤) ↦ schemeModuleTwistedDualPrecomp
  («X» := (N)) (ω) ((Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (O[Z]) r))
local notation "targetScalar" => fun r : Γ(Z, ⊤) ↦
  (Scheme.Modules.pushforward (a)).map (schemeModuleGlobalScalar (G) r)

private theorem orderedCanonicalDualNormalizedChartIso_restrict_precomposition (r : Γ(Z, ⊤)) :
    (Res).map ((sourceScalar) r) ≫ (orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle).hom =
      (orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle).hom ≫ (Res).map ((targetScalar) r) := by
  let _ : Module.Finite R A := orderedChartFiberRing_finite K D R (Nat.succ_pos k)
  let _ : Module.Projective R A := orderedNestedTensorChart_projective K k D E
  let z := orderedNestedChartScalarCoordinate K k D E r
  let eS := orderedCanonicalDualNormalizedSourceChartIso K k D E hDE ix hs
  let eT := orderedCanonicalDualTargetChartCoordinates K k D E
  let δ := orderedNestedTensorChartDeterminantEquiv K k D E hSocle
  let eD := affinePushforwardDualTensorIsoOfDeterminant R A (W) (H) δ
  have hS := chartSourceAction_precomp (j) (orderedNestedTensorChartPushforwardUnitIso K k D E)
    (nestedCanonicalSheafChartIsoOfSections K D E hDE ix hs (Nat.succ_pos k)) (e := eS) rfl
    (orderedNestedChartUnit_scalar K k D E r)
  have hD := affineDeterminant_precomp R A (W) (H) δ z
  have hT : (Res).map ((targetScalar) r) ≫ eT.hom =
      eT.hom ≫ affinePushforwardScalar R A ((Scheme.Modules.pullback (b)).obj (tilde (H))) z := by
    rw [← orderedNestedCanonicalDualChartTargetScalar_restrict_global K k D E r]
    exact orderedCanonicalDualTargetChartCoordinates_scalar K k D E z
  have hT' := (CommSq.vert_inv («g» := eT) (h := eT) ⟨hT⟩).w
  have h₂ := Canonical.scalarComparison_comp hS (Canonical.scalarComparison_comp hD hT')
  have hd : orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle = eS ≪≫ eD ≪≫ eT.symm :=
    orderedCanonicalDualNormalizedChartIso_def K k D E hDE ix hs hSocle
  have he : (orderedCanonicalDualNormalizedChartIso K k D E hDE ix hs hSocle).hom =
      eS.hom ≫ eD.hom ≫ eT.inv := by
    rw [hd]
    simp only [Iso.trans_hom, Iso.symm_hom]
  rw [he]
  exact h₂

/-- A glued normalized comparison carries precomposition by every global
ordered function to scalar multiplication on the determinant direct image. -/
theorem exists_orderedCanonicalDualNormalizedDeterminantIso_scalar
    (h : OrderedCanonicalDualNormalizedInverseIntersectionAgreement K k hSocle) :
    ∃ e : orderedNestedTwistedDualSheaf K k ≅ orderedNestedLargerDeterminantDirectImage K k,
      ∀ r : Γ(Z, ⊤), orderedNestedTwistedDualScalar K (k := k) r ≫ e.hom =
        e.hom ≫ (targetScalar) r := by
  refine ⟨orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations K k hSocle h, ?_⟩
  intro r
  have hGlobal := orderedCanonicalDualNormalizedDeterminantIsoOfInverseIntersectionEvaluations_hom_intertwine
    K k hSocle h ((sourceScalar) r) ((targetScalar) r) (fun idx ↦ by
      let w := exists_ferrersWords_optionEquiv idx.val.1 idx.val.2 idx.property
      exact orderedCanonicalDualNormalizedChartIso_restrict_precomposition K k idx.val.1 idx.val.2
        idx.property w.choose w.choose_spec.1 hSocle r)
  have hh : orderedNestedTwistedDualScalar K (k := k) r = (sourceScalar) r := by
    unfold orderedNestedTwistedDualScalar
    rfl
  rw [hh]
  exact hGlobal

end QtSelection.Geometry.MonomialChart.Atlas
