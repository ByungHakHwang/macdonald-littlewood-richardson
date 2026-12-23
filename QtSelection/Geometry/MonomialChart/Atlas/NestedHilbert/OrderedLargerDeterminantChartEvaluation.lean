import QtSelection.Geometry.MonomialChart.Atlas.AffineOpenSquareRingGenerators
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedLargerDeterminantChartPullback

/-!
# The intrinsic larger determinant evaluation in the native ordered chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily Canonical Character QuadraticChart Representable

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 2600000

set_option hygiene false
local notation "hm" => Nat.succ_pos (k + 1)
local notation "C" => CoordinateRing K (ferrersWords E)
local notation "R" => nestedChartRing K D E
local notation "A" => nestedOrderedChartTensorRing K D E
local notation "X" => hilbertScheme K ((k + 1) + 1)
local notation "Y" => Spec (CommRingCat.of A)
local notation "p" => orderedNestedTensorChartBasePoint K k D E
local notation "F₀" => largerFerrersUniversalFamily K k E
local notation "F" => nestedHilbertSecondFamily K (k + 1) ((k + 1) + 1)
  ((p) ≫ nestedHilbertInclusion K (k + 1) ((k + 1) + 1))
local notation "β" => Spec.map (CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom)
local notation "b" => Spec.algebraMap R A
local notation "i" => ferrersChartInclusion K hm E
local notation "c" => orderedNestedTensorChartInclusion K k D E
local notation "g" => orderedNestedFirstToLarge K k ≫ isospectralToHilbert K hm
local notation "τ" => b ≫ β
local notation "L" => hilbertTautologicalDeterminantDualSheaf K ((k + 1) + 1)
local notation "L₀" => largerFerrersDeterminantDualSheaf K k E
local notation "V₀" => ⋀[C]^((k + 1) + 1) (MvPolynomial PlaneVar C ⧸ (F₀).ideal)
local notation "V" => ⋀[R]^((k + 1) + 1) (MvPolynomial PlaneVar R ⧸ (F).ideal)
local notation "H₀" => ModuleCat.of C (Module.Dual C (V₀))
local notation "H" => ModuleCat.of R (Module.Dual R (V))
local notation "O[" Q "]" => SheafOfModules.unit (Q).ringCatSheaf
local notation "J" => c ''ᵁ (⊤ : (Y).Opens)
local notation "h" => (nestedChartSecondFamily_eq_baseChange K k D E).symm
local notation "d" => containmentSmallerChartCoefficientDualEquiv (F) (F₀) (h)
local notation "e" => orderedNestedLargerDeterminantChartPullbackIso K k D E
local notation "w" => exteriorPower.ιMulti R ((k + 1) + 1) (fun j ↦
  Ideal.Quotient.mk (F).ideal (MvPolynomial.map (algebraMap K R) (v j)))
local notation "w₀" => exteriorPower.ιMulti C ((k + 1) + 1) (fun j ↦
  Ideal.Quotient.mk (F₀).ideal (MvPolynomial.map (algebraMap K C) (v j)))
set_option hygiene true

variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
  (D : FerrersIndex.{u} (k + 1)) (E : FerrersIndex.{u} ((k + 1) + 1))
  [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))]

local instance orderedLargerDeterminantChartEvaluationAlgebra : Algebra C R :=
  (nestedChartLargerCoeffHom K k D E).toRingHom.toAlgebra

variable (v : Fin ((k + 1) + 1) → Plane («R» := K))

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))] in
/-- The native evaluation by a polynomial wedge on the larger determinant
after passing to the ordered tensor chart. -/
def orderedNestedLargerDeterminantChartPolynomialEvaluation :
    (Scheme.Modules.pullback (b)).obj (tilde (H)) ⟶ O[Y] :=
  let t : tilde (H) ⟶ O[Spec (CommRingCat.of R)] :=
    tilde.map (ModuleCat.ofHom («X» := H) («Y» := ModuleCat.of R R) (Module.Dual.eval R (V) (w)))
  (Scheme.Modules.pullback (b)).map t ≫ (schemeModulePullbackUnitIso (b)).hom

omit [Algebra ℚ K] [IsAlgClosed K] [Flat (isospectralToHilbert K (Nat.succ_pos k))] in
/-- Morphisms from the pulled-back larger determinant are determined by the pulled-back generators. -/
private theorem largerFerrersDeterminantPullbackHom_ext {N : (Y).Modules}
    {f₁ f₂ : (Scheme.Modules.pullback (τ)).obj (L₀) ⟶ N}
    (hG : ∀ l : H₀, f₁.app ⊤ (schemeModulePullbackSectionHom (τ) (L₀) ⊤
        (tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l)) =
      f₂.app ⊤ (schemeModulePullbackSectionHom (τ) (L₀) ⊤
        (tilde.toOpen («R» := CommRingCat.of C) (H₀) ⊤ l))) : f₁ = f₂ :=
  tildePullbackAffineHom_ext_of_top_generators (τ) (H₀) hG

/-- The native finite-chart determinant coordinates respect the actual
global polynomial evaluation on every section. -/
theorem orderedNestedLargerDeterminantChartPullbackIso_hom_polynomialEvaluation :
    (Scheme.Modules.restrictFunctor (c)).map (orderedNestedLargerDeterminantPolynomialPullback K k v) ≫
      (Scheme.Modules.restrictUnitIso (c)).hom =
    (e).hom ≫ orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E v := by
  let T := orderedNestedLargerDeterminantChartPolynomialEvaluation K k D E v
  let U := (Scheme.Modules.restrictFunctor (c)).map
    (orderedNestedLargerDeterminantPolynomialPullback K k v) ≫ (Scheme.Modules.restrictUnitIso (c)).hom
  change U = (e).hom ≫ T
  apply (cancel_epi ((e) ≪≫ orderedNestedLargerDeterminantCompositeIso K k D E).inv).mp
  refine largerFerrersDeterminantPullbackHom_ext K k D E fun l ↦ ?_
  let s := orderedNestedLargerDeterminantGlobalSection K k E l
  let hJ := orderedLargerDeterminantChart_image_le K k D E
  let x := schemeModulePullbackSectionOnLE (g) (L) hJ s
  let l' := d ((1 : R) ⊗ₜ[C] l)
  let y := schemeModulePullbackSectionHom (b) (tilde (H)) ⊤
    (tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ l')
  have hleft : U.app ⊤ x = (Scheme.ΓSpecIso (CommRingCat.of A)).inv
      (algebraMap R A (nestedChartLargerCoeffHom K k D E (l (w₀)))) := by
    let φ := CommRingCat.ofHom (nestedChartLargerCoeffHom K k D E).toRingHom ≫
      CommRingCat.ofHom (algebraMap R A)
    have hc : (c) ≫ (g) = Spec.map φ ≫ (i) := by
      rw [Spec.map_comp, Category.assoc]
      exact orderedNestedTensorChartInclusion_comp_largeHilbert K k D E
    have hEval := orderedNestedLargerDeterminantPolynomialPullback_app_generator K k D E v l
    change ((c).appIso ⊤).hom ((orderedNestedLargerDeterminantPolynomialPullback K k v).app (J) x) = _
    exact (congrArg ((c).appIso ⊤).hom hEval).trans
      (affineOpenSquareRing_appLE_top_generator (i) (c) (g) φ hc hJ (l (w₀)))
  have hright : T.app ⊤ y = (Scheme.ΓSpecIso (CommRingCat.of A)).inv
      (algebraMap R A (l' (w))) := by
    let ρ := CommRingCat.ofHom (algebraMap R A)
    let L₁ : H ⟶ ModuleCat.of R R := ModuleCat.ofHom (Module.Dual.eval R (V) (w))
    let t₀ : tilde (H) ⟶ O[Spec (CommRingCat.of R)] := (tilde.functor (CommRingCat.of R)).map L₁
    let u := tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ l'
    have hN := schemeModulePullbackSectionHom_naturality (b) t₀ ⊤ u
    have hT : t₀.app ⊤ u = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (l' (w)) :=
      tilde_map_app_toOpen («R» := CommRingCat.of R) L₁ ⊤ l'
    have hG := congrArg (fun f : CommRingCat.of R ⟶ Γ(Y, ⊤) ↦ f (l' (w)))
      (Scheme.ΓSpecIso_inv_naturality ρ)
    change (schemeModulePullbackUnitIso (b)).hom.app ⊤
      (((Scheme.Modules.pullback (b)).map t₀).app ⊤ y) = _
    exact (congrArg ((schemeModulePullbackUnitIso (b)).hom.app ⊤) hN).trans
      ((schemeModulePullbackUnitIso_hom_section (b) ⊤ (t₀.app ⊤ u)).trans
        ((congrArg ((b).appTop) hT).trans hG.symm))
  have hl : l' (w) = nestedChartLargerCoeffHom K k D E (l (w₀)) :=
    nestedChartLargerDeterminantCoefficientDual_eval_polynomial K k D E l v
  have hvalue := congrArg (fun r : R ↦ (Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap R A r)) hl
  clear_value T U
  have hUT : U.app ⊤ (schemeModulePullbackSectionOnLE (g) (L) (orderedLargerDeterminantChart_image_le K k D E)
        (orderedNestedLargerDeterminantGlobalSection K k E l)) =
      T.app ⊤ (schemeModulePullbackSectionHom (b) (tilde (H)) ⊤
        (tilde.toOpen («R» := CommRingCat.of R) (H) ⊤ (d ((1 : R) ⊗ₜ[C] l)))) :=
    hleft.trans (hvalue.symm.trans hright.symm)
  have hx := orderedNestedLargerDeterminantChartPullbackIso_hom_top_unit K k D E l
  have hy := orderedNestedLargerDeterminantCompositeIso_hom_top_unit K k D E l
  exact schemeModuleIso_trans_inv_comp_app_eq (e)
    (orderedNestedLargerDeterminantCompositeIso K k D E) U T ⊤ hx hy hUT

end QtSelection.Geometry.MonomialChart.Atlas
