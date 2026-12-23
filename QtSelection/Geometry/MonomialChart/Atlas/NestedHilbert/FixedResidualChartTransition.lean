import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.FixedResidualChartOverlap

/-!
# The coordinate changes of the standard residual-socle charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily
open QuadraticChart (PlaneVar)

universe u

variable {K : Type u} [Field K] {n : ℕ}
variable (G : AffineFamily PlaneVar K (n + 1)) (c : PlaneVar → K)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (b : Module.Basis ι K (residualPointSocle G c))
variable (i j : ι)

local notation "A" => MvPolynomial {k : ι // k ≠ j} K
local notation "A'" => MvPolynomial {k : ι // k ≠ i} K
local notation "v" => fixedResidualChartCoordinates (K := K) j
local notation "B" => Localization.Away (v i)
local notation "f" => fixedNestedResidualFiberChartMap G c b i
local notation "a" => fixedNestedResidualFiberChartMap G c b j

/-- On the overlap, change the normalizing coordinate from (j) to (i)
by dividing all homogeneous coordinates by the (i)th coordinate. -/
def fixedResidualChartTransitionHom : A' →ₐ[K] B :=
  MvPolynomial.aeval (fun k ↦ IsLocalization.Away.invSelf (v i) * algebraMap A B (v k))

omit [Fintype ι] in
@[simp]
theorem fixedResidualChartTransitionHom_X (k : {k : ι // k ≠ i}) :
    fixedResidualChartTransitionHom (K := K) i j (MvPolynomial.X k) =
      IsLocalization.Away.invSelf (v i) * algebraMap A B (v k) :=
  MvPolynomial.aeval_X _ _

set_option backward.isDefEq.respectTransparency false in
theorem fixedResidualChartTransitionHom_comp :
    Spec.map (CommRingCat.ofHom (fixedResidualChartTransitionHom (K := K) i j).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ a := by
  let g := fixedResidualChartTransitionHom (K := K) i j
  let h : A →ₐ[K] B := IsScalarTower.toAlgHom K A B
  have hm : h.toRingHom = algebraMap A B := rfl
  rw [← hm, comp_fixedNestedResidualFiberChartMap, comp_fixedNestedResidualFiberChartMap]
  let x := ((fixedNestedResidualFiberChartPointEquiv G c b B i).symm g).val
  let y := ((fixedNestedResidualFiberChartPointEquiv G c b B j).symm h).val
  let e := fixedNestedResidualFiber_affinePointEquivSubline G c B
  apply congrArg Subtype.val
  apply e.injective
  apply ResidualSubline.ext
  let wi := ((normalizedVectorEquiv B i).symm fun k ↦ g (MvPolynomial.X k)).val
  let wj := ((normalizedVectorEquiv B j).symm fun k ↦ h (MvPolynomial.X k)).val
  let r := fixedResidualSocleCoordinates G c b B
  have hx : (e x).line = Submodule.span B {r wi} :=
    fixedNestedResidualFiberChartPointEquiv_symm_line G c b B i g
  have hy : (e y).line = Submodule.span B {r wj} :=
    fixedNestedResidualFiberChartPointEquiv_symm_line G c b B j h
  have hj : wj = (fun k ↦ algebraMap A B (v k)) := by
    funext k
    by_cases hk : k = j
    · subst k
      have hwj : wj j = 1 := ((normalizedVectorEquiv B j).symm fun k ↦ h (MvPolynomial.X k)).property
      have hvj : v j = 1 := ((normalizedVectorEquiv A j).symm fun k ↦ MvPolynomial.X k).property
      exact hwj.trans ((map_one (algebraMap A B)).symm.trans
        (congrArg (algebraMap A B) hvj.symm))
    · simp [wj, h, fixedResidualChartCoordinates, normalizedVectorEquiv, hk]
  let z : B := IsLocalization.Away.invSelf (v i)
  have hu : algebraMap A B (v i) * z = 1 := IsLocalization.Away.mul_invSelf (v i)
  have hi : wi = z • wj := by
    rw [hj]
    funext k
    by_cases hk : k = i
    · subst k
      have hwi : wi i = 1 := ((normalizedVectorEquiv B i).symm fun k ↦ g (MvPolynomial.X k)).property
      rw [hwi]
      change 1 = z * algebraMap A B (v i)
      rw [mul_comm, hu]
    · have hwi : wi k = g (MvPolynomial.X ⟨k, hk⟩) := by
        simp [wi, normalizedVectorEquiv, hk]
      rw [hwi]
      exact fixedResidualChartTransitionHom_X (K := K) i j ⟨k, hk⟩
  change (e x).line = (e y).line
  rw [hx, hy, hi, map_smul, Submodule.span_singleton_smul_eq (IsUnit.of_mul_eq_one_right _ hu)]

/-- The first projection from the localized overlap is exactly the
coordinate-change morphism above. -/
theorem fixedResidualChartOverlapIso_hom_comp_transition :
    (fixedResidualChartOverlapIso G c b i j).hom ≫
      Spec.map (CommRingCat.ofHom (fixedResidualChartTransitionHom (K := K) i j).toRingHom) =
        pullback.fst f a := by
  apply (cancel_mono f).mp
  rw [Category.assoc, fixedResidualChartTransitionHom_comp G c b i j,
    ← Category.assoc, fixedResidualChartOverlapIso_hom_comp G c b i j, pullback.condition]

end QtSelection.Geometry.MonomialChart.Atlas
