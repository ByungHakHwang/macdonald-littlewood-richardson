import QtSelection.Geometry.Punctual.ChartDisjointSignKernel
import QtSelection.Geometry.Punctual.OrderedMatchingLocalization
import QtSelection.Geometry.Punctual.SignIdealBaseChange

/-!
# The localized matching sign ideal on disjoint principal opens
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart

universe u v

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R]
set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "T" => Localization M
local notation "U" => A ⊗[R] B
local notation "A₁" => orderedChartFiberRing K D T
local notation "B₁" => orderedChartFiberRing K E T
local notation "U₁" => A₁ ⊗[T] B₁
local notation "Uloc" => Localization (Algebra.algebraMapSubmonoid U M)
set_option hygiene true

variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable (M : Submonoid R)

local instance localizedDisjointSignInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance localizedDisjointSignOutputRing : CommRing U₁ :=
  @Algebra.TensorProduct.instCommRing T A₁ B₁ inferInstance inferInstance inferInstance
    inferInstance inferInstance

local instance localizedDisjointSignTensorRing : CommRing (T ⊗[R] U) :=
  @Algebra.TensorProduct.instCommRing R T U inferInstance inferInstance inferInstance
    inferInstance inferInstance
local instance localizedDisjointSignTensorLocalAlgebra : Algebra T (T ⊗[R] U) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := T) («A» := T) («B» := U)
local instance localizedDisjointSignTensorBaseAlgebra : Algebra R (T ⊗[R] U) :=
  Algebra.TensorProduct.leftAlgebra (R := R) (S := R) («A» := T) («B» := U)

/-- The transferred sign coefficient functional on the actual localized input algebra. -/
def orderedInputLocalizedProjection (p : U →ₗ[R] R) : U₁ →ₗ[T] T :=
  (SignIdeal.baseChangeProjection (R := R) («A» := U) T p).comp (orderedInputBaseChangeEquiv K D E R T).toLinearMap

/-- The projected actual matching ideal extends to the projected matching
ideal of the charts over localized coefficients. -/
theorem orderedChartProjectedMatchingIdeal_map_localization (p : U →ₗ[R] R) :
    (SignIdeal.projectedIdeal p (orderedChartMatchingIdeal K D E L R)).map (algebraMap R T) =
      SignIdeal.projectedIdeal (orderedInputLocalizedProjection K D E R M p)
        (orderedChartMatchingIdeal K D E L T) := by
  let e := Localization.tensorRightAlgEquiv M U
  let e' := orderedInputLocalizationEquiv K D E R M
  let q : Uloc →ₗ[T] T := (SignIdeal.baseChangeProjection (R := R) («A» := U) T p).comp e.symm.toLinearMap
  let q' := orderedInputLocalizedProjection K D E R M p
  let I := orderedChartMatchingIdeal K D E L T
  have hq (a : U) : q (algebraMap U Uloc a) = algebraMap R T (p a) := by
    change SignIdeal.baseChangeProjection (R := R) («A» := U) T p (e.symm (algebraMap U Uloc a)) = _
    rw [← Localization.tensorRightAlgEquiv_apply_one_tmul M a, AlgEquiv.symm_apply_apply]
    simp only [SignIdeal.baseChangeProjection_tmul, smul_eq_mul, mul_one]
  have hq' : q'.comp e'.symm.toLinearMap = q := by
    apply LinearMap.ext
    intro a
    change SignIdeal.baseChangeProjection (R := R) («A» := U) T p
      ((orderedInputBaseChangeEquiv K D E R T) (e'.symm a)) = _
    change _ = SignIdeal.baseChangeProjection (R := R) («A» := U) T p (e.symm a)
    let g := orderedInputBaseChangeEquiv K D E R T
    change SignIdeal.baseChangeProjection (R := R) («A» := U) T p (g (g.symm (e.symm a))) = _
    rw [g.apply_symm_apply]
  rw [← SignIdeal.projectedIdeal_localization M p _ q hq,
    orderedChartMatchingIdeal_map_localization]
  change SignIdeal.projectedIdeal q (I.map e'.toRingHom) = SignIdeal.projectedIdeal q' I
  rw [← hq']
  exact SignIdeal.projectedIdeal_transport e' q' I

section Disjoint

variable [CharZero K] [IsAlgClosed K] [Algebra K R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]

omit [CharZero K] [IsAlgClosed K] in
private theorem chartFamily_localization {k : ℕ} (F₀ : FerrersIndex.{u} k)
    [Algebra (CoordinateRing K (ferrersWords F₀)) R]
    [IsScalarTower K (CoordinateRing K (ferrersWords F₀)) R]
    (hk : 0 < k) (r : R) :
    (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords F₀))
      (Localization.Away r)) (by simp) : AffineFamily PlaneVar (Localization.Away r) k) =
    (chartAffineFamily (IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords F₀)) R)
      (by simp) : AffineFamily PlaneVar R k).baseChange (algebraMap R (Localization.Away r)) := by
  let q : R →ₐ[K] Localization.Away r := IsScalarTower.toAlgHom K R _
  let f : CoordinateRing K (ferrersWords F₀) →ₐ[K] R := IsScalarTower.toAlgHom K _ R
  have he : IsScalarTower.toAlgHom K (CoordinateRing K (ferrersWords F₀)) (Localization.Away r) =
      q.comp f := by
    ext a
    exact IsScalarTower.algebraMap_apply (CoordinateRing K (ferrersWords F₀)) R (Localization.Away r) a
  obtain ⟨i, hi⟩ := ferrersWords_hasOne hk F₀
  rw [he]
  exact chartAffineFamily_comp q f (by simp) hi

variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R (n + m))
local notation "c" => familyTriplePoint («S» := K) hn hm h F G H

omit [CharZero K] [IsAlgClosed K] in
set_option maxHeartbeats 3000000 in
/-- Comparison with the containment ideal on the localized input families
identifies the sign ideal sheaf with the restriction of the actual graph. -/
theorem orderedChartProjectedMatchingIdeal_disjointBasic_graphKernel_of_disjointGraphIdeal
    {p : U →ₗ[R] R} (r : AffineFamily.DisjointBasic F G) [IsOpenImmersion c]
    (hCompare :
      let S := Localization.Away r.val
      let F₁ : AffineFamily PlaneVar S n := chartAffineFamily (IsScalarTower.toAlgHom K D₀ S) (by simp)
      let G₁ : AffineFamily PlaneVar S m := chartAffineFamily (IsScalarTower.toAlgHom K E₀ S) (by simp)
      let H₁ : AffineFamily PlaneVar S (n + m) := chartAffineFamily (IsScalarTower.toAlgHom K L₀ S) (by simp)
      IsCoprime F₁.ideal G₁.ideal →
        SignIdeal.projectedIdeal (orderedInputLocalizedProjection K D E R (Submonoid.powers r.val) p)
          (orderedChartMatchingIdeal K D E L S) = F₁.containmentIdeal H₁ ⊔ G₁.containmentIdeal H₁) :
    (globalUnionGraphMap K hn hm h).ker.comap (principalMap r.val ≫ c) =
      Scheme.IdealSheafData.ofIdealTop
        (((SignIdeal.projectedIdeal p (orderedChartMatchingIdeal K D E L R)).map
            (algebraMap R (Localization.Away r.val))).map
          (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r.val))).inv.hom) := by
  let S := Localization.Away r.val
  let q : R →ₐ[K] S := IsScalarTower.toAlgHom K R S
  let F₁ : AffineFamily PlaneVar S n := chartAffineFamily (IsScalarTower.toAlgHom K D₀ S) (by simp)
  let G₁ : AffineFamily PlaneVar S m := chartAffineFamily (IsScalarTower.toAlgHom K E₀ S) (by simp)
  let H₁ : AffineFamily PlaneVar S (n + m) := chartAffineFamily (IsScalarTower.toAlgHom K L₀ S) (by simp)
  have hF : F₁ = (F).baseChange q.toRingHom := chartFamily_localization K R D hn r.val
  have hG : G₁ = (G).baseChange q.toRingHom := chartFamily_localization K R E hm r.val
  have hH : H₁ = (H).baseChange q.toRingHom := chartFamily_localization K R L h r.val
  have hc : IsCoprime F₁.ideal G₁.ideal := by
    rw [hF, hG]
    exact AffineFamily.baseChange_coprime_on_disjointBasic F G r
  have he : familyTriplePoint («S» := K) hn hm h F₁ G₁ H₁ = principalMap r.val ≫ c := by
    rw [hF, hG, hH]
    exact familyTriplePoint_natural hn hm h F G H q
  let : IsOpenImmersion (familyTriplePoint («S» := K) hn hm h F₁ G₁ H₁) :=
    he ▸ inferInstanceAs (IsOpenImmersion (principalMap r.val ≫ c))
  have hKer := disjointUnionGraphMap_ker_comap_eq_ofIdealTop hn hm h
    (IsScalarTower.toAlgHom K D₀ S) (IsScalarTower.toAlgHom K E₀ S) H₁ hc
  rw [← he, hKer, orderedChartProjectedMatchingIdeal_map_localization, hCompare hc]

end Disjoint

end QtSelection.Geometry.MonomialChart.Atlas
