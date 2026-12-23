import QtSelection.Geometry.Canonical.PolynomialResolutionSheafSections
import QtSelection.Geometry.Canonical.ProjectiveGradedChartLocalization
import QtSelection.Geometry.Canonical.ProjectiveNegativeTwistSingletonRatio
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Augmenting a native twist complex from graded projective sections

The homogeneous basis vectors give actual morphisms from the associated
negative twists. Their finite sum evaluates the same fractions as the
graded module map on each standard affine chart.
-/

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjSpace CategoryTheory CategoryTheory.Limits Opposite ProjSpaceCech
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.GlueOfCocycle
open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open scoped DirectSum

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open QtSelection.Algebra

universe u v

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts MvPolynomial.gradedAlgebra
  GradedModule.acg GradedModule.modR GradedModule.Frac.setoid GradedModule.sec.instAddCommGroup
  GradedModule.sec.instModule

private theorem finiteSheafBiproduct_desc_app {X : Scheme.{u}} {J : Type v} [Fintype J]
    (L : J → X.Modules) {N : X.Modules} (s : ∀ j, L j ⟶ N) (V : X.Opens)
    (x : Γ(finiteSheafBiproduct L, V)) :
    (biproduct.desc s).app V x = ∑ j, (s j).app V (finiteSheafSectionsEquiv L V x j) := by
  let e := finiteSheafSectionsEquiv L V
  have hx : x = ∑ j, (finiteSheafBiproductι L j).app V (e x j) := (e.symm_apply_apply x).symm
  calc
    _ = (biproduct.desc s).app V (∑ j, (finiteSheafBiproductι L j).app V (e x j)) :=
      congrArg ((biproduct.desc s).app V) hx
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← AddCommGrpCat.comp_apply, ← Hom.comp_app, biproduct.ι_desc]

variable {R : Type u} [CommRing R] {m lower : ℕ}

local notation "N" => (m + 1)
local notation "I" => Fin (m + 1 + 1)
local notation "S" => MvPolynomial I R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "T" => negativeTwistingSheaf R N
local notation "C" => negativeTwistingCocycle R N

variable {F : Scheme.Modules (projectiveSpace R (m + 1))}
variable {M : FiniteGradedModule (polynomialHomogeneousGrade R (Fin (m + 1 + 1))) lower}

local notation "D" => ProjectiveGradedSections (R := R) (n := N) F

variable (f : M.obj →ₗ[MvPolynomial (Fin (m + 1 + 1)) R] ProjectiveGradedSections (R := R) (n := m + 1) F)
  (b : FiniteGradedModule.HomogeneousBasis M)

local notation "PFn" => polynomialModuleForProj (R := R) (n := N) (lower := lower) M

section BasisMaps

variable [Module (MvPolynomial (Fin (m + 1 + 1)) R) (ProjectiveGradedSections (R := R) (n := m + 1) F)]

/-- The image of a homogeneous basis vector is a morphism from its
corresponding negative twist. -/
def projectiveGradedSheafAugmentationComponent
    (f : M.obj →ₗ[S] D) (b : FiniteGradedModule.HomogeneousBasis M) (j : Fin b.rank) :
    negativeTwistingSheaf R (m + 1) (b.degree j) ⟶ F :=
  (f (b.basis j)) (b.degree j)

/-- The native augmentation is the sum of the sheaf maps supplied by the
images of the homogeneous basis vectors. -/
def projectiveGradedSheafAugmentation
    (f : M.obj →ₗ[S] D) (b : FiniteGradedModule.HomogeneousBasis M) :
    projectiveTwistSheafBiproduct R m b.degree ⟶ F := by
  let component (j : Fin b.rank) : negativeTwistingSheaf R (m + 1) (b.degree j) ⟶ F :=
    projectiveGradedSheafAugmentationComponent f b j
  exact biproduct.desc component

end BasisMaps

variable (i : Fin (m + 1 + 1))

local notation "W[" i "]" => coordinateIntersection R N {i}
local notation "U[" i "]" => standardOpen R N i
local notation "h[" i "]" => coordinateIntersection_le_standardOpen R N (Finset.mem_singleton_self i)

private theorem projectiveGradedSheafAugmentation_component_fraction
    (b : FiniteGradedModule.HomogeneousBasis M) (i : Fin (m + 1 + 1))
    (q : (polynomialModuleForProj (R := R) (n := m + 1) (lower := lower) M).Frac {i})
    (j : Fin b.rank) (d : ℕ) (hd : (∑ k, (q.denExp k : ℤ)) = (d : ℤ))
    (hdi : q.denExp i = d) (s : negativeTwistingSheaf R (m + 1) (b.degree j) ⟶ F)
    (v : ℕ → M.obj → Γ(F, standardOpen R (m + 1) i))
    (hv₀ : v d 0 = 0)
    (hvS : s.app (U[i]) (glueFrame (C (b.degree j)) (ULift.up i)) = v (b.degree j) (b.basis j))
    (hvP : ∀ (e : ℕ) (p : 𝒜 e), e + b.degree j = d →
      v d (p.val • b.basis j) = homogeneousRatioSection R N e p i • v (b.degree j) (b.basis j)) :
    s.app (coordinateIntersection R (m + 1) {i})
      (negativeTwistingSectionEquivAt R N (b.degree j) i (Finset.mem_singleton_self i)
        (projectiveHomogeneousBasisFractionEquiv (R := R) (n := m + 1) b {i}
          (GradedModule.sec.mk (polynomialModuleForProj (R := R) (n := m + 1) M) {i} q) j)) =
      F.presheaf.map (homOfLE (coordinateIntersection_le_standardOpen R (m + 1) (Finset.mem_singleton_self i))).op
        (v d (b.basis.equivFun q.num j • b.basis j)) := by
  let p := b.basis.equivFun q.num j
  let z : (GradedModule.FD R N (-(b.degree j : ℤ))).Frac {i} :=
    ⟨q.denExp, q.hden, p, (projectiveHomogeneousBasisToCoefficients b).mem_grade _ _
      q.hnum j (Set.mem_univ j)⟩
  rw [projectiveHomogeneousBasisFractionEquiv_mk]
  change s.app (W[i]) (negativeTwistingSectionEquivAt R N (b.degree j) i (Finset.mem_singleton_self i)
    (GradedModule.sec.mk _ {i} z)) = F.presheaf.map (homOfLE (h[i])).op (v d (p • b.basis j))
  have hx : q.num ∈ M.grade d :=
    (mem_polynomialModuleForProj_grade_natCast M d q.num).mp (hd ▸ q.hnum)
  have hc := (mem_shiftedFreeGrade (polynomialHomogeneousGrade R I) b.degree).mp
    (basisEquivFun_mem_of_homogeneous (polynomialHomogeneousGrade R I) M.grade b.degree b.basis b.mem_grade hx) j
  by_cases hj : b.degree j ≤ d
  · let e := d - b.degree j
    have hp : p ∈ 𝒜 e := by
      rw [ite_eq_left hj] at hc
      exact hc
    let p' : 𝒜 e := ⟨p, hp⟩
    have hden : z.denExp i = b.degree j + e := hdi.trans (by dsimp [e]; omega)
    have hpoly := hvP e p' (Nat.sub_add_cancel hj)
    rw [negativeTwistingSectionEquivAt_singleton_ratio R N (b.degree j) e i p' z rfl hden,
      Hom.app_smul, hpoly]
    have hn := PresheafOfModules.naturality_apply s.val (homOfLE (h[i])).op (glueFrame (C (b.degree j)) (ULift.up i))
    change s.app (W[i]) ((T (b.degree j)).presheaf.map (homOfLE (h[i])).op
        (glueFrame (C (b.degree j)) (ULift.up i))) =
      F.presheaf.map (homOfLE (h[i])).op (s.app (U[i]) (glueFrame (C (b.degree j)) (ULift.up i))) at hn
    rw [hn, hvS]
    exact (F.map_smul (homOfLE (h[i])) (homogeneousRatioSection R N e p' i)
      (v (b.degree j) (b.basis j))).symm
  · have hp : p = 0 := by simpa only [ite_eq_right hj, AddSubmonoid.mem_bot] using hc
    have hz : GradedModule.sec.mk _ {i} z = 0 := by
      apply (GradedModule.sec_mk_eq_zero_iff _ {i} z).mpr
      refine ⟨0, fun _ _ ↦ rfl, ?_⟩
      have hn : z.num = 0 := hp
      rw [hn, map_zero]
    rw [hz, map_zero, map_zero, hp, zero_smul, hv₀, map_zero]

/-- Evaluating an actual augmentation on standard-chart fractions agrees
with the original map into homogeneous sections. -/
theorem projectiveGradedSheafAugmentation_fraction_action_ofScalar
    (hProduct : ProjectiveGradedChartScalarCompatibility M f i) (x : (PFn).sec {i}) :
    (projectiveGradedSheafAugmentation f b).app (W[i])
      (polynomialResolutionTwistSectionEquiv i (Finset.mem_singleton_self i) b x) =
      F.presheaf.map (homOfLE (h[i])).op (projectiveGradedChartEvaluationOfScalar M f i hProduct x) := by
  obtain ⟨q⟩ := x
  let d := q.denExp i
  have hd : (∑ k, (q.denExp k : ℤ)) = (d : ℤ) := by
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hni ↦ (hni (Finset.mem_univ i)).elim)
    rw [q.hden j (by simpa only [Finset.mem_singleton] using hj), Nat.cast_zero]
  change (projectiveGradedSheafAugmentation f b).app (W[i])
      (polynomialResolutionTwistSectionEquiv i (Finset.mem_singleton_self i) b (GradedModule.sec.mk (PFn) {i} q)) =
    F.presheaf.map (homOfLE (h[i])).op (projectiveGradedChartEvaluationOfScalar M f i hProduct (GradedModule.sec.mk (PFn) {i} q))
  rw [projectiveGradedSheafAugmentation, finiteSheafBiproduct_desc_app,
    projectiveGradedChartEvaluationOfScalar_of_fraction_degree M f i hProduct q d hd]
  simp only [polynomialResolutionTwistSectionEquiv_coord]
  let v (t : ℕ) : M.obj →+ Γ(F, U[i]) :=
    AddMonoidHom.mk' (projectiveGradedChartEvaluateNatDegree M f i t)
      (projectiveGradedChartEvaluateNatDegree_add M f i t)
  have hv (t : ℕ) (z : M.obj) : v t z = projectiveGradedChartEvaluateNatDegree M f i t z := rfl
  calc
    _ = ∑ j, F.presheaf.map (homOfLE (h[i])).op (v d (b.basis.equivFun q.num j • b.basis j)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply projectiveGradedSheafAugmentation_component_fraction b i q j d hd rfl _ (fun t z ↦ v t z)
      · exact (v d).map_zero
      · rfl
      · intro e p he
        rw [hv, hv]
        exact hProduct (b.basis j) (b.mem_grade j) p he
    _ = _ := by
      rw [← map_sum]
      apply congrArg (F.presheaf.map (homOfLE (h[i])).op)
      exact (map_sum (v d) _ _).symm.trans
        ((congrArg (v d) (b.basis.sum_equivFun q.num)).trans (hv d q.num))

end QtSelection.Geometry.Canonical.ProjectiveSpace
