import QtSelection.LR.Horn.Spectra.AffineMonicRootBounds
import QtSelection.LR.Horn.Spectra.FiniteFiberLinearSeparator
import QtSelection.LR.Horn.Spectra.FiniteFiberRootLifting
import QtSelection.LR.Horn.Spectra.IntegralMinpolyClosedPoint
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Local openness of an integral projection on complex points

Integral affine coordinates are locally bounded and give finite fibers.
A linear coordinate separating one point of a fiber has a monic minimal
polynomial whose specialized roots extend to points of the variety.
-/

noncomputable section

open Filter
open scoped Topology NNReal

namespace QtSelection.LR.Horn

variable {σ τ : Type*}

/-- Polynomial zero loci are closed in the Euclidean topology. -/
theorem isClosed_affinePolynomial_zeroLocus (I : Ideal (MvPolynomial σ ℂ)) :
    IsClosed (MvPolynomial.zeroLocus ℂ I) := by
  have hEq : MvPolynomial.zeroLocus ℂ I =
      ⋂ p : I, {x : σ → ℂ | MvPolynomial.eval x p.val = 0} := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iInter.mpr fun p ↦ hx p p.property
    · intro hx p hp
      exact Set.mem_iInter.mp hx ⟨p, hp⟩
  rw [hEq]
  exact isClosed_iInter fun p ↦ isClosed_eq (MvPolynomial.continuous_eval p.val) continuous_const

/-- A point of a zero locus evaluates the affine coordinate algebra. -/
def affineAlgHomOfPoint (I : Ideal (MvPolynomial σ ℂ))
    {x : σ → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ I) :
    (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) hx

theorem affineAlgHomOfPoint_mk (I : Ideal (MvPolynomial σ ℂ))
    {x : σ → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ I) (p : MvPolynomial σ ℂ) :
    affineAlgHomOfPoint I hx (Ideal.Quotient.mkₐ ℂ I p) = MvPolynomial.eval x p :=
  Ideal.Quotient.lift_mk I (MvPolynomial.aeval x).toRingHom hx

private theorem eval_pointOfAffineAlgHom (I : Ideal (MvPolynomial σ ℂ))
    (g : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval (fun i ↦ g (Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i))) p =
      g (Ideal.Quotient.mkₐ ℂ I p) := by
  have hEq : MvPolynomial.aeval (fun i ↦ g (Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i))) =
      g.comp (Ideal.Quotient.mkₐ ℂ I) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
  exact DFunLike.congr_fun hEq p

/-- Any Euclidean neighborhood of a point of an integral affine projection
contains a point over each sufficiently nearby parameter. -/
theorem eventually_integral_affineProjection_lifts [Fintype σ]
    (I : Ideal (MvPolynomial σ ℂ)) [I.IsPrime]
    [Algebra (MvPolynomial τ ℂ) (MvPolynomial σ ℂ ⧸ I)]
    [IsScalarTower ℂ (MvPolynomial τ ℂ) (MvPolynomial σ ℂ ⧸ I)]
    [Algebra.IsIntegral (MvPolynomial τ ℂ) (MvPolynomial σ ℂ ⧸ I)]
    [FaithfulSMul (MvPolynomial τ ℂ) (MvPolynomial σ ℂ ⧸ I)]
    (B : τ → MvPolynomial σ ℂ)
    (hB : ∀ j, Ideal.Quotient.mkₐ ℂ I (B j) =
      algebraMap (MvPolynomial τ ℂ) (MvPolynomial σ ℂ ⧸ I) (MvPolynomial.X j))
    (x₀ : σ → ℂ) (hx₀ : x₀ ∈ MvPolynomial.zeroLocus ℂ I)
    (U : Set (σ → ℂ)) (hU : IsOpen U) (hxU : x₀ ∈ U) :
    ∀ᶠ y in 𝓝 (fun j ↦ MvPolynomial.eval x₀ (B j)),
      ∃ x ∈ U, x ∈ MvPolynomial.zeroLocus ℂ I ∧ (fun j ↦ MvPolynomial.eval x (B j)) = y := by
  classical
  let P := MvPolynomial τ ℂ
  let A := MvPolynomial σ ℂ ⧸ I
  let V := MvPolynomial.zeroLocus ℂ I
  let β (x : σ → ℂ) (j : τ) := MvPolynomial.eval x (B j)
  let y₀ := β x₀
  let X (i : σ) : A := Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i)
  let S : Set ((τ → ℂ) × (σ → ℂ)) := {q | q.2 ∈ V ∧ β q.2 = q.1}
  have hβ : Continuous β := continuous_pi fun j ↦ MvPolynomial.continuous_eval (B j)
  have hS : IsClosed S := ((isClosed_affinePolynomial_zeroLocus I).preimage continuous_snd).inter
    (isClosed_eq (hβ.comp continuous_snd) continuous_fst)
  have hPoint (y : τ → ℂ) (x : σ → ℂ) (hx : x ∈ V) (hb : β x = y) :
      (MvPolynomial.eval y : P →+* ℂ) =
        (affineAlgHomOfPoint I hx).toRingHom.comp (algebraMap P A) := by
    have he : MvPolynomial.aeval y =
        (affineAlgHomOfPoint I hx).comp (IsScalarTower.toAlgHom ℂ P A) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
      change y j = affineAlgHomOfPoint I hx (algebraMap P A (MvPolynomial.X j))
      rw [← hB j, affineAlgHomOfPoint_mk]
      exact (congrFun hb j).symm
    exact congrArg AlgHom.toRingHom he
  have hRoot (u : A) (y : τ → ℂ) (x : σ → ℂ) (hx : x ∈ V) (hb : β x = y) :
      ((minpoly P u).map (MvPolynomial.eval y)).IsRoot (affineAlgHomOfPoint I hx u) := by
    change ((minpoly P u).map (MvPolynomial.eval y)).eval (affineAlgHomOfPoint I hx u) = 0
    rw [Polynomial.eval_map, hPoint y x hx hb]
    calc
      _ = affineAlgHomOfPoint I hx (Polynomial.aeval u (minpoly P u)) :=
        (Polynomial.hom_eval₂ (minpoly P u) (algebraMap P A) (affineAlgHomOfPoint I hx).toRingHom u).symm
      _ = 0 := by rw [minpoly.aeval, map_zero]
  let R (i : σ) : Polynomial P := minpoly P (X i)
  have hR (i : σ) : (R i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (X i))
  have hCoordinates (y : τ → ℂ) (x : σ → ℂ) (hx : (y, x) ∈ S) (i : σ) :
      ((R i).map (MvPolynomial.eval y)).IsRoot (x i) := by
    have he : affineAlgHomOfPoint I hx.1 (X i) = x i := by
      dsimp only [X]
      rw [affineAlgHomOfPoint_mk, MvPolynomial.eval_X]
    exact he ▸ hRoot (X i) y x hx.1 hx.2
  let F : Set (σ → ℂ) := {x | (y₀, x) ∈ S}
  have hFinite : F.Finite := by
    let r (i : σ) := ((R i).map (MvPolynomial.eval y₀)).roots.toFinset
    refine (Fintype.piFinset r).finite_toSet.subset ?_
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots ((hR i).map (MvPolynomial.eval y₀)).ne_zero).mpr (hCoordinates y₀ x hx i))
  obtain ⟨c, hc⟩ := exists_linear_coordinate_separating_finite_fiber F hFinite x₀
  let f (x : σ → ℂ) := ∑ i, c i * x i
  have hf : Continuous f :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
  let u : A := ∑ i, algebraMap ℂ A (c i) * X i
  have hu (g : A →ₐ[ℂ] ℂ) : g u = f (fun i ↦ g (X i)) := by
    simp only [u, f, map_sum, map_mul, g.commutes]
    rfl
  have hfu (x : σ → ℂ) (hx : x ∈ V) : affineAlgHomOfPoint I hx u = f x := by
    rw [hu]
    congr 1
    funext i
    dsimp only [X]
    rw [affineAlgHomOfPoint_mk, MvPolynomial.eval_X]
  let p (y : τ → ℂ) := (minpoly P u).map (MvPolynomial.eval y)
  have hMonic : (minpoly P u).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral u)
  have hpMonic (y : τ → ℂ) : (p y).Monic := hMonic.map _
  have hpDegree (y : τ → ℂ) : (p y).natDegree = (minpoly P u).natDegree := hMonic.natDegree_map _
  choose D hD using fun i ↦ eventually_bounded_roots_monic_affine_specialization (R i) (hR i) y₀
  let K : Set (σ → ℂ) := Set.univ.pi (fun i ↦ Metric.closedBall (0 : ℂ) (D i : ℝ))
  have hK : IsCompact K := isCompact_univ_pi fun i ↦ isCompact_closedBall _ _
  have hKAll : ∀ᶠ y in 𝓝 y₀, ∀ x, (y, x) ∈ S → x ∈ K := by
    filter_upwards [Filter.eventually_all.mpr hD] with y hy x hx i _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact_mod_cast (hy i (x i) (hCoordinates y x hx i)).le
  let _ : IsIntegrallyClosed P := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hLift : ∀ᶠ y in 𝓝 y₀, ∀ t, (p y).IsRoot t →
      ∃ x ∈ K, (y, x) ∈ S ∧ f x = t := by
    filter_upwards [hKAll] with y hy t ht
    have he : (minpoly P u).eval₂ (MvPolynomial.aeval y).toRingHom t = 0 := by
      have hEval : ((minpoly P u).map (MvPolynomial.eval y)).eval t = 0 := ht
      rwa [Polynomial.eval_map] at hEval
    obtain ⟨g, hg, hgu⟩ := exists_algHom_extension_of_minpoly_eval₂_eq_zero (MvPolynomial.aeval y) u t he
    let x (i : σ) := g (X i)
    have hxV : x ∈ V := by
      intro q hq
      change MvPolynomial.eval x q = 0
      rw [eval_pointOfAffineAlgHom I g, show Ideal.Quotient.mkₐ ℂ I q = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]
    have hxβ : β x = y := by
      funext j
      change MvPolynomial.eval x (B j) = y j
      rw [eval_pointOfAffineAlgHom I g, hB, hg, MvPolynomial.aeval_X]
    exact ⟨x, hy x ⟨hxV, hxβ⟩, ⟨hxV, hxβ⟩, (hu g).symm.trans hgu⟩
  exact eventually_exists_near_point_of_monic_root_lifts S hS K hK f hf y₀ x₀ p
    (minpoly P u).natDegree (Eventually.of_forall hpMonic) (Eventually.of_forall hpDegree)
    ((hfu x₀ hx₀) ▸ hRoot u y₀ x₀ hx₀ rfl)
    (continuous_eval_monic_affine_specialization _ hMonic (f x₀)).continuousAt
    hLift (fun z _ hz hEq ↦ hc z hz hEq) U hU hxU

end QtSelection.LR.Horn
