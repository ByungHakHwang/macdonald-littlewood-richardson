import QtSelection.Geometry.AffineFamily.ResidualSublineAffineChart
import QtSelection.Geometry.Cohomology.ResidueCoefficients

/-!
# Lifting enough coordinate forms to cover a residual fibre

The dual coordinates of a basis of the residual socle can be lifted from
the residue field to the affine coefficient ring after one rescaling.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.AffineFamily

open QtSelection.Geometry.Cohomology

/-- The dual coordinates of a basis, even after a common nonzero
rescaling, include a coordinate which trivializes each line in the span. -/
theorem exists_bijective_on_line_of_dual_forms {F M η : Type*}
    [Field F] [AddCommGroup M] [Module F M] [Fintype η]
    (W L : Submodule F M) [Module.Finite F L] (hLW : L ≤ W)
    (hL : Module.finrank F L = 1) (e : Module.Basis η F W)
    (ℓ : η → M →ₗ[F] F) (d : F) (hd : d ≠ 0)
    (hℓ : ∀ i j, ℓ i (e j : M) = d * e.repr (e j) i) :
    ∃ i, Function.Bijective ((ℓ i).comp L.subtype) := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (hL ▸ (Nat.zero_lt_one : 0 < 1))
  let w : W := ⟨v, hLW v.property⟩
  have hw : w ≠ 0 := by
    intro h
    exact hv (Subtype.ext (congrArg (fun z : W ↦ (z : M)) h))
  have hcoord : ∃ i, e.repr w i ≠ 0 := by
    by_contra! h
    apply hw
    apply e.repr.injective
    ext i
    simp [h i]
  obtain ⟨i, hi⟩ := hcoord
  have hform : (ℓ i).comp W.subtype = d • e.coord i := by
    apply e.ext
    intro j
    exact hℓ i j
  let f := (ℓ i).comp L.subtype
  have hn : f v ≠ 0 := by
    change ((ℓ i).comp W.subtype) w ≠ 0
    rw [hform]
    exact mul_ne_zero hd hi
  have hf : f ≠ 0 := by
    intro h
    exact hn (LinearMap.congr_fun h v)
  have hsurj : Function.Surjective f :=
    surjective_of_nonzero_of_finrank_eq_one (Module.finrank_self F) hf
  have heq : Module.finrank F L = Module.finrank F F := hL.trans (Module.finrank_self F).symm
  exact ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hsurj, hsurj⟩

variable {R σ ι η : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype η]
  {n : ℕ} (G : AffineFamily σ R (n + 1)) (c : σ → R)
  (b : Module.Basis ι R (MvPolynomial σ R ⧸ G.ideal)) (p : Ideal R) [p.IsPrime]

local notation "K" => IsLocalRing.ResidueField (Localization.AtPrime p)
local notation "Gκ" => G.baseChange (algebraMap R K)
local notation "W" => residualPointSocle Gκ (fun v ↦ algebraMap R K (c v))

/-- A basis of the socle over the residue field admits lifted functionals
whose restrictions are its dual coordinates times a common nonzero scalar. -/
theorem exists_lifted_residualSocle_dual_forms (e : Module.Basis η K W) :
    ∃ d : R, d ∉ p ∧ ∃ ℓ : η → (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R, ∀ i j,
      residualSublineChartFunctional G b (ℓ i) K (e j : MvPolynomial σ K ⧸ (Gκ).ideal) =
      algebraMap R K d * e.repr (e j) i := by
  classical
  let φ := (residualSublineChartBasis G b K).equivFun
  let W' := (W).map φ.toLinearMap
  let ψ : W ≃ₗ[K] W' := φ.ofSubmodules _ _ rfl
  let e' := e.map ψ
  obtain ⟨d, hd, a, ha⟩ := exists_residue_coefficients_dual_on_subspace p W' e'
  let ℓ (i : η) := b.constr R (a i)
  refine ⟨d, hd, ℓ, fun i j ↦ ?_⟩
  change ((residualSublineChartBasis G b K).constr K
      (fun k ↦ algebraMap R K (ℓ i (b k)))) (e j : MvPolynomial σ K ⧸ (Gκ).ideal) = _
  rw [Module.Basis.constr_apply_fintype]
  calc
    _ = ∑ k, algebraMap R K (a i k) * (e' j : ι → K) k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [show ℓ i (b k) = a i k from b.constr_basis R (a i) k]
      change φ (e j : MvPolynomial σ K ⧸ (Gκ).ideal) k * _ = _
      rw [mul_comm]
      rfl
    _ = algebraMap R K d * e'.repr (e' j) i := ha i j
    _ = _ := by rw [Module.Basis.repr_self, Module.Basis.repr_self]

end QtSelection.Geometry.AffineFamily
