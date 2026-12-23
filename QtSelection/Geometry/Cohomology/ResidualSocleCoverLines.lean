import QtSelection.Geometry.Cohomology.ResidualSocleCoverForms
import QtSelection.Geometry.AffineFamily.ResidualSocleFrame

/-!
# Covering the lines of a residual fibre over field extensions

The lifted dual forms continue to trivialize the residual lines over
every extension of the residue field. This is the field-point cover
condition for the affine functional charts.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

universe u v w s

set_option quotPrecheck false
set_option hygiene false
local notation "κ" => IsLocalRing.ResidueField (Localization.AtPrime p)
local notation "Gκ" => G.baseChange (algebraMap R κ)
local notation "Aκ" => MvPolynomial σ κ ⧸ (AffineFamily.ideal Gκ)
local notation "cκ" => fun v ↦ algebraMap R κ (c v)
local notation "Wκ" => residualPointSocle Gκ cκ
set_option hygiene true

variable {R : Type u} {σ : Type s} {ι : Type v} {η : Type w} [CommRing R]
  [Fintype ι] [DecidableEq ι] [Fintype η] {n : ℕ}
  (G : AffineFamily σ R (n + 1)) (c : σ → R)
  (b : Module.Basis ι R (MvPolynomial σ R ⧸ G.ideal)) (p : Ideal R) [p.IsPrime]

section Extension

variable (T : Type u) [Field T] [Algebra R T]
  [aKT : Algebra (IsLocalRing.ResidueField (Localization.AtPrime p)) T]
  [sRKT : IsScalarTower R (IsLocalRing.ResidueField (Localization.AtPrime p)) T]

include aKT sRKT

set_option maxHeartbeats 1000000
set_option maxRecDepth 1500

local notation "GT" => G.baseChange (algebraMap R T)
local notation "AT" => MvPolynomial σ T ⧸ (AffineFamily.ideal GT)

private theorem residualTowerIdeal_eq :
    Ideal.map (MvPolynomial.map (algebraMap κ T)) (Gκ).ideal = (GT).ideal := by
  change Ideal.map (MvPolynomial.map (algebraMap κ T))
    (Ideal.map (MvPolynomial.map (algebraMap R κ)) G.ideal) =
      Ideal.map (MvPolynomial.map (algebraMap R T)) G.ideal
  rw [Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro q
  change MvPolynomial.map (algebraMap κ T) (MvPolynomial.map (algebraMap R κ) q) = _
  rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq R κ T]

private def residualQuotientTower : T ⊗[κ] Aκ ≃ₐ[T] AT :=
  (quotientBaseChangeEquiv (S := T) (Gκ).ideal).trans
    (Ideal.quotientEquivAlgOfEq T (residualTowerIdeal_eq G p T))

private theorem residualQuotientTower_mk (q : MvPolynomial σ κ) :
    residualQuotientTower G p T (1 ⊗ₜ[κ] Ideal.Quotient.mk (Gκ).ideal q) =
      Ideal.Quotient.mk (GT).ideal (MvPolynomial.map (algebraMap κ T) q) := by
  simp only [residualQuotientTower, AlgEquiv.trans_apply, quotientBaseChangeEquiv_one_tmul_mk,
    Ideal.quotientEquivAlgOfEq_mk]

omit [Fintype ι] [DecidableEq ι] in
private theorem residualChartFunctional_tower (ℓ : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R)
    (x : Aκ) :
    residualSublineChartFunctional G b ℓ T (residualQuotientTower G p T (1 ⊗ₜ[κ] x)) =
      algebraMap κ T (residualSublineChartFunctional G b ℓ κ x) := by
  let a : Aκ →ₗ[κ] T ⊗[κ] Aκ := TensorProduct.mk κ T Aκ 1
  let e := (residualQuotientTower G p T).toLinearMap.restrictScalars κ
  let g := (residualSublineChartFunctional G b ℓ T).restrictScalars κ
  let gκ := residualSublineChartFunctional G b ℓ κ
  have h : g.comp (e.comp a) = (Algebra.linearMap κ T).comp gκ := by
    apply (residualSublineChartBasis G b κ).ext
    intro j
    have hj : residualQuotientTower G p T (1 ⊗ₜ[κ] residualSublineChartBasis G b κ j) =
        residualSublineChartBasis G b T j := by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (b j)
      rw [residualSublineChartBasis_apply, residualSublineChartBasis_apply, ← hq,
        quotientBaseChangeEquiv_one_tmul_mk, quotientBaseChangeEquiv_one_tmul_mk]
      exact (residualQuotientTower_mk G p T (MvPolynomial.map (algebraMap R κ) q)).trans
        (congrArg (Ideal.Quotient.mk (GT).ideal)
          ((MvPolynomial.map_map _ _ _).trans (by rw [← IsScalarTower.algebraMap_eq R κ T])))
    change residualSublineChartFunctional G b ℓ T
        (residualQuotientTower G p T (1 ⊗ₜ[κ] residualSublineChartBasis G b κ j)) =
      algebraMap κ T (residualSublineChartFunctional G b ℓ κ (residualSublineChartBasis G b κ j))
    rw [hj]
    simpa only [residualSublineChartFunctional, Module.Basis.constr_basis] using
      IsScalarTower.algebraMap_apply R κ T (ℓ (b j))
  exact LinearMap.congr_fun h x

private theorem residualQuotientTower_shift (v : σ) :
    residualQuotientTower G p T (1 ⊗ₜ[κ] Ideal.Quotient.mk (Gκ).ideal (X v - C (algebraMap R κ (c v)))) =
      Ideal.Quotient.mk (GT).ideal (X v - C (algebraMap R T (c v))) := by
  rw [residualQuotientTower_mk, map_sub, map_X, map_C, ← IsScalarTower.algebraMap_apply R κ T]

end Extension

variable [Finite σ]

/-- A residue-field socle basis determines a finite family of functional
charts covering every residual subline over every residue-field extension. -/
theorem exists_residualSubline_chart_cover_over_residue_extensions (e : Module.Basis η κ Wκ) :
    ∃ ℓ : η → (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R,
      ∀ (T : Type u) [Field T] [Algebra R T] [Algebra κ T] [IsScalarTower R κ T]
        (L : ResidualSubline (G.baseChange (algebraMap R T)) (fun v ↦ algebraMap R T (c v))),
        ∃ i, Function.Bijective ((residualSublineChartFunctional G b (ℓ i) T).comp L.line.subtype) := by
  obtain ⟨d, hd, ℓ, hℓ⟩ := exists_lifted_residualSocle_dual_forms G c b p e
  refine ⟨ℓ, fun T _ _ _ _ L ↦ ?_⟩
  let GT := G.baseChange (algebraMap R T)
  let WT := residualPointSocle GT (fun v ↦ algebraMap R T (c v))
  let a (v : σ) := Ideal.Quotient.mk (Gκ).ideal (X v - C (algebraMap R κ (c v)))
  let a' (v : σ) := Ideal.Quotient.mk (GT).ideal (X v - C (algebraMap R T (c v)))
  let h := annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq κ T (residualQuotientTower G p T)
    a a' (funext (residualQuotientTower_shift G c p T))
  let b' := (e.baseChange T).map h
  let e' : Module.Basis η T WT := b'
  have hdK : algebraMap R κ d ≠ 0 := by
    change IsLocalRing.residue (Localization.AtPrime p) (algebraMap R (Localization.AtPrime p) d) ≠ 0
    simpa only [ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p d] using hd
  have hdT : algebraMap κ T (algebraMap R κ d) ≠ 0 := (map_ne_zero (algebraMap κ T)).mpr hdK
  have hLW : L.line ≤ WT := fun v hv ↦ (mem_residualPointSocle _ _ _).mpr (L.annihilated v hv)
  have hL := L.rank_one (IsLocalRing.closedPoint T)
  rw [Module.rankAtStalk_eq_finrank_of_free] at hL
  apply exists_bijective_on_line_of_dual_forms WT L.line hLW hL e'
    (fun i ↦ residualSublineChartFunctional G b (ℓ i) T) (algebraMap κ T (algebraMap R κ d)) hdT
  intro i j
  have hj : (e' j : MvPolynomial σ T ⧸ (GT).ideal) =
      residualQuotientTower G p T (1 ⊗ₜ[κ] (e j : Aκ)) := by
    have hb : b' j = h (1 ⊗ₜ[κ] e j) :=
      (Module.Basis.map_apply _ h j).trans (congrArg h (Module.Basis.baseChange_apply T e j))
    exact (congrArg Subtype.val hb).trans (annihilatorSubmoduleBaseChangeAlongAlgEquivOfEq_tmul κ T
      (residualQuotientTower G p T) a a' (funext (residualQuotientTower_shift G c p T)) 1 (e j))
  rw [hj, residualChartFunctional_tower G b p T (ℓ i), hℓ i j, map_mul,
    Module.Basis.repr_self, Module.Basis.repr_self]
  classical
  by_cases hij : j = i <;> simp [hij]

end QtSelection.Geometry.AffineFamily
