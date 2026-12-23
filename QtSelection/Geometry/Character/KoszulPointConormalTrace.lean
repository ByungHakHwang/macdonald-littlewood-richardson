import QtSelection.Geometry.Character.KoszulPointConormalAction
import QtSelection.Geometry.Character.KoszulPointTorTrace

/-!
# Euler trace in a conormal eigenbasis over the ground field
-/

noncomputable section

open scoped TensorProduct

universe u v

namespace QtSelection.Geometry.Koszul

open RingTheory.Sequence Character

set_option quotPrecheck false
set_option hygiene false
local notation "J" => Ideal.span (Set.range (finEquations a))
set_option hygiene true

variable (K : Type u) [Field K] {R : Type u} [CommRing R]
  [Algebra K R] [Algebra R K] [IsScalarTower K R K] {n : ℕ}
variable (a : Fin n → R)

set_option maxRecDepth 2000 in
/-- In a geometric conormal eigenbasis, the ground-field Euler trace of
the actual point Tor equals the product of the weight binomials. -/
theorem groundFieldPointTorEulerTrace_eq_nativeConormalProd
    (σ : R ≃+* R) (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
    (hReg : IsWeaklyRegular R (List.ofFn a)) (hZero : ∀ i, algebraMap R K (a i) = 0)
    (hIdeal : Ideal.span (Set.range (finEquations (σ ∘ a))) ≤ J)
    {ι : Type v} [Fintype ι] (b : Module.Basis ι K (K ⊗[R] J)) (w : ι → K)
    (hWeight : ∀ i, equationIdealPointAction K σ hσ a hIdeal (b i) = w i • b i) :
    groundFieldPointTorEulerTrace K σ hσ a hIdeal = ∏ i, (1 - w i) := by
  obtain ⟨M, hM⟩ := exists_equationMatrix_of_ideal_le (σ ∘ a) a hIdeal
  let E := pointConormalCoordinateEquiv K a hReg hZero
  let F := Matrix.toLin (Pi.basisFun K (KoszulFin.{u} n)) (Pi.basisFun K (KoszulFin.{u} n))
    (M.map (algebraMap R K))
  let b' := b.map E.symm
  have hF (x : KoszulFin.{u} n → K) :
      equationIdealPointAction K σ hσ a hIdeal (E x) = E (F x) :=
    DFunLike.congr_fun
      (pointConormalCoordinateEquiv_equationIdealPointAction K σ hσ a hReg hZero hIdeal M hM) x
  have hB (i : ι) : F (b' i) = w i • b' i := by
    apply E.injective
    change E (F (E.symm (b i))) = E (w i • E.symm (b i))
    rw [← hF, map_smul, E.apply_symm_apply, hWeight]
  have hCard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis b', Module.finrank_fintype_fun_eq_card]
    simp [KoszulFin]
  unfold groundFieldPointTorEulerTrace
  simp only [trace_groundFieldPointTorAction_eq_exterior K σ hσ a hReg hZero hIdeal M hM]
  calc
    _ = ∑ p ∈ Finset.range (Fintype.card ι + 1), (-1 : K) ^ p *
        LinearMap.trace K (⋀[K]^p (KoszulFin.{u} n → K)) (exteriorPower.map p F) := by rw [hCard]
    _ = _ := alternating_exteriorTrace_eq_prod_of_basis_eigenvectors b' F w hB

end QtSelection.Geometry.Koszul
