import QtSelection.Geometry.Column.AxisSwapReduced
import QtSelection.Geometry.Column.SplittingCurvilinearRank

/-!
# Finite freeness on the curvilinear row chart

Axis exchange transports the finite-free ordered column algebra and its rank.
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev rowAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearRowIndex n
private abbrev columnAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

variable (S : Type u) [CommRing S] {n : ℕ}

local notation "Dᵣ" => rowAt S n
local notation "Dcol" => columnAt S n
local notation "Cᵣ" => CoordinateRing S (ferrersWords Dᵣ)
local notation "Ccol" => CoordinateRing S (ferrersWords Dcol)
local notation "Aᵣ" => reducedOrderedChartRing S Dᵣ
local notation "Acol" => reducedOrderedChartRing S Dcol

private abbrev rowChartSwap : Cᵣ ≃+* Ccol := (curvilinearRowToColumnChartAlgEquiv S n).toRingEquiv
private abbrev rowOrderedSwap : Aᵣ ≃+* Acol := ferrersTransposeReducedChartEquiv S Dcol

private theorem rowSwap_hom : (algebraMap Ccol Acol).comp (rowChartSwap S (n := n)).toRingHom =
    (rowOrderedSwap S (n := n)).toRingHom.comp (algebraMap Cᵣ Aᵣ) :=
  RingHom.ext fun c ↦ (ferrersTransposeReducedChartEquiv_input S Dcol c).symm

private theorem rowSwap_symm_hom : (algebraMap Cᵣ Aᵣ).comp (rowChartSwap S (n := n)).symm.toRingHom =
    (rowOrderedSwap S (n := n)).symm.toRingHom.comp (algebraMap Ccol Acol) := by
  apply RingHom.ext
  intro c
  apply (rowOrderedSwap S (n := n)).injective
  change rowOrderedSwap S (algebraMap Cᵣ Aᵣ ((rowChartSwap S).symm c)) =
    rowOrderedSwap S ((rowOrderedSwap S).symm (algebraMap Ccol Acol c))
  rw [RingEquiv.apply_symm_apply, ferrersTransposeReducedChartEquiv_input]
  exact congrArg (algebraMap Ccol Acol) ((rowChartSwap S).apply_symm_apply c)

variable [IsDomain S] (hn : 0 < n)

include hn

/-- The ordered row algebra is a free module over the row Hilbert chart. -/
theorem curvilinearRowReducedChart_free : Module.Free Cᵣ Aᵣ := by
  let eC := rowChartSwap S (n := n)
  let eA := rowOrderedSwap S (n := n)
  let _ : RingHomInvPair eC.toRingHom eC.symm.toRingHom := RingHomInvPair.of_ringEquiv eC
  let _ : RingHomInvPair eC.symm.toRingHom eC.toRingHom := RingHomInvPair.of_ringEquiv_symm eC
  let e : Aᵣ ≃ₛₗ[eC.toRingHom] Acol :=
    { eA.toAddEquiv with
      map_smul' := fun c a ↦ by
        change eA (c • a) = eC c • eA a
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        exact congrArg (· * eA a) (ferrersTransposeReducedChartEquiv_input S Dcol c) }
  let : Module.Free Ccol Acol := curvilinearReducedChart_free S hn
  exact Module.Free.of_equiv (σ := eC.symm.toRingHom) (σ' := eC.toRingHom) e.symm

/-- The ordered row algebra is finite over the row Hilbert chart. -/
theorem curvilinearRowReducedChart_finite : Module.Finite Cᵣ Aᵣ := by
  let : Module.Finite Ccol Acol := curvilinearReducedChart_finite S hn
  exact Module.Finite.of_equiv_equiv (rowChartSwap S (n := n)).symm
    (rowOrderedSwap S (n := n)).symm (rowSwap_symm_hom S)

/-- The reduced isospectral row chart has rank `n!` at every point. -/
theorem curvilinearRowReducedChart_rankAtStalk (p : PrimeSpectrum Cᵣ) :
    Module.rankAtStalk (R := Cᵣ) Aᵣ p = n.factorial := by
  let : Module.Free Cᵣ Aᵣ := curvilinearRowReducedChart_free S hn
  let : Nontrivial Cᵣ := p.nontrivial
  let : Nontrivial Ccol := (rowChartSwap S (n := n)).injective.nontrivial
  obtain ⟨b⟩ := curvilinearReducedChart_hasBasis S hn
  have h : Module.finrank Cᵣ Aᵣ = Module.finrank Ccol Acol :=
    Algebra.finrank_eq_of_equiv_equiv (rowChartSwap S (n := n)) (rowOrderedSwap S (n := n)) (rowSwap_hom S)
  calc
    _ = Module.finrank Cᵣ Aᵣ := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := Cᵣ) (M := Aᵣ)) p
    _ = Module.finrank Ccol Acol := h
    _ = _ := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)

end QtSelection.Geometry.Column
