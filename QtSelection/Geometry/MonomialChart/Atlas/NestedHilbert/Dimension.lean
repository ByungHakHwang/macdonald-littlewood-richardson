import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ChartCanonicalStalk
import QtSelection.Geometry.MonomialChart.Atlas.PlaneDimension
import QtSelection.Geometry.Column.Family

/-!
# Krull dimension of the consecutive nested Hilbert scheme

At the generic point of every irreducible component of a compatible chart,
the cotangent rank computes the transcendence degree of the function field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

private theorem finrank_kaehler_eq_trdeg (K F : Type u) [Field K] [Field F]
    [CharZero K] [Algebra K F] :
    Module.finrank F (KaehlerDifferential K F) = (Algebra.trdeg K F).toNat := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
  let v : s → F := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  let E := IntermediateField.adjoin K (Set.range v)
  let P := MvPolynomial s K
  let e : P ≃ₐ[K] A := hs.1.aevalEquiv
  let : Algebra P A := e.toRingHom.toAlgebra
  let : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun x ↦ (e.commutes x).symm
  let : Algebra.FormallyEtale P A := Algebra.FormallyEtale.of_equiv
    (AlgEquiv.ofBijective (Algebra.ofId P A) e.bijective)
  let : Algebra.FormallyEtale A E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let : Algebra.IsAlgebraic E F := hs.isAlgebraic_field
  let : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  let : Module.Free A (KaehlerDifferential K A) := Module.Free.of_equiv
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P A)
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E F).finrank_eq,
    Module.finrank_baseChange,
    ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A E).finrank_eq,
    Module.finrank_baseChange,
    ← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K P A).finrank_eq,
    Module.finrank_baseChange, ← hs.cardinalMk_eq_trdeg]
  have h := (KaehlerDifferential.mvPolynomialBasis K s).mk_eq_rank''
  exact congrArg Cardinal.toNat h.symm

private theorem coheight_eq_trdeg_residueField (K A : Type u) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (p : PrimeSpectrum A) :
    (Order.coheight p : WithBot ℕ∞) = ((Algebra.trdeg K p.asIdeal.ResidueField).toNat : ℕ) := by
  have h : Set.Ici p = PrimeSpectrum.zeroLocus (p.asIdeal : Set A) := by
    ext q
    change p.asIdeal ≤ q.asIdeal ↔ _
    rw [PrimeSpectrum.mem_zeroLocus]
    rfl
  rw [Order.coheight_eq_krullDim_Ici, h, ← ringKrullDim_quotient (R := A) p.asIdeal]
  exact Punctual.ringKrullDim_eq_trdeg_fraction K (A ⧸ p.asIdeal) p.asIdeal.ResidueField

private theorem rankAtStalk_kaehler_eq_coheight_of_minimal (K A : Type u)
    [Field K] [CharZero K] [CommRing A] [IsReduced A] [Algebra K A]
    [Algebra.FiniteType K A] [Module.Flat A (KaehlerDifferential K A)]
    [Module.Finite A (KaehlerDifferential K A)]
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A) :
    (Module.rankAtStalk (KaehlerDifferential K A) p : WithBot ℕ∞) = Order.coheight p := by
  let R := Localization.AtPrime p.asIdeal
  let F := p.asIdeal.ResidueField
  let : Ring.KrullDimLE 0 R := Ring.KrullDimLE.of_isLocalization p.asIdeal hp R
  have hField : IsField R := Ring.KrullDimLE.isField_of_isReduced
  let e : R ≃ₐ[A] F := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A R F) ⟨by
    intro x y hxy
    apply sub_eq_zero.mp
    have h : IsLocalRing.residue R (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    simpa [(IsLocalRing.isField_iff_maximalIdeal_eq.mp hField)] using
      (IsLocalRing.residue_eq_zero_iff _).mp h, IsLocalRing.residue_surjective⟩
  let : IsLocalization p.asIdeal.primeCompl F := IsLocalization.isLocalization_of_algEquiv
    p.asIdeal.primeCompl e
  let : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization p.asIdeal.primeCompl
  rw [Module.rankAtStalk_eq,
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A F).finrank_eq,
    finrank_kaehler_eq_trdeg K F, coheight_eq_trdeg_residueField K A p]

/-- On a smooth integral affine scheme, all cotangent fibres have
dimension equal to the dimension of the coefficient algebra. -/
theorem rankAtStalk_kaehler_eq_ringKrullDim_of_smoothDomain (K A : Type u)
    [Field K] [CharZero K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.Smooth K A]
    (p : PrimeSpectrum A) :
    (Module.rankAtStalk (KaehlerDifferential K A) p : WithBot ℕ∞) = ringKrullDim A := by
  let η : PrimeSpectrum A := ⊥
  have hMin : η.asIdeal ∈ minimalPrimes A :=
    ⟨⟨Ideal.isPrime_bot, bot_le⟩, fun _ _ _ ↦ bot_le⟩
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : Module.Flat A (KaehlerDifferential K A) := Module.Flat.of_projective
  let : Module.FinitePresentation A (KaehlerDifferential K A) :=
    Module.finitePresentation_of_finite A _
  have hLC : IsLocallyConstant (Module.rankAtStalk (R := A) (KaehlerDifferential K A)) :=
    Module.isLocallyConstant_rankAtStalk
  have hRank := hLC.apply_eq_of_preconnectedSpace p η
  rw [hRank, rankAtStalk_kaehler_eq_coheight_of_minimal K A η hMin]
  exact Order.coheight_bot_eq_krullDim

variable (K : Type u) [Field K] [CharZero K]

/-- At each generic point of a compatible nested chart, the dimension of the
irreducible component is twice the larger length. -/
theorem nestedChart_coheight_of_minimal {n : ℕ} (hn : 0 < n)
    (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} (n + 1))
    (hDE : D.down.val.cells ⊆ E.down.val.cells)
    (p : PrimeSpectrum (nestedChartRing K D E)) (hp : p.asIdeal ∈ minimalPrimes _) :
    (Order.coheight p : WithBot ℕ∞) = ((2 * (n + 1) : ℕ) : WithBot ℕ∞) := by
  let A := nestedChartRing K D E
  let : Algebra.FormallySmooth K A := nestedChart_formallySmooth_of_compatible K hn D E hDE
  let : Algebra.Smooth K A := ⟨inferInstance, inferInstance⟩
  let : _root_.IsReduced A := isReduced_of_smooth K A
  let : Module.Projective A (KaehlerDifferential K A) := inferInstance
  let : Module.Flat A (KaehlerDifferential K A) := Module.Flat.of_projective
  let : Module.Finite A (KaehlerDifferential K A) := inferInstance
  obtain ⟨ix, hs, _⟩ := exists_ferrersWords_optionEquiv D E hDE
  rw [← rankAtStalk_kaehler_eq_coheight_of_minimal K A p hp,
    chartKaehler_rankAtStalk K D E hDE ix hs hn p]

end QtSelection.Geometry.MonomialChart.Atlas
