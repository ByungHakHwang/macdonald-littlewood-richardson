import QtSelection.Geometry.AffineFamily
import QtSelection.Geometry.MonomialChart.Representable.Naturality

/-!
# Universal finite flat families on monomial charts
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart

open QuadraticChart (PlaneVar)

variable {ι R : Type*} [Fintype ι] [CommRing R] {exponents : ι → ℕ × ℕ} {n : ℕ}

/-- A chart ideal defines an embedded finite projective family with the rank
of its prescribed monomial basis. -/
def ChartIdeal.toAffineFamily (I : ChartIdeal R exponents) (hCard : Fintype.card ι = n) :
    AffineFamily PlaneVar R n := by
  let B := Classical.choose I.property
  let _ := Module.Free.of_basis B
  let _ := Module.Finite.of_basis B
  refine ⟨I.val, inferInstance, inferInstance, fun p ↦ ?_⟩
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨p⟩
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_card_basis B).trans hCard

@[simp] theorem ChartIdeal.toAffineFamily_ideal (I : ChartIdeal R exponents)
    (hCard : Fintype.card ι = n) : (I.toAffineFamily hCard).ideal = I.val := rfl

namespace Representable

instance [Finite ι] : Finite (Variable ι) := by
  let f : (ι × ι) ⊕ ((ι × ι) ⊕ ι) → Variable ι :=
    Sum.elim (fun p ↦ .x p.1 p.2) (Sum.elim (fun p ↦ .y p.1 p.2) Variable.vector)
  exact Finite.of_surjective f (fun
    | .x i j => ⟨.inl (i, j), rfl⟩
    | .y i j => ⟨.inr (.inl (i, j)), rfl⟩
    | .vector i => ⟨.inr (.inr i), rfl⟩)

variable {S T : Type*} [DecidableEq ι] [CommRing S] [CommRing T] [Algebra S R] [Algebra S T]

/-- The family classified by a homomorphism from the chart's coordinate ring. -/
def chartAffineFamily (f : CoordinateRing S exponents →ₐ[S] R)
    (hCard : Fintype.card ι = n) : AffineFamily PlaneVar R n :=
  (homEquivChartIdeal f).toAffineFamily hCard

theorem chartAffineFamily_comp (g : R →ₐ[S] T)
    (f : CoordinateRing S exponents →ₐ[S] R) (hCard : Fintype.card ι = n)
    {i : ι} (hi : exponents i = (0, 0)) :
    chartAffineFamily (g.comp f) hCard = (chartAffineFamily f hCard).baseChange g.toRingHom := by
  apply AffineFamily.ext
  exact homEquivChartIdeal_comp g f hi

/-- The universal embedded family on the chart itself. -/
def universalAffineFamily (S : Type*) [CommRing S] (exponents : ι → ℕ × ℕ)
    (hCard : Fintype.card ι = n) : AffineFamily PlaneVar (CoordinateRing S exponents) n :=
  chartAffineFamily (AlgHom.id S _) hCard

theorem chartAffineFamily_eq_baseChange (f : CoordinateRing S exponents →ₐ[S] R)
    (hCard : Fintype.card ι = n) {i : ι} (hi : exponents i = (0, 0)) :
    chartAffineFamily f hCard =
      (universalAffineFamily S exponents hCard).baseChange f.toRingHom := by
  simpa only [AlgHom.comp_id, universalAffineFamily] using
    chartAffineFamily_comp f (AlgHom.id S _) hCard hi

end Representable

end QtSelection.Geometry.MonomialChart
