import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.VerticalZeroAffineChart
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedFlatDepth
import QtSelection.Geometry.Punctual.AffineAltitude
import QtSelection.Algebra.RegularGeneratorsAtPrime

/-!
# Regular vertical equations on the ordered nested scheme under flatness
-/

noncomputable section

open AlgebraicGeometry CategoryTheory RingTheory.Sequence

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

/-- A quotient dimension bound and a lower bound on the dimension of
each irreducible component give a lower bound on the ideal's height. -/
theorem le_idealHeight_of_component_dim {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (J : Ideal A) (r s : ℕ)
    (hA : ∀ p ∈ minimalPrimes A, ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ p))
    (hJ : ringKrullDim (A ⧸ J) ≤ (s : WithBot ℕ∞)) :
    (r : ℕ∞) ≤ J.height := by
  rw [J.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun p hp ↦ ?_
  have : p.IsPrime := hp.isPrime
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  have : q.IsPrime := hq.isPrime
  let B := A ⧸ q
  let d := Ideal.Quotient.mk q
  let p' := p.map d
  have : p'.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  let e := (Ideal.Quotient.mk p').comp d
  have he : Function.Surjective e :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hKer : J ≤ RingHom.ker e := by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem d (hp.le hx))
  let f := Ideal.Quotient.lift J e hKer
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨a, rfl⟩ := he b
    exact ⟨Ideal.Quotient.mk J a, rfl⟩
  have hDim : ringKrullDim (B ⧸ p') ≤ (s : WithBot ℕ∞) :=
    (ringKrullDim_le_of_surjective f hf).trans hJ
  have hHeight := Punctual.nat_le_height_of_ringKrullDim_quotient_le K B p' r s (hA q hq) hDim
  refine hHeight.trans ?_
  have hIncl := Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap d)
    (RingHom.strictMono_comap_of_surjective (f := d) Ideal.Quotient.mk_surjective) ⟨p', inferInstance⟩
  have hP : PrimeSpectrum.comap d (⟨p', inferInstance⟩ : PrimeSpectrum B) = ⟨p, inferInstance⟩ := by
    ext : 1
    change (p.map d).comap d = p
    rw [Ideal.comap_map_of_surjective d Ideal.Quotient.mk_surjective p, ← RingHom.ker_eq_comap_bot,
      show RingHom.ker d = q from Ideal.mk_ker, sup_eq_left.mpr hqp]
  rw [hP] at hIncl
  exact (PrimeSpectrum.height_eq_orderHeight (⟨p', inferInstance⟩ : PrimeSpectrum B)).trans_le
    (hIncl.trans_eq (PrimeSpectrum.height_eq_orderHeight (⟨p, inferInstance⟩ : PrimeSpectrum A)).symm)


variable (K : Type u) [Field K] [Algebra ℚ K] (k : ℕ)
variable {A : Type u} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
variable (c : Spec (CommRingCat.of A) ⟶ orderedNestedFirstScheme K k) [IsOpenImmersion c]

/-- On an affine chart of the actual ordered nested scheme, the vertical
equations are a regular sequence at primes of their common zero locus if
the ordered projection is flat, the components have the expected
dimension, and the global vertical-zero locus has the stated bound. -/
theorem orderedNestedChartVerticalEquation_isRegular_atPrime_of_flat
    [Flat (orderedNestedFirstToNested K k)]
    (hComponent : ∀ q ∈ minimalPrimes A, ((2 * (k + 2) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q))
    (hDim : topologicalKrullDim (orderedNestedVerticalZero K k) ≤ ((k + 2 : ℕ) : WithBot ℕ∞))
    (p : Ideal A) [p.IsPrime] (hp : orderedNestedChartVerticalIdeal K k c ≤ p) :
    IsRegular (Localization.AtPrime p) ((List.ofFn (orderedNestedChartVerticalEquation K k c)).map
      (algebraMap A (Localization.AtPrime p))) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : Infinite K := Infinite.of_injective (fun j : ℕ ↦ (j : K)) Nat.cast_injective
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  apply QtSelection.Algebra.isRegular_atPrime_of_length_le_height_of_localDepth_eq_krullDim
    (K := K) (List.ofFn (orderedNestedChartVerticalEquation K k c)) p
  · rwa [← orderedNestedChartVerticalIdeal_eq_ofList]
  · rw [List.length_ofFn, ← orderedNestedChartVerticalIdeal_eq_ofList]
    apply le_idealHeight_of_component_dim (K := K) _ (k + 2) (k + 2)
    · simpa only [two_mul] using hComponent
    · exact orderedNestedChartVerticalIdeal_quotient_dim_le K k c hDim
  · intro q _
    exact atPrime_depth_eq_ringKrullDim_of_openAffine c q
      (orderedNestedFirst_stalk_depth_eq_krullDim_of_flat K k (c ⟨q, inferInstance⟩))

end QtSelection.Geometry.MonomialChart.Atlas
