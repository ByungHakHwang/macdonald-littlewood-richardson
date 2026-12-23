import QtSelection.Geometry.Polygraph.GradedProduct
import QtSelection.Geometry.Polygraph.RankTwoOriginSpan

/-!
# The canonical rank-two polynomials span over the vertical coefficients
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (R : Type u) [CommRing R] {l : ℕ}

local notation "P" => AmbientRing R (Fin 2) (Fin l)
local notation "A" => CoordinateRing R (Fin 2) (Fin l)
local notation "S" => ZeroVerticalQuotient R l
local notation "V" => VerticalRing R (Fin 2)
local notation "q" => Ideal.Quotient.mk (relations R (Fin 2) (Fin l))
local notation "D" => verticalZeroIdeal R (Fin 2) (Fin l)
local notation "ω" => ambientAxisWeight (Fin 2) (Fin l) verticalDegreeWeight
local notation "π" => verticalComponent R (Fin 2) (Fin l)

private theorem weight_preserves_second (d : ((Fin 2 × Bool) ⊕ (Fin l × Bool)) →₀ ℕ) :
    (Finsupp.weight bidegreeWeight d).2 = Finsupp.weight ω d := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, Prod.snd_sum]
  apply Finset.sum_congr rfl
  rintro (⟨i, b⟩ | ⟨i, b⟩) _ <;> cases b <;> rfl

/-- The vertical degree of the canonical ambient polynomial. -/
theorem basisPolynomial_verticalDegree (f : Fin l → Fin 2) (e₁ e₂ : ℕ) :
    (basisPolynomial R f e₁ e₂).IsWeightedHomogeneous ω (basisVerticalDegree f e₁ e₂) := by
  intro d hd
  rw [← weight_preserves_second]
  exact congrArg Prod.snd (basisPolynomial_bidegree R f e₁ e₂ hd)

private theorem verticalZeroIdeal_eq_map :
    D = (Ideal.span ({y R (Fin l) 0, y R (Fin l) 1} : Set P)).map q := by
  rw [verticalZeroIdeal, Ideal.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨y R (Fin l) i, ?_, rfl⟩
    fin_cases i <;> simp
  · rintro ⟨p, hp, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem verticalZeroIdeal_comap : (D).comap q = zeroVerticalIdeal R l := by
  rw [verticalZeroIdeal_eq_map, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, zeroVerticalIdeal, sup_comm]

private def zeroVerticalToOrigin : S →ₐ[R] (A ⧸ D) :=
  Ideal.Quotient.liftₐ (zeroVerticalIdeal R l)
    ((Ideal.Quotient.mkₐ R D).comp (Ideal.Quotient.mkₐ R (relations R (Fin 2) (Fin l)))) fun p hp ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change p ∈ (D).comap q
      rw [verticalZeroIdeal_comap]
      exact hp

private theorem zeroVerticalToOrigin_surjective : Function.Surjective (zeroVerticalToOrigin (l := l) R) := by
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨zeroVerticalQuotientMap R p, rfl⟩

/-- At the vertical origin, the canonical elements span the literal quotient of the polygraph. -/
theorem basisFamily_span_verticalOrigin_eq_top :
    Submodule.span R (Set.range fun i : BasisIndex l ↦ Ideal.Quotient.mk D (basisFamily R i)) = ⊤ := by
  let f := zeroVerticalToOrigin (l := l) R
  have hMap : Submodule.map f.toLinearMap (basisOriginSpan R l) =
      Submodule.span R (Set.range fun i : BasisIndex l ↦ Ideal.Quotient.mk D (basisFamily R i)) := by
    rw [basisOriginSpan, Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, rfl⟩
  rw [← hMap, basisOriginSpan_eq_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (zeroVerticalToOrigin_surjective R)

/-- The vertical component of the canonical element in its own degree is itself. -/
theorem basisFamily_verticalComponent (t : BasisIndex l) :
    π (basisVerticalDegree t.1 t.2.1 t.2.2) (basisFamily R t) = basisFamily R t := by
  rw [basisFamily, basisElement, coordinateRingHomogeneousComponent_mk,
    (basisPolynomial_verticalDegree R t.1 t.2.1 t.2.2).weightedHomogeneousComponent_same]

/-- Haiman's complete rank-two family spans the actual coordinate ring over the vertical polynomials. -/
theorem basisFamily_span_eq_top :
    Submodule.span V (Set.range (basisFamily (l := l) R)) = ⊤ :=
  verticalSpan_eq_top_of_spans_origin R (Fin 2) (Fin l) (basisFamily R)
    (fun t ↦ basisVerticalDegree t.1 t.2.1 t.2.2) (basisFamily_verticalComponent R)
    (basisFamily_span_verticalOrigin_eq_top R)

end QtSelection.Geometry.Polygraph.RankTwo
