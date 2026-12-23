import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Spanning families for the Newton presentation of a plane quotient

The Newton recurrences give a generating family of the polynomial space.
If the out-of-diagram elements are killed, only the in-diagram elements are
needed to span the quotient.
-/

namespace QtSelection.Geometry.MonomialChart.Distraction

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- A Newton family spans the polynomial space if it contains one and its
two multiplication recurrences stay in the span. -/
theorem span_newton_eq_top (F : ℕ × ℕ → MvPolynomial (Fin 2) R) (a b : ℕ → R)
    (hOne : F (0, 0) = 1)
    (hX : ∀ i j, F (i, j) * X 0 = F (i, j + 1) + C (a j) * F (i, j))
    (hY : ∀ i j, F (i, j) * X 1 = F (i + 1, j) + C (b i) * F (i, j)) :
    Submodule.span R (Set.range F) = ⊤ := by
  let S := Submodule.span R (Set.range F)
  have hMem (c : ℕ × ℕ) : F c ∈ S := Submodule.subset_span (Set.mem_range_self c)
  have hMul (v : Fin 2) (p : MvPolynomial (Fin 2) R) (hp : p ∈ S) : p * X v ∈ S := by
    refine (Submodule.span_le (p := S.comap (LinearMap.mulRight R (X v)))).mpr ?_ hp
    rintro _ ⟨⟨i, j⟩, rfl⟩
    fin_cases v
    · change F (i, j) * X 0 ∈ S
      rw [hX, ← smul_eq_C_mul]
      exact S.add_mem (hMem (i, j + 1)) (S.smul_mem (a j) (hMem (i, j)))
    · change F (i, j) * X 1 ∈ S
      rw [hY, ← smul_eq_C_mul]
      exact S.add_mem (hMem (i + 1, j)) (S.smul_mem (b i) (hMem (i, j)))
  apply top_unique
  intro p _
  refine MvPolynomial.induction_on (motive := fun p ↦ p ∈ S) p ?_ ?_ ?_
  · intro c
    rw [C_eq_smul_one, ← hOne]
    exact S.smul_mem c (hMem (0, 0))
  · intro p q hp hq
    exact S.add_mem hp hq
  · intro p v hp
    exact hMul v p hp

/-- A quotient killing all generators outside a set is spanned by the
images of the generators in the set. -/
theorem span_quotient_newton_eq_top (F : ℕ × ℕ → MvPolynomial (Fin 2) R)
    (hSpan : Submodule.span R (Set.range F) = ⊤) (S : Set (ℕ × ℕ))
    (I : Ideal (MvPolynomial (Fin 2) R)) (hOut : ∀ c ∉ S, F c ∈ I) :
    Submodule.span R (Set.range (fun c : S ↦ Ideal.Quotient.mk I (F c.1))) = ⊤ := by
  let π := (Ideal.Quotient.mkₐ R I).toLinearMap
  have hMap : (Submodule.span R (Set.range F)).map π = ⊤ := by
    rw [hSpan, Submodule.map_top, LinearMap.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  apply top_unique
  rw [← hMap, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  by_cases hc : c ∈ S
  · exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
  · rw [show π (F c) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hOut c hc)]
    exact Submodule.zero_mem _

end QtSelection.Geometry.MonomialChart.Distraction
