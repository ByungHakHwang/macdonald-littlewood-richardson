import QtSelection.Geometry.Replication.Map

/-!
# Pullback of diagram ideals under horizontal stretching

The map sends a monomial outside the input diagram to a monomial outside
the stretched diagram. Conversely, any monomial outside the stretched
diagram is divisible by the image of a row generator of the input ideal.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable (k : Type*) [CommRing k] (N : ℕ) (μ : YoungDiagram)

/-- Extending the input diagram ideal by the horizontal power map gives the stretched ideal. -/
theorem horizontalMap_diagramIdeal :
    Ideal.map (horizontalMap k N).toRingHom (diagramIdeal k μ) =
      diagramIdeal k (stretch N μ) := by
  let f := horizontalMap k N
  have hmonomial (e : Exponent) (b : k) :
      f (monomial e b) = monomial (cellExponent (e 1, N * e 0)) b :=
    horizontalMap_monomial k N e b
  change Ideal.map f.toRingHom (diagramIdeal k μ) = diagramIdeal k (stretch N μ)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    apply Ideal.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    change f (monomial e (1 : k)) ∈ diagramIdeal k (stretch N μ)
    rw [hmonomial]
    apply monomial_mem_planeMonomialIdeal
    change (cellExponent (e 1, N * e 0) 1, cellExponent (e 1, N * e 0) 0) ∉ stretch N μ
    rw [cellExponent_one, cellExponent_zero]
    intro hs
    have hμ : μ.rowLen (e 1) ≤ e 0 := by
      apply Nat.le_of_not_gt
      intro h
      exact he (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hst := YoungDiagram.mem_iff_lt_rowLen.mp hs
    rw [rowLen_stretch] at hst
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left N hμ)) hst
  · apply Ideal.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    have hs : N * μ.rowLen (e 1) ≤ e 0 := by
      apply Nat.le_of_not_gt
      intro h
      exact he (YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa only [rowLen_stretch] using h))
    let d := cellExponent (e 1, μ.rowLen (e 1))
    let d' := cellExponent (e 1, N * μ.rowLen (e 1))
    have hd : monomial d (1 : k) ∈ diagramIdeal k μ := by
      apply monomial_mem_planeMonomialIdeal
      change (d 1, d 0) ∉ μ
      simp only [d, cellExponent_one, cellExponent_zero]
      exact fun h => (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp h)
    have hle : d' ≤ e := by
      intro i
      fin_cases i
      · change d' (0 : Fin 2) ≤ e 0
        simpa only [d', cellExponent_zero] using hs
      · change d' (1 : Fin 2) ≤ e 1
        simp [d']
    let J := Ideal.map f.toRingHom (diagramIdeal k μ)
    have hm : monomial d' (1 : k) ∈ J := by
      have hin : f (monomial d (1 : k)) ∈ J := Ideal.mem_map_of_mem f.toRingHom hd
      simpa only [hmonomial, d, d', cellExponent_one, cellExponent_zero] using hin
    have hfac : monomial d' (1 : k) * monomial (e - d') (1 : k) = monomial e 1 := by
      rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
    have hprod := J.mul_mem_right (monomial (e - d') (1 : k)) hm
    rw [hfac] at hprod
    exact hprod

theorem horizontalMap_mem_diagramIdeal {p : Plane k} (hp : p ∈ diagramIdeal k μ) :
    horizontalMap k N p ∈ diagramIdeal k (stretch N μ) := by
  rw [← horizontalMap_diagramIdeal]
  exact Ideal.mem_map_of_mem (horizontalMap k N).toRingHom hp

/-- The horizontal power map on standard monomial quotients. -/
def horizontalQuotientMap :
    (Plane k ⧸ diagramIdeal k μ) →ₐ[k] (Plane k ⧸ diagramIdeal k (stretch N μ)) :=
  Ideal.Quotient.liftₐ (diagramIdeal k μ)
    ((Ideal.Quotient.mkₐ k (diagramIdeal k (stretch N μ))).comp (horizontalMap k N))
    fun _ hp => Ideal.Quotient.eq_zero_iff_mem.mpr (horizontalMap_mem_diagramIdeal k N μ hp)

@[simp] theorem horizontalQuotientMap_mk (p : Plane k) :
    horizontalQuotientMap k N μ (Ideal.Quotient.mk (diagramIdeal k μ) p) =
      Ideal.Quotient.mk (diagramIdeal k (stretch N μ)) (horizontalMap k N p) :=
  rfl

theorem horizontalQuotientMap_monomial (e : Exponent) (c : k) :
    horizontalQuotientMap k N μ (Ideal.Quotient.mk (diagramIdeal k μ) (monomial e c)) =
      Ideal.Quotient.mk (diagramIdeal k (stretch N μ))
        (monomial (cellExponent (e 1, N * e 0)) c) := by
  rw [horizontalQuotientMap_mk, horizontalMap_monomial]

end QtSelection.Geometry.Replication
