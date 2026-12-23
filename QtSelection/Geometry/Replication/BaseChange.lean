import QtSelection.Geometry.Replication.Ideal

/-!
# Naturality of horizontal replication

The horizontal power map commutes with a change of coefficient ring.
Diagram ideals and the induced maps of their quotients are compatible
with the same change of coefficients.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable {k L : Type*} [CommRing k] [CommRing L]

/-- Changing the coefficient ring extends a diagram ideal to the ideal for
the same diagram over the new ring. -/
theorem coefficientMap_diagramIdeal (f : k →+* L) (μ : YoungDiagram) :
    (diagramIdeal k μ).map (MvPolynomial.map f) = diagramIdeal L μ := by
  unfold diagramIdeal planeMonomialIdeal
  rw [Ideal.map_span, Set.image_image]
  congr 1
  apply Set.image_congr
  intro e _
  simp

/-- Taking a horizontal power of the variable commutes with changing coefficients. -/
theorem horizontalMap_natural (f : k →+* L) (N : ℕ) :
    (MvPolynomial.map f).comp (horizontalMap k N).toRingHom =
      (horizontalMap L N).toRingHom.comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.map f (horizontalMap k N (C c)) =
      horizontalMap L N (MvPolynomial.map f (C c))
    simp
  · intro i
    fin_cases i
    · change MvPolynomial.map f (horizontalMap k N (X (0 : Fin 2))) =
        horizontalMap L N (MvPolynomial.map f (X (0 : Fin 2)))
      simp
    · change MvPolynomial.map f (horizontalMap k N (X (1 : Fin 2))) =
        horizontalMap L N (MvPolynomial.map f (X (1 : Fin 2)))
      simp

/-- Extending an arbitrary ideal by the horizontal power map commutes with
extension along a change of coefficients. -/
theorem horizontalMap_extendIdeal_natural (f : k →+* L) (N : ℕ) (I : Ideal (Plane k)) :
    (I.map (horizontalMap k N).toRingHom).map (MvPolynomial.map f) =
      (I.map (MvPolynomial.map f)).map (horizontalMap L N).toRingHom := by
  rw [Ideal.map_map, Ideal.map_map, horizontalMap_natural]

/-- The change of coefficients on the quotient of the plane by a diagram ideal. -/
def diagramQuotientCoefficientMap (f : k →+* L) (μ : YoungDiagram) :
    (Plane k ⧸ diagramIdeal k μ) →+* (Plane L ⧸ diagramIdeal L μ) :=
  Ideal.Quotient.lift (diagramIdeal k μ)
    ((Ideal.Quotient.mk (diagramIdeal L μ)).comp (MvPolynomial.map f)) fun p hp => by
      change Ideal.Quotient.mk (diagramIdeal L μ) (MvPolynomial.map f p) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← coefficientMap_diagramIdeal f μ]
      exact Ideal.mem_map_of_mem (MvPolynomial.map f) hp

@[simp] theorem diagramQuotientCoefficientMap_mk (f : k →+* L) (μ : YoungDiagram)
    (p : Plane k) :
    diagramQuotientCoefficientMap f μ (Ideal.Quotient.mk (diagramIdeal k μ) p) =
      Ideal.Quotient.mk (diagramIdeal L μ) (MvPolynomial.map f p) :=
  rfl

end QtSelection.Geometry.Replication
