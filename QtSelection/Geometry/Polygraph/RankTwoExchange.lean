import QtSelection.Geometry.Polygraph.RankTwoPolynomials

/-!
# Exchange of the original labels on the rank-two polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u v

variable (R : Type u) [CommRing R] {κ : Type v}

@[simp] theorem exchangeAssignment_apply_apply (f : κ → Fin 2) :
    exchangeAssignment (exchangeAssignment f) = f := by
  funext i
  exact exchangeLabel_apply_apply _

@[simp] theorem exchangeCoordinates_apply_apply (p : AmbientRing R (Fin 2) κ) :
    exchangeCoordinates R (exchangeCoordinates R p) = p := by
  have he : (exchangeVariables (κ := κ) : _ → _) ∘ exchangeVariables = id := by
    funext s
    rcases s with ⟨i, b⟩ | ⟨i, b⟩
    · simp [exchangeVariables]
    · rfl
  simp only [exchangeCoordinates, renameEquiv_apply, rename_rename, he, rename_id_apply]

/-- Exchanging original labels preserves the actual vanishing ideal. -/
theorem exchangeCoordinates_mem_relations (p : AmbientRing R (Fin 2) κ)
    (hp : p ∈ relations R (Fin 2) κ) : exchangeCoordinates R p ∈ relations R (Fin 2) κ := by
  apply Ideal.mem_iInf.mpr
  intro g
  change sectionEval R (Fin 2) κ g (exchangeCoordinates R p) = 0
  rw [sectionEval_exchangeCoordinates,
    show sectionEval R (Fin 2) κ (exchangeAssignment g) p = 0 from Ideal.mem_iInf.mp hp _, map_zero]

private def exchangePolygraphHom : CoordinateRing R (Fin 2) κ →ₐ[R] CoordinateRing R (Fin 2) κ :=
  Ideal.Quotient.liftₐ (relations R (Fin 2) κ)
    ((Ideal.Quotient.mkₐ R _).comp (exchangeCoordinates R).toAlgHom) fun p hp ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (exchangeCoordinates_mem_relations R p hp)

private theorem exchangePolygraphHom_self_comp :
    (exchangePolygraphHom R (κ := κ)).comp (exchangePolygraphHom R) = AlgHom.id R _ := by
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  change Ideal.Quotient.mk (relations R (Fin 2) κ) (exchangeCoordinates R (exchangeCoordinates R p)) = _
  rw [exchangeCoordinates_apply_apply]
  rfl

/-- The swap involution descends to the actual coordinate ring. -/
def exchangePolygraph : CoordinateRing R (Fin 2) κ ≃ₐ[R] CoordinateRing R (Fin 2) κ :=
  AlgEquiv.ofAlgHom (exchangePolygraphHom R) (exchangePolygraphHom R)
    (exchangePolygraphHom_self_comp R) (exchangePolygraphHom_self_comp R)

@[simp] theorem exchangePolygraph_mk (p : AmbientRing R (Fin 2) κ) :
    exchangePolygraph R (Ideal.Quotient.mk (relations R (Fin 2) κ) p) =
      Ideal.Quotient.mk _ (exchangeCoordinates R p) := rfl

@[simp] theorem exchangePolygraph_apply_apply (a : CoordinateRing R (Fin 2) κ) :
    exchangePolygraph R (exchangePolygraph R a) = a :=
  DFunLike.congr_fun (exchangePolygraphHom_self_comp R) a

end QtSelection.Geometry.Polygraph.RankTwo
