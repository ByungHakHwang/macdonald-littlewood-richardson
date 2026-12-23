import QtSelection.Geometry.Polygraph.BlockAlternating

/-!
# Polynomial factors from individual groups of added labels
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι β : Type*)

local notation "B" => OrderedRing R ι
local notation "P" => AmbientRing R ι (β × ι)
local notation "A" => CoordinateRing R ι (β × ι)

/-- The ambient variable of one point in a specified added group. -/
def intoAddedGroup (b : β) (v : ι × Bool) : (ι × Bool) ⊕ ((β × ι) × Bool) :=
  .inr ((b, v.1), v.2)

/-- Embed polynomials in the coordinates of the indicated group. -/
def blockCoordinates (b : β) : B →ₐ[R] A :=
  (Ideal.Quotient.mkₐ R (relations R ι (β × ι))).comp (rename (intoAddedGroup ι β b))

theorem restrict_blockCoordinates (b : β) (f : β × ι → ι) :
    (restrict R ι (β × ι) f).comp (blockCoordinates R ι β b) =
      rename (fun v : ι × Bool ↦ (f (b, v.1), v.2)) := by
  apply algHom_ext
  rintro ⟨i, s⟩
  change restrict R ι (β × ι) f (Ideal.Quotient.mk _ (rename (intoAddedGroup ι β b) (X (i, s)))) = _
  rw [rename_X, restrict_mk, intoAddedGroup, sectionEval_additional, rename_X]

theorem identityBlockRestriction_blockCoordinates (b : β) (p : B) :
    restrict R ι (β × ι) Prod.snd (blockCoordinates R ι β b p) = p := by
  have h := DFunLike.congr_fun (restrict_blockCoordinates R ι β b Prod.snd) p
  change restrict R ι (β × ι) Prod.snd (blockCoordinates R ι β b p) = _ at h
  rw [h]
  have he : (fun v : ι × Bool ↦ ((b, v.1).2, v.2)) = id := by
    funext ⟨i, a⟩
    rfl
  rw [he, rename_id_apply]

theorem relabelAdded_blockCoordinates (w : β → Equiv.Perm ι) (b : β) :
    (relabelAdded R ι (β × ι) (blockLabelMap ι β w)).comp (blockCoordinates R ι β b) =
      (blockCoordinates R ι β b).comp (rename (fun v : ι × Bool ↦ (w b v.1, v.2))) := by
  apply algHom_ext
  rintro ⟨i, s⟩
  change relabelAdded R ι (β × ι) (blockLabelMap ι β w)
    (Ideal.Quotient.mk _ (rename (intoAddedGroup ι β b) (X (i, s)))) =
      Ideal.Quotient.mk _ (rename (intoAddedGroup ι β b) (rename (fun v : ι × Bool ↦
        (w b v.1, v.2)) (X (i, s))))
  simp only [rename_X, relabelAdded_mk, intoAddedGroup, relabelAddedVariable, blockLabelMap]

variable [Fintype ι] [Fintype β]

/-- An ambient monomial factors into the original variables and one polynomial
in the coordinates of each added group. -/
theorem ambientMonomial_factor_blocks (e : ((ι × Bool) ⊕ ((β × ι) × Bool)) →₀ ℕ) (r : R) :
    Ideal.Quotient.mk (relations R ι (β × ι)) (monomial e r) =
      originalCoordinates R ι (β × ι) (C r * ∏ v : ι × Bool, (X v : B) ^ e (.inl v)) *
        ∏ b : β, blockCoordinates R ι β b (∏ v : ι × Bool, (X v : B) ^ e (intoAddedGroup ι β b v)) := by
  classical
  have hfull : e.prod (fun v n ↦ (X v : P) ^ n) = ∏ v, (X v : P) ^ e v := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) (fun v _ hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, pow_zero])
  have hgroup : (∏ v : (β × ι) × Bool, (X (.inr v) : P) ^ e (.inr v)) =
      ∏ b : β, ∏ v : ι × Bool, (X (intoAddedGroup ι β b v) : P) ^ e (intoAddedGroup ι β b v) := by
    calc
      _ = ∏ p : β × (ι × Bool), (X (intoAddedGroup ι β p.1 p.2) : P) ^
          e (intoAddedGroup ι β p.1 p.2) :=
        Fintype.prod_equiv (Equiv.prodAssoc β ι Bool) _ _ (by rintro ⟨⟨b, i⟩, s⟩; rfl)
      _ = _ := Fintype.prod_prod_type (fun p : β × (ι × Bool) ↦
        (X (intoAddedGroup ι β p.1 p.2) : P) ^ e (intoAddedGroup ι β p.1 p.2))
  rw [monomial_eq, hfull, Fintype.prod_sum_type, hgroup]
  simp only [originalCoordinates, blockCoordinates, AlgHom.comp_apply, map_mul, rename_C, map_prod,
    map_pow, rename_X, Ideal.Quotient.mkₐ_eq_mk, mul_assoc]

end QtSelection.Geometry.Polygraph
