module

public import QtSelection.Geometry.Polygraph.CoordinateRing

/-!
# Relabelling the added points of a polygraph
-/

@[expose] public noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "P" => AmbientRing R ι κ
local notation "A" => CoordinateRing R ι κ

/-- The original coordinates are fixed and each added pair is moved together. -/
def relabelAddedVariable (g : κ → κ) : ((ι × Bool) ⊕ (κ × Bool)) → ((ι × Bool) ⊕ (κ × Bool))
  | .inl v => .inl v
  | .inr (j, b) => .inr (g j, b)

theorem sectionEval_rename_relabelAddedVariable (f : κ → ι) (g : κ → κ) :
    (sectionEval R ι κ f).comp (rename (relabelAddedVariable ι κ g)) =
      sectionEval R ι κ (f ∘ g) := by
  apply MvPolynomial.algHom_ext
  rintro (v | ⟨j, b⟩) <;> simp [relabelAddedVariable]

/-- Relabelling descends to the actual polygraph ring because every assignment
after relabelling is still one of the sections. -/
def relabelAdded (g : κ → κ) : A →ₐ[R] A :=
  Ideal.Quotient.liftₐ (relations R ι κ)
    ((Ideal.Quotient.mkₐ R (relations R ι κ)).comp (rename (relabelAddedVariable ι κ g)))
    fun p hp ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_iInf.mpr
      intro f
      change sectionEval R ι κ f (rename (relabelAddedVariable ι κ g) p) = 0
      rw [show sectionEval R ι κ f (rename (relabelAddedVariable ι κ g) p) =
        sectionEval R ι κ (f ∘ g) p from
          DFunLike.congr_fun (sectionEval_rename_relabelAddedVariable R ι κ f g) p]
      exact Ideal.mem_iInf.mp hp (f ∘ g)

@[simp]
theorem relabelAdded_mk (g : κ → κ) (p : P) :
    relabelAdded R ι κ g (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (relations R ι κ) (rename (relabelAddedVariable ι κ g) p) := rfl

@[simp]
theorem restrict_relabelAdded (f : κ → ι) (g : κ → κ) (a : A) :
    restrict R ι κ f (relabelAdded R ι κ g a) = restrict R ι κ (f ∘ g) a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [relabelAdded_mk, restrict_mk, restrict_mk]
  exact DFunLike.congr_fun (sectionEval_rename_relabelAddedVariable R ι κ f g) p

@[simp]
theorem relabelAdded_originalCoordinates (g : κ → κ) (p : OrderedRing R ι) :
    relabelAdded R ι κ g (originalCoordinates R ι κ p) = originalCoordinates R ι κ p := by
  apply toSections_injective R ι κ
  funext f
  change restrict R ι κ f (relabelAdded R ι κ g (originalCoordinates R ι κ p)) =
    restrict R ι κ f (originalCoordinates R ι κ p)
  rw [restrict_relabelAdded]
  exact (DFunLike.congr_fun (restrict_originalCoordinates R ι κ (f ∘ g)) p).trans
    (DFunLike.congr_fun (restrict_originalCoordinates R ι κ f) p).symm

/-- Composition on labels agrees with composition on the polynomial quotient. -/
theorem relabelAdded_comp (g h : κ → κ) :
    (relabelAdded R ι κ g).comp (relabelAdded R ι κ h) = relabelAdded R ι κ (g ∘ h) := by
  ext a
  apply toSections_injective R ι κ
  funext f
  change restrict R ι κ f (relabelAdded R ι κ g (relabelAdded R ι κ h a)) =
    restrict R ι κ f (relabelAdded R ι κ (g ∘ h) a)
  rw [restrict_relabelAdded, restrict_relabelAdded, restrict_relabelAdded]
  rfl

end QtSelection.Geometry.Polygraph
