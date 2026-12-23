module

public import QtSelection.Geometry.Polygraph.CoordinateRing

/-!
# Fixing the assigned original labels on a group of added points

After fixing the labels of the left group, its coordinates can be
eliminated. The remaining labels still form the full polygraph.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ₀ κ₁ : Type*)

local notation "P" => AmbientRing R ι (κ₀ ⊕ κ₁)
local notation "Q" => AmbientRing R ι κ₁
local notation "A" => CoordinateRing R ι (κ₀ ⊕ κ₁)
local notation "B" => CoordinateRing R ι κ₁

/-- A retained variable has the same label in the right group. -/
def retainedAddedVariable : (ι × Bool) ⊕ (κ₁ × Bool) → (ι × Bool) ⊕ ((κ₀ ⊕ κ₁) × Bool)
  | .inl x => .inl x
  | .inr (j, b) => .inr (.inr j, b)

/-- A fixed added variable is replaced by its prescribed original variable. -/
def fixedAddedSubstitution (h : κ₀ → ι) :
    (ι × Bool) ⊕ ((κ₀ ⊕ κ₁) × Bool) → (ι × Bool) ⊕ (κ₁ × Bool)
  | .inl x => .inl x
  | .inr (.inl j, b) => .inl (h j, b)
  | .inr (.inr j, b) => .inr (j, b)

private theorem sectionEval_rename_retainedAddedVariable (f : κ₀ ⊕ κ₁ → ι) :
    (sectionEval R ι (κ₀ ⊕ κ₁) f).comp (rename (retainedAddedVariable ι κ₀ κ₁)) =
      sectionEval R ι κ₁ (f ∘ Sum.inr) := by
  apply algHom_ext
  rintro (v | ⟨j, b⟩)
  · simp [retainedAddedVariable]
  · simp [retainedAddedVariable]

private theorem sectionEval_rename_fixedAddedSubstitution (h : κ₀ → ι) (f : κ₁ → ι) :
    (sectionEval R ι κ₁ f).comp (rename (fixedAddedSubstitution ι κ₀ κ₁ h)) =
      sectionEval R ι (κ₀ ⊕ κ₁) (Sum.elim h f) := by
  apply algHom_ext
  rintro (v | ⟨j | j, b⟩)
  · simp [fixedAddedSubstitution]
  · simp [fixedAddedSubstitution]
  · simp [fixedAddedSubstitution]

/-- Regard the functions on the remaining labels as functions on all the labels. -/
def retainAddedLabels : B →ₐ[R] A :=
  Ideal.Quotient.liftₐ (relations R ι κ₁)
    ((Ideal.Quotient.mkₐ R (relations R ι (κ₀ ⊕ κ₁))).comp (rename (retainedAddedVariable ι κ₀ κ₁)))
    fun p hp ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_iInf.mpr
      intro f
      change sectionEval R ι (κ₀ ⊕ κ₁) f (rename (retainedAddedVariable ι κ₀ κ₁) p) = 0
      rw [show sectionEval R ι (κ₀ ⊕ κ₁) f (rename (retainedAddedVariable ι κ₀ κ₁) p) =
        sectionEval R ι κ₁ (f ∘ Sum.inr) p from
          DFunLike.congr_fun (sectionEval_rename_retainedAddedVariable R ι κ₀ κ₁ f) p]
      exact Ideal.mem_iInf.mp hp (f ∘ Sum.inr)

/-- Set the coordinates of the fixed added labels equal to the designated original labels. -/
def fixAddedLabels (h : κ₀ → ι) : A →ₐ[R] B :=
  Ideal.Quotient.liftₐ (relations R ι (κ₀ ⊕ κ₁))
    ((Ideal.Quotient.mkₐ R (relations R ι κ₁)).comp (rename (fixedAddedSubstitution ι κ₀ κ₁ h)))
    fun p hp ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_iInf.mpr
      intro f
      change sectionEval R ι κ₁ f (rename (fixedAddedSubstitution ι κ₀ κ₁ h) p) = 0
      rw [show sectionEval R ι κ₁ f (rename (fixedAddedSubstitution ι κ₀ κ₁ h) p) =
        sectionEval R ι (κ₀ ⊕ κ₁) (Sum.elim h f) p from
          DFunLike.congr_fun (sectionEval_rename_fixedAddedSubstitution R ι κ₀ κ₁ h f) p]
      exact Ideal.mem_iInf.mp hp (Sum.elim h f)

@[simp]
theorem fixAddedLabels_mk (h : κ₀ → ι) (p : P) :
    fixAddedLabels R ι κ₀ κ₁ h (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (relations R ι κ₁) (rename (fixedAddedSubstitution ι κ₀ κ₁ h) p) := rfl

@[simp]
theorem retainAddedLabels_mk (p : Q) :
    retainAddedLabels R ι κ₀ κ₁ (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk (relations R ι (κ₀ ⊕ κ₁)) (rename (retainedAddedVariable ι κ₀ κ₁) p) := rfl

theorem fixAddedLabels_leftInverse (h : κ₀ → ι) :
    Function.LeftInverse (fixAddedLabels R ι κ₀ κ₁ h) (retainAddedLabels R ι κ₀ κ₁) := by
  intro q
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [retainAddedLabels_mk, fixAddedLabels_mk, rename_rename]
  have he : fixedAddedSubstitution ι κ₀ κ₁ h ∘ retainedAddedVariable ι κ₀ κ₁ = id := by
    funext v
    rcases v with v | ⟨j, b⟩ <;> rfl
  rw [he, rename_id_apply]

/-- The two linear coordinate equations for each fixed added label. -/
def fixedAddedLabelDifference (h : κ₀ → ι) (v : κ₀ × Bool) : A :=
  Ideal.Quotient.mk (relations R ι (κ₀ ⊕ κ₁)) (X (.inr (.inl v.1, v.2))) -
    Ideal.Quotient.mk (relations R ι (κ₀ ⊕ κ₁)) (X (.inl (h v.1, v.2)))

/-- Fixing assignments imposes the coordinate differences as a scheme ideal. -/
def fixedAddedLabelIdeal (h : κ₀ → ι) : Ideal A :=
  Ideal.span (Set.range (fixedAddedLabelDifference R ι κ₀ κ₁ h))

local notation "J" => fixedAddedLabelIdeal R ι κ₀ κ₁

private theorem fixAddedLabels_quotient_retain (h : κ₀ → ι) (a : A) :
    Ideal.Quotient.mk (J h) (retainAddedLabels R ι κ₀ κ₁ (fixAddedLabels R ι κ₀ κ₁ h a)) =
      Ideal.Quotient.mk (J h) a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [fixAddedLabels_mk, retainAddedLabels_mk]
  let q := (Ideal.Quotient.mkₐ R (J h)).comp (Ideal.Quotient.mkₐ R (relations R ι (κ₀ ⊕ κ₁)))
  have he : ((q.comp (rename (retainedAddedVariable ι κ₀ κ₁))).comp
      (rename (fixedAddedSubstitution ι κ₀ κ₁ h))) = q := by
    apply algHom_ext
    rintro (v | ⟨j | j, b⟩)
    · simp [retainedAddedVariable, fixedAddedSubstitution]
    · simp only [AlgHom.comp_apply, rename_X, retainedAddedVariable, fixedAddedSubstitution, q]
      symm
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨(j, b), rfl⟩)
    · simp [retainedAddedVariable, fixedAddedSubstitution]
  exact DFunLike.congr_fun he p

/-- The actual kernel of eliminating fixed labels is generated by their coordinate differences. -/
theorem fixAddedLabels_ker (h : κ₀ → ι) :
    RingHom.ker (fixAddedLabels R ι κ₀ κ₁ h).toRingHom = J h := by
  apply le_antisymm
  · intro a ha
    have hz : fixAddedLabels R ι κ₀ κ₁ h a = 0 := ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← fixAddedLabels_quotient_retain R ι κ₀ κ₁ h a, hz, map_zero, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨j, b⟩, rfl⟩
    change fixAddedLabels R ι κ₀ κ₁ h (fixedAddedLabelDifference R ι κ₀ κ₁ h (j, b)) = 0
    simp [fixedAddedLabelDifference, fixedAddedSubstitution]

end QtSelection.Geometry.Polygraph
