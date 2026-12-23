import QtSelection.Geometry.Polygraph.Arrangements

/-!
# Simultaneous translation of the horizontal coordinates

Subtracting one selected horizontal coordinate commutes with restriction to
each assignment section. Modulo the selected coordinate this operation is
the identity.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι κ : Type*)

local notation "P" => AmbientRing R ι κ
local notation "B" => OrderedRing R ι

/-- The ambient horizontal coordinate of an original or additional label. -/
def horizontalVariable (c : ι ⊕ κ) : P :=
  X (c.elim (fun i ↦ .inl (i, false)) (fun j ↦ .inr (j, false)))

/-- The original horizontal label read by a selected coordinate on an assignment section. -/
def sectionHorizontalLabel (f : κ → ι) (c : ι ⊕ κ) : ι := c.elim id f

@[simp]
theorem sectionEval_horizontalVariable (f : κ → ι) (c : ι ⊕ κ) :
    sectionEval R ι κ f (horizontalVariable R ι κ c) = X (sectionHorizontalLabel ι κ f c, false) := by
  cases c <;> simp [horizontalVariable, sectionHorizontalLabel]

/-- Subtract the chosen coordinate from every horizontal variable in the ambient plane lists. -/
def ambientHorizontalTranslation (c : ι ⊕ κ) : P →ₐ[R] P :=
  aeval fun v : (ι × Bool) ⊕ (κ × Bool) ↦
    if v.elim Prod.snd Prod.snd then X v else X v - horizontalVariable R ι κ c

/-- Subtract one chosen horizontal variable from all the original horizontal variables. -/
def orderedHorizontalTranslation (i : ι) : B →ₐ[R] B :=
  aeval fun v : ι × Bool ↦ if v.2 then X v else X v - X (i, false)

@[simp]
theorem orderedHorizontalTranslation_horizontal (i j : ι) :
    orderedHorizontalTranslation R ι i (X (j, false)) = X (j, false) - X (i, false) := by
  simp [orderedHorizontalTranslation]

@[simp]
theorem orderedHorizontalTranslation_vertical (i j : ι) :
    orderedHorizontalTranslation R ι i (X (j, true)) = X (j, true) := by
  simp [orderedHorizontalTranslation]

/-- Translation of the ambient lists is compatible with all assignment restrictions. -/
theorem sectionEval_comp_ambientHorizontalTranslation (f : κ → ι) (c : ι ⊕ κ) :
    (sectionEval R ι κ f).comp (ambientHorizontalTranslation R ι κ c) =
      (orderedHorizontalTranslation R ι (sectionHorizontalLabel ι κ f c)).comp
        (sectionEval R ι κ f) := by
  apply MvPolynomial.algHom_ext
  rintro (⟨i, b⟩ | ⟨j, b⟩) <;> cases b <;> simp [ambientHorizontalTranslation]

theorem sectionEval_ambientHorizontalTranslation (f : κ → ι) (c : ι ⊕ κ) (p : P) :
    sectionEval R ι κ f (ambientHorizontalTranslation R ι κ c p) =
      orderedHorizontalTranslation R ι (sectionHorizontalLabel ι κ f c) (sectionEval R ι κ f p) :=
  DFunLike.congr_fun (sectionEval_comp_ambientHorizontalTranslation R ι κ f c) p

/-- In a quotient killing the chosen variable, simultaneous translation acts as the identity. -/
theorem quotient_comp_ambientHorizontalTranslation (c : ι ⊕ κ) (I : Ideal P)
    (hc : horizontalVariable R ι κ c ∈ I) :
    (Ideal.Quotient.mkₐ R I).comp (ambientHorizontalTranslation R ι κ c) = Ideal.Quotient.mkₐ R I := by
  have hz : Ideal.Quotient.mk I (horizontalVariable R ι κ c) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hc
  apply MvPolynomial.algHom_ext
  rintro (⟨i, b⟩ | ⟨j, b⟩) <;> cases b <;> simp [ambientHorizontalTranslation, hz]

/-- The original translation depends only on the polynomial with the chosen variable erased. -/
theorem orderedHorizontalTranslation_comp_erase [DecidableEq ι] (i : ι) :
    (orderedHorizontalTranslation R ι i).comp (eraseHorizontal R ι {i}) =
      orderedHorizontalTranslation R ι i := by
  apply MvPolynomial.algHom_ext
  rintro ⟨j, b⟩
  cases b
  · by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  · simp

end QtSelection.Geometry.Polygraph
