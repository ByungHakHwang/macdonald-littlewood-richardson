import QtSelection.LR.Horn.Spectra.SchubertFrameParameters
import QtSelection.LR.Horn.Spectra.PolynomialMapGenericFibers

/-!
# Polynomial parametrization of exact Schubert position data

A shared plane contributes the variables of its Schubert cell. Each
frame contributes the cell of the image plane and the entries outside
the forbidden rectangular block.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

private abbrev Sq (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R
private abbrev Plane (n : ℕ) := Submodule ℂ (Fin n → ℂ)
variable {n : ℕ}

/-- The coordinate index type for a shared plane and all its frames. -/
abbrev SchubertFrameVariable {ρ : Type*} (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :=
  SchubertFreeEntry S ⊕ (Σ j, SchubertFreeEntry (T j) ⊕ SchubertFrameEntry S (T j))

theorem card_schubertFrameVariable {ρ : Type*} [Fintype ρ]
    (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) :
    Fintype.card (SchubertFrameVariable S T) = (pi S).card +
      ∑ j, ((pi (T j)).card + (n*n - (T j)ᶜ.card*S.card)) := by
  classical
  simp only [SchubertFrameVariable, Fintype.card_sum, Fintype.card_sigma,
    card_schubertFreeEntry, card_schubertFrameEntry]

private def shearPolynomial {σ : Type*} (S : Finset (Fin n)) (v : SchubertFreeEntry S → σ) :
    Sq n (MvPolynomial σ ℂ) :=
  Matrix.of fun i j ↦ if hj : j ∈ S then
    if hi : i ∉ S then if hlt : i < j then MvPolynomial.X (v ⟨(i, ⟨j, hj⟩), hi, hlt⟩) else 0
    else 0 else 0

private theorem eval_shearPolynomial {σ : Type*} (S : Finset (Fin n)) (v : SchubertFreeEntry S → σ)
    (x : σ → ℂ) : (MvPolynomial.eval x).mapMatrix (shearPolynomial S v) = schubertCellShearPart S (x ∘ v) := by
  ext i j
  by_cases hj : j ∈ S
  · by_cases hi : i ∈ S
    · simp [shearPolynomial, schubertCellShearPart, hi, hj]
    · by_cases h : i < j
      · simp [shearPolynomial, schubertCellShearPart, schubertCellMatrix, hi, hj, h]
        rfl
      · simp [shearPolynomial, schubertCellShearPart, schubertCellMatrix, hi, hj, h]
  · simp [shearPolynomial, schubertCellShearPart, hj]

private def frameBlockPolynomial {σ : Type*} (S T : Finset (Fin n)) (v : SchubertFrameEntry S T → σ) :
    Sq n (MvPolynomial σ ℂ) :=
  Matrix.of fun i j ↦ if h : ¬ (i ∉ T ∧ j ∈ S) then MvPolynomial.X (v ⟨(i,j), h⟩) else 0

private theorem eval_frameBlockPolynomial {σ : Type*} (S T : Finset (Fin n)) (v : SchubertFrameEntry S T → σ)
    (x : σ → ℂ) : (MvPolynomial.eval x).mapMatrix (frameBlockPolynomial S T v) =
      schubertFrameBlockMatrix S T (x ∘ v) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, frameBlockPolynomial, schubertFrameBlockMatrix,
    Matrix.of_apply]
  by_cases h : ¬ (i ∉ T ∧ j ∈ S)
  · simp only [dite_eq_left h, MvPolynomial.eval_X]
    rfl
  · simp only [dite_eq_right h, map_zero]

private def schubertFrameParameterMatrix {ρ : Type*} (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (j : ρ) : Sq n (MvPolynomial (SchubertFrameVariable S T) ℂ) :=
  let vT : SchubertFreeEntry (T j) → SchubertFrameVariable S T := fun i ↦ Sum.inr ⟨j, Sum.inl i⟩
  let vF : SchubertFrameEntry S (T j) → SchubertFrameVariable S T := fun i ↦ Sum.inr ⟨j, Sum.inr i⟩
  (1 + shearPolynomial (T j) vT) * frameBlockPolynomial S (T j) vF * (1 - shearPolynomial S Sum.inl)

/-- The ordered entries of the frame tuple as polynomials of the cell
coordinates and the free rectangular-block entries. -/
def schubertFrameParameterPolynomial {ρ : Type*} (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (u : ρ × Fin n × Fin n) : MvPolynomial (SchubertFrameVariable S T) ℂ :=
  schubertFrameParameterMatrix S T u.1 u.2.1 u.2.2

theorem eval_parameterPolynomial {ρ : Type*} (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (x : SchubertFrameVariable S T → ℂ) (j : ρ) :
    Matrix.of (fun i k ↦ MvPolynomial.eval x (schubertFrameParameterPolynomial S T (j,i,k))) =
      schubertCellShear (T j) (fun i ↦ x (Sum.inr ⟨j, Sum.inl i⟩)) *
      schubertFrameBlockMatrix S (T j) (fun i ↦ x (Sum.inr ⟨j, Sum.inr i⟩)) *
      (1 - schubertCellShearPart S (x ∘ Sum.inl)) := by
  change (MvPolynomial.eval x).mapMatrix (schubertFrameParameterMatrix S T j) = _
  rw [schubertFrameParameterMatrix, map_mul, map_mul, map_add, map_sub, map_one, eval_shearPolynomial,
    eval_shearPolynomial, eval_frameBlockPolynomial]
  rfl

/-- The parameterized plane depends only on its shared cell variables. -/
def schubertParameterPlane {ρ : Type*} (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (x : SchubertFrameVariable S T → ℂ) : Plane n :=
  (schubertCellMatrix S (x ∘ Sum.inl)).mulVecLin.range

/-- Every frame tuple with the specified exact image positions is an
evaluation of the polynomial parameters of those cells. -/
theorem exists_schubertFramePolynomial_parameter {ρ : Type*}
    (S : Finset (Fin n)) (T : ρ → Finset (Fin n)) (F : ρ → Sq n ℂ) (W : Plane n)
    (hW : flagPosition W (coordinateHead n) = S)
    (hT : ∀ j, flagPosition (W.map (F j).mulVecLin) (coordinateHead n) = T j) :
    ∃ x : SchubertFrameVariable S T → ℂ, schubertParameterPlane S T x = W ∧
      ∀ u : ρ × Fin n × Fin n, MvPolynomial.eval x (schubertFrameParameterPolynomial S T u) = F u.1 u.2.1 u.2.2 := by
  let W' : CoordinateSchubertCell S := ⟨W, hW⟩
  let a := (coordinateSchubertCellEquiv S).symm W'
  have ha : (schubertCellMatrix S a).mulVecLin.range = W :=
    congrArg Subtype.val ((coordinateSchubertCellEquiv S).apply_symm_apply W')
  have hParams (j : ρ) : ∃ (b : SchubertFreeEntry (T j) → ℂ) (z : SchubertFrameEntry S (T j) → ℂ),
      F j = schubertCellShear (T j) b * schubertFrameBlockMatrix S (T j) z *
        (1 - schubertCellShearPart S a) := by
    obtain ⟨c, b, z, hc, _, hF⟩ := exists_schubertCellFrameParameters W'
      (⟨W.map (F j).mulVecLin, hT j⟩ : CoordinateSchubertCell (T j)) (F j) le_rfl
    have he : c = a := (coordinateSchubertCellEquiv S).injective (Subtype.ext (hc.trans ha.symm))
    exact ⟨b, z, he ▸ hF⟩
  choose b z hF using hParams
  let x : SchubertFrameVariable S T → ℂ := Sum.elim a (fun p ↦ Sum.elim (b p.1) (z p.1) p.2)
  refine ⟨x, ha, fun u ↦ ?_⟩
  have he := (eval_parameterPolynomial S T x u.1).trans (hF u.1).symm
  exact congrArg (fun M : Sq n ℂ ↦ M u.2.1 u.2.2) he

/-- A bound on the number of parameters gives generic finiteness of the
planes with these exact position data. -/
theorem exists_principal_open_finite_schubertPositionPlanes {ρ : Type*} [Fintype ρ]
    (S : Finset (Fin n)) (T : ρ → Finset (Fin n))
    (hDim : Fintype.card (SchubertFrameVariable S T) ≤ Fintype.card (ρ × Fin n × Fin n)) :
    ∃ f : MvPolynomial (ρ × Fin n × Fin n) ℂ, f ≠ 0 ∧
      ∀ y : ρ × Fin n × Fin n → ℂ, MvPolynomial.eval y f ≠ 0 →
        {W : Plane n | flagPosition W (coordinateHead n) = S ∧ ∀ j,
          flagPosition (W.map (Matrix.of fun i k ↦ y (j,i,k)).mulVecLin) (coordinateHead n) = T j}.Finite := by
  classical
  obtain ⟨f, hf, hFinite⟩ := exists_principal_open_finite_fibers_of_card_le
    (schubertFrameParameterPolynomial S T) hDim
  refine ⟨f, hf, fun y hy ↦ ((hFinite y hy).image (schubertParameterPlane S T)).subset ?_⟩
  rintro W ⟨hW, hT⟩
  obtain ⟨x, hx, hEq⟩ := exists_schubertFramePolynomial_parameter S T
    (fun j ↦ Matrix.of fun i k ↦ y (j,i,k)) W hW hT
  exact ⟨x, funext hEq, hx⟩

end QtSelection.LR.Horn
