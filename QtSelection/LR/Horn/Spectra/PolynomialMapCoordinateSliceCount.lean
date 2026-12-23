import QtSelection.LR.Horn.Spectra.PolynomialMapFiberCardinality

/-!
# Generic counts with prescribed zero coordinates

Putting selected source coordinates equal to zero gives a polynomial
map in the remaining coordinates. Its finite generic count agrees
with that of the original fibre subject to those zero equations.
-/

noncomputable section

namespace QtSelection.LR.Horn

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]

private abbrev Remainder (A : Finset σ) := {i : σ // i ∉ A}

private def extendCoordinateSlice (A : Finset σ) (u : Remainder A → ℂ) (i : σ) : ℂ :=
  if h : i ∈ A then 0 else u ⟨i,h⟩

private def deleteCoordinates (A : Finset σ) (P : MvPolynomial σ ℂ) : MvPolynomial (Remainder A) ℂ :=
  MvPolynomial.aeval (fun i ↦ if h : i ∈ A then 0 else MvPolynomial.X ⟨i,h⟩) P

omit [Fintype σ] in
private theorem eval_deleteCoordinates (A : Finset σ) (P : MvPolynomial σ ℂ) (u : Remainder A → ℂ) :
    MvPolynomial.eval u (deleteCoordinates A P) = MvPolynomial.eval (extendCoordinateSlice A u) P := by
  change MvPolynomial.aeval u (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun y ↦ MvPolynomial.aeval y P)
  funext i
  by_cases hi : i ∈ A <;> simp [extendCoordinateSlice,hi]

/-- The polynomial fibre restricted to a coordinate slice has a finite,
constant cardinality on a principal open if its remaining source
dimension is at most the target dimension. -/
theorem exists_principal_open_const_card_polynomial_coordinateSlice
    (A : Finset σ) (P : τ → MvPolynomial σ ℂ) (h : Fintype.card σ = Fintype.card τ + A.card) :
    ∃ (f : MvPolynomial τ ℂ) (r : ℕ), f ≠ 0 ∧ ∀ y, MvPolynomial.eval y f ≠ 0 →
      Finite {x : σ → ℂ // (fun i ↦ MvPolynomial.eval x (P i)) = y ∧ ∀ i ∈ A, x i = 0} ∧
      Nat.card {x : σ → ℂ // (fun i ↦ MvPolynomial.eval x (P i)) = y ∧ ∀ i ∈ A, x i = 0} = r := by
  classical
  let Q (i : τ) := deleteCoordinates A (P i)
  have hRem : Fintype.card (Remainder A) = Fintype.card τ := by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,h,Nat.add_sub_cancel]
  obtain ⟨f,r,hf,hCount⟩ := exists_principal_open_const_card_polynomial_fibers_of_card_le Q hRem.le
  refine ⟨f,r,hf,fun y hy ↦ ?_⟩
  obtain ⟨hFin,hR⟩ := hCount y hy
  let X := {x : σ → ℂ // (fun i ↦ MvPolynomial.eval x (P i)) = y ∧ ∀ i ∈ A, x i = 0}
  have hRestrict (x : X) : extendCoordinateSlice A (fun i ↦ x.val i.val) = x.val := by
    funext i
    by_cases hi : i ∈ A
    · simp [extendCoordinateSlice,hi,x.property.2 i hi]
    · simp [extendCoordinateSlice,hi]
  let e : {u : Remainder A → ℂ // (fun i ↦ MvPolynomial.eval u (Q i)) = y} ≃ X :=
    { toFun := fun u ↦ ⟨extendCoordinateSlice A u.val,funext fun i ↦
        (eval_deleteCoordinates A (P i) u.val).symm.trans (congrFun u.property i),
        fun i hi ↦ by simp [extendCoordinateSlice,hi]⟩
      invFun := fun x ↦ ⟨fun i ↦ x.val i.val,funext fun i ↦
        (eval_deleteCoordinates A (P i) _).trans (by rw [hRestrict]; exact congrFun x.property.1 i)⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ by simp [extendCoordinateSlice,i.property])
      right_inv := fun x ↦ Subtype.ext (hRestrict x) }
  exact ⟨Finite.of_equiv _ e,(Nat.card_congr e.symm).trans hR⟩

end QtSelection.LR.Horn
