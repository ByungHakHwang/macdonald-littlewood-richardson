import QtSelection.LR.Horn.Spectra.PolynomialMapLocalInversion
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Basic

/-!
# Generic regularity with prescribed zero coordinates

Delete specified source coordinates from a polynomial map. If the
remaining source and target have equal dimension, regularity of the
slice projection implies regularity of the augmented map recording
the deleted coordinates.
-/

noncomputable section

open Filter Topology

namespace QtSelection.LR.Horn

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]

private abbrev Complement (A : Finset σ) := {i : σ // i ∉ A}
private abbrev Retained (A : Finset σ) := Complement A → ℂ
private abbrev Deleted (A : Finset σ) := A → ℂ

private def coordinateJoin (A : Finset σ) (z : Retained A × Deleted A) (i : σ) : ℂ :=
  if h : i ∈ A then z.2 ⟨i,h⟩ else z.1 ⟨i,h⟩

private def coordinateSplit (A : Finset σ) : (σ → ℂ) ≃L[ℂ] (Retained A × Deleted A) where
  toLinearEquiv := {
    toFun := fun x ↦ (fun i ↦ x i.val, fun i ↦ x i.val)
    invFun := coordinateJoin A
    left_inv := fun x ↦ funext fun i ↦ by by_cases hi : i ∈ A <;> simp [coordinateJoin,hi]
    right_inv := fun z ↦ Prod.ext (funext fun i ↦ by simp [coordinateJoin,i.property]) (funext fun i ↦ by simp [coordinateJoin,i.property])
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  continuous_toFun :=
    (continuous_pi fun i : Complement A ↦ continuous_apply i.val).prodMk
      (continuous_pi fun i : A ↦ continuous_apply i.val)
  continuous_invFun := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ A
    · exact ((continuous_apply ⟨i,h⟩).comp continuous_snd).congr fun _ ↦ by simp [coordinateJoin,h]
    · exact ((continuous_apply ⟨i,h⟩).comp continuous_fst).congr fun _ ↦ by simp [coordinateJoin,h]

private def coordinateSlicePolynomial (A : Finset σ) (P : MvPolynomial σ ℂ) : MvPolynomial (Complement A) ℂ :=
  MvPolynomial.bind₁ (fun i ↦ if h : i ∈ A then 0 else MvPolynomial.X ⟨i,h⟩) P

omit [Fintype σ] in
private theorem eval_coordinateSlicePolynomial (A : Finset σ) (P : MvPolynomial σ ℂ) (x : Retained A) :
    MvPolynomial.eval x (coordinateSlicePolynomial A P) = MvPolynomial.eval ((coordinateSplit A).symm (x,0)) P := by
  simp only [coordinateSlicePolynomial, MvPolynomial.eval, MvPolynomial.eval₂Hom_bind₁]
  have hEval : (fun i : σ ↦ MvPolynomial.eval₂Hom (RingHom.id ℂ) x
      (if h : i ∈ A then 0 else MvPolynomial.X ⟨i,h⟩)) = (coordinateSplit A).symm (x,0) := by
    funext i
    change _ = coordinateJoin A (x,0) i
    by_cases h : i ∈ A <;> simp [coordinateJoin,h,MvPolynomial.eval₂Hom_X']
  rw [hEval]

private theorem hasStrictFDerivAt_coordinateSlice_augmented (A : Finset σ) (P : τ → MvPolynomial σ ℂ)
    (x₀ : σ → ℂ) (hZero : ∀ i ∈ A, x₀ i = 0)
    (D : Retained A ≃L[ℂ] (τ → ℂ))
    (hD : HasStrictFDerivAt (fun x i ↦ MvPolynomial.eval x (coordinateSlicePolynomial A (P i)))
      (D : Retained A →L[ℂ] (τ → ℂ)) (fun i ↦ x₀ i.val)) :
    ∃ J : (σ → ℂ) ≃L[ℂ] ((τ → ℂ) × Deleted A),
      HasStrictFDerivAt (fun x ↦ ((fun i ↦ MvPolynomial.eval x (P i)),(fun i : A ↦ x i.val)))
        (J : (σ → ℂ) →L[ℂ] ((τ → ℂ) × Deleted A)) x₀ := by
  let E := coordinateSplit A
  let x : Retained A := fun i ↦ x₀ i.val
  let G (u : Retained A × Deleted A) (i : τ) := MvPolynomial.eval (E.symm u) (P i)
  have hX : E x₀ = (x,0) := Prod.ext rfl (funext fun i ↦ hZero i.val i.property)
  have hG (i : τ) : AnalyticAt ℂ (fun u ↦ G u i) (x,0) :=
    AnalyticAt.aeval_mvPolynomial
      (fun j ↦ ((ContinuousLinearMap.proj j).comp E.symm.toContinuousLinearMap).analyticAt (x,0)) (P i)
  have hF := (analyticAt_pi_iff.mpr hG).hasStrictFDerivAt
  let L := fderiv ℂ G (x,0)
  have hF' : HasStrictFDerivAt G L (x,0) := hF
  let I : Retained A →L[ℂ] (Retained A × Deleted A) := ContinuousLinearMap.inl ℂ _ _
  have hD' : HasStrictFDerivAt (fun v ↦ G (v,0)) (D : Retained A →L[ℂ] (τ → ℂ)) x := by
    apply hD.congr_of_eventuallyEq
    exact Eventually.of_forall fun v ↦ funext fun i ↦ eval_coordinateSlicePolynomial A (P i) v
  have hLeft : L.comp I = (D : Retained A →L[ℂ] (τ → ℂ)) :=
    (hF'.comp x I.hasStrictFDerivAt).hasFDerivAt.unique hD'.hasFDerivAt
  let M := L.prod (ContinuousLinearMap.snd ℂ (Retained A) (Deleted A))
  have hM (v : Retained A) (w : Deleted A) : M (v,w) = (D v + L (0,w),w) := by
    apply Prod.ext
    · change L (v,w) = _
      rw [show (v,w) = I v + (0,w) from by simp [I], map_add]
      exact congrArg (· + L (0,w)) (DFunLike.congr_fun hLeft v)
    · rfl
  have hInj : Function.Injective M := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ h
    rw [hM,hM,Prod.mk.injEq] at h
    obtain ⟨h,rfl⟩ := h
    exact Prod.ext (D.injective (add_right_cancel h)) rfl
  have hSurj : Function.Surjective M := by
    rintro ⟨u,w⟩
    refine ⟨(D.symm (u-L (0,w)),w),?_⟩
    rw [hM,D.apply_symm_apply,sub_add_cancel]
  let J := ContinuousLinearEquiv.ofBijective M
    (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj)
  have hJ : HasStrictFDerivAt (fun u : Retained A × Deleted A ↦ (G u,u.2))
      (J : (Retained A × Deleted A) →L[ℂ] ((τ → ℂ) × Deleted A)) (x,0) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hF'.prodMk (ContinuousLinearMap.snd ℂ (Retained A) (Deleted A)).hasStrictFDerivAt
  refine ⟨E.trans J,?_⟩
  have hComp := (hX.symm ▸ hJ).comp x₀ E.toContinuousLinearMap.hasStrictFDerivAt
  apply hComp.congr_of_eventuallyEq
  exact Eventually.of_forall fun z ↦ Prod.ext (by change G (E z) = _; simp only [G,E.symm_apply_apply]) rfl

/-- Regularity holds for the augmented polynomial projection over a
principal open in the retained target when the deleted coordinates are
fixed to zero. -/
theorem exists_principal_open_invertible_strictFDeriv_polynomial_coordinateSlice
    (A : Finset σ) (P : τ → MvPolynomial σ ℂ) (hCard : Fintype.card σ = Fintype.card τ + A.card) :
    ∃ f : MvPolynomial τ ℂ, f ≠ 0 ∧ ∀ (x : σ → ℂ) (y : τ → ℂ),
      MvPolynomial.eval y f ≠ 0 → (fun i ↦ MvPolynomial.eval x (P i)) = y →
      (∀ i ∈ A, x i = 0) → ∃ D : (σ → ℂ) ≃L[ℂ] ((τ → ℂ) × (A → ℂ)),
        HasStrictFDerivAt (fun z ↦ ((fun i ↦ MvPolynomial.eval z (P i)),(fun i : A ↦ z i.val)))
          (D : (σ → ℂ) →L[ℂ] ((τ → ℂ) × (A → ℂ))) x := by
  have hComplement : Fintype.card (Complement A) = Fintype.card τ := by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,hCard,Nat.add_sub_cancel]
  obtain ⟨f,hf,hOpen⟩ := exists_principal_open_invertible_strictFDeriv_polynomial
    (fun i ↦ coordinateSlicePolynomial A (P i)) hComplement
  refine ⟨f,hf,fun x y hy hxy hZero ↦ ?_⟩
  let v : Retained A := fun i ↦ x i.val
  have hx : (coordinateSplit A).symm (v,0) = x := by
    apply (coordinateSplit A).injective
    rw [(coordinateSplit A).apply_symm_apply]
    exact Prod.ext rfl (funext fun i ↦ (hZero i.val i.property).symm)
  have hv : (fun i ↦ MvPolynomial.eval v (coordinateSlicePolynomial A (P i))) = y := by
    funext i
    rw [eval_coordinateSlicePolynomial,hx]
    exact congrFun hxy i
  obtain ⟨D,hD⟩ := hOpen v y hy hv
  exact hasStrictFDerivAt_coordinateSlice_augmented A P x hZero D hD

end QtSelection.LR.Horn
