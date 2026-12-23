import QtSelection.LR.Horn.Spectra.FlagFullPolynomialSpan

/-!
# Tensor products of the two flag polynomial spaces

The two sets of matrix entries are disjoint, so multiplying two flag
polynomials in their respective variables embeds their tensor product.
Its range is the polynomial span of products of the two factors.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev MatrixIndex (n : ℕ) := Fin (n+1) × Fin (n+1)
private abbrev MPoly (n : ℕ) := MvPolynomial (MatrixIndex n) ℂ
private abbrev PairPoly (n : ℕ) := MvPolynomial (Fin 2 × MatrixIndex n) ℂ

private abbrev pairIndexEquiv (n : ℕ) : MatrixIndex n ⊕ MatrixIndex n ≃ Fin 2 × MatrixIndex n :=
  ((Equiv.sumCongr (Equiv.uniqueProd (MatrixIndex n) (Fin 1)) (Equiv.uniqueProd (MatrixIndex n) (Fin 1))).symm.trans
    (Equiv.sumProdDistrib (Fin 1) (Fin 1) (MatrixIndex n)).symm).trans
    (Equiv.prodCongr (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (Equiv.refl _))

private def pairPolynomialEquiv (n : ℕ) : MPoly n ⊗[ℂ] MPoly n ≃ₐ[ℂ] PairPoly n :=
  (MvPolynomial.tensorEquivSum ℂ (MatrixIndex n) (MatrixIndex n) ℂ).trans
    (MvPolynomial.renameEquiv ℂ (pairIndexEquiv n))

private theorem pairPolynomialEquiv_tmul (P Q : MPoly n) :
    pairPolynomialEquiv n (P ⊗ₜ[ℂ] Q) = flagFramePolynomial (0 : Fin 2) P * flagFramePolynomial (1 : Fin 2) Q := by
  let L : MPoly n →ₐ[ℂ] MPoly n ⊗[ℂ] MPoly n := Algebra.TensorProduct.includeLeft
  let R : MPoly n →ₐ[ℂ] MPoly n ⊗[ℂ] MPoly n := Algebra.TensorProduct.includeRight
  have hL : (pairPolynomialEquiv n).toAlgHom.comp L = flagFramePolynomial (0 : Fin 2) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [L, Algebra.TensorProduct.includeLeft_apply, pairPolynomialEquiv, flagFramePolynomial,
      MvPolynomial.renameEquiv_apply]
    rfl
  have hR : (pairPolynomialEquiv n).toAlgHom.comp R = flagFramePolynomial (1 : Fin 2) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [R, Algebra.TensorProduct.includeRight_apply, pairPolynomialEquiv, flagFramePolynomial,
      MvPolynomial.renameEquiv_apply]
    rfl
  rw [show P ⊗ₜ[ℂ] Q = L P * R Q by simp [L, R, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul], map_mul]
  exact congrArg₂ (· * ·) (congrFun (congrArg DFunLike.coe hL) P) (congrFun (congrArg DFunLike.coe hR) Q)

/-- Multiply one polynomial from each factor in the variables of its
own frame. -/
def flagPairTensorMap (V W : Submodule ℂ (MPoly n)) : V ⊗[ℂ] W →ₗ[ℂ] PairPoly n :=
  (pairPolynomialEquiv n).toLinearMap.comp (TensorProduct.map V.subtype W.subtype)

theorem flagPairTensorMap_tmul (V W : Submodule ℂ (MPoly n)) (P : V) (Q : W) :
    flagPairTensorMap V W (P ⊗ₜ[ℂ] Q) =
      flagFramePolynomial (0 : Fin 2) P.val * flagFramePolynomial (1 : Fin 2) Q.val := by
  simp [flagPairTensorMap, pairPolynomialEquiv_tmul]

theorem flagPairTensorMap_injective (V W : Submodule ℂ (MPoly n)) :
    Function.Injective (flagPairTensorMap V W) :=
  (pairPolynomialEquiv n).injective.comp
    (TensorProduct.map_injective_of_flat_flat V.subtype W.subtype V.subtype_injective W.subtype_injective)

private theorem pair_product (V : Fin 2 → Submodule ℂ (MPoly n)) (P : ∀ s, V s) :
    (∏ s, flagFramePolynomial s (P s).val) = flagPairTensorMap (V 0) (V 1) (P 0 ⊗ₜ[ℂ] P 1) := by
  rw [Fin.prod_univ_two, flagPairTensorMap_tmul]

/-- The range is precisely the span of the polynomial products. -/
theorem range_flagPairTensorMap (V : Fin 2 → Submodule ℂ (MPoly n)) :
    LinearMap.range (flagPairTensorMap (V 0) (V 1)) = flagFrameProductSpan V := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul P Q =>
      let f (s : Fin 2) : V s := Fin.cases (motive := fun s ↦ V s) P (fun k ↦ Fin.cases Q (fun z ↦ Fin.elim0 z) k) s
      have hf := pair_product V f
      rw [← show f 0 = P from rfl, ← show f 1 = Q from rfl, ← hf]
      exact Submodule.subset_span (Set.mem_range_self f)
    | add x y hx hy =>
      rw [map_add]
      exact (flagFrameProductSpan V).add_mem hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact ⟨f 0 ⊗ₜ[ℂ] f 1,(pair_product V f).symm⟩

/-- The product span is the tensor product of the single-flag spaces. -/
def flagPairTensorEquiv (V : Fin 2 → Submodule ℂ (MPoly n)) :
    V 0 ⊗[ℂ] V 1 ≃ₗ[ℂ] flagFrameProductSpan V :=
  (LinearEquiv.ofInjective _ (flagPairTensorMap_injective (V 0) (V 1))).trans
    (LinearEquiv.ofEq _ _ (range_flagPairTensorMap V))

@[simp] theorem flagPairTensorEquiv_val (V : Fin 2 → Submodule ℂ (MPoly n)) (x : V 0 ⊗[ℂ] V 1) :
    (flagPairTensorEquiv V x).val = flagPairTensorMap (V 0) (V 1) x := rfl

end QtSelection.LR.Horn
