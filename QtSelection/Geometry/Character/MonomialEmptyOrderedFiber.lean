import QtSelection.Geometry.Column.ColumnMonomialPoint

/-!
# The empty ordered fibre
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Column

universe u


variable (K : Type u) [Field K]

/-- The chart description of the empty monomial ordered fibre is the ground field. -/
def monomialEmptyOrderedFiberEquiv : monomialIsospectralFiberRing K ⊥ ≃ₐ[K] K := by
  let h : (⊥ : YoungDiagram).card = 0 := by simp
  let D : FerrersIndex.{u} 0 := ⟨⟨⊥, h⟩⟩
  let C := CoordinateRing K (ferrersWords D)
  let p : C →ₐ[K] K := monomialChartPointOfCard K ⊥ h
  let : Algebra C K := p.toRingHom.toAlgebra
  let o : OrderedLabel.{u} 0 → K × K := isEmptyElim
  let g : OrderedCoordinateRing K 0 →ₐ[K] K := orderedPointEval K o
  have hForm : (pointOfHom p).cycleForm = orderedPointForm o := by
    rw [orderedPointForm_eq_diagonal, MatrixPoint.cycleForm]
    simp [CycleForm.form]
  have hCycle : p.comp (cycleCoefficientHom K 0 (ferrersWords D)) =
      g.comp (orderedCycleCoefficientHom K 0) := by
    change _ = (orderedPointEval K o).comp (orderedCycleCoefficientHom K 0)
    rw [eval_cycleCoefficientHom, eval_orderedCycleCoefficientHom, hForm]
  let a : reducedOrderedChartRing K D →+* K :=
    reducedOrderedChartRingLift K D p.toRingHom g.toRingHom
      (congrArg AlgHom.toRingHom hCycle)
  let b : reducedOrderedChartRing K D →ₐ[C] K :=
    { __ := a
      commutes' x := DFunLike.congr_fun
        (orderedChartRingLift_comp_input K D p.toRingHom g.toRingHom
          (congrArg AlgHom.toRingHom hCycle)) x }
  let f : orderedChartFiberRing K D K →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K) b (fun _ _ ↦ Commute.all _ _)
  let e : K →ₐ[K] orderedChartFiberRing K D K := Algebra.ofId K _
  have hinj : Function.Injective e := (show Function.LeftInverse f e from fun x ↦ by
    simpa only [e, Algebra.ofId_apply, Algebra.algebraMap_self_apply] using f.commutes x).injective
  have hsurj : Function.Surjective e := by
    intro x
    obtain ⟨q, rfl⟩ := orderedChartFiberEval_surjective K D K x
    obtain ⟨r, rfl⟩ := (isEmptyAlgEquiv K (OrderedLabel.{u} 0 × Bool)).symm.surjective q
    exact ⟨r, by simp [e, orderedChartFiberEval]⟩
  exact (monomialIsospectralFiberRingOfCardEquiv K ⊥ h).symm.trans
    (AlgEquiv.ofBijective e ⟨hinj, hsurj⟩).symm

/-- When the first input is empty, the ordered fibre map is the left tensor unit. -/
def monomialEmptyLeftOrderedFiberEquiv (D : YoungDiagram) : monomialIsospectralFiberRing K D ≃ₐ[K]
    monomialIsospectralFiberRing K ⊥ ⊗[K] monomialIsospectralFiberRing K D :=
  (Algebra.TensorProduct.lid K (monomialIsospectralFiberRing K D)).symm.trans
    (Algebra.TensorProduct.congr (monomialEmptyOrderedFiberEquiv K).symm AlgEquiv.refl)

@[simp]
theorem monomialEmptyLeftOrderedFiberEquiv_apply (D : YoungDiagram) (x : monomialIsospectralFiberRing K D) :
    monomialEmptyLeftOrderedFiberEquiv K D x = (1 : monomialIsospectralFiberRing K ⊥) ⊗ₜ[K] x := by
  simp [monomialEmptyLeftOrderedFiberEquiv, Algebra.TensorProduct.congr_apply]

/-- When the second input is empty, the ordered fibre map is the right tensor unit. -/
def monomialEmptyRightOrderedFiberEquiv (D : YoungDiagram) : monomialIsospectralFiberRing K D ≃ₐ[K]
    monomialIsospectralFiberRing K D ⊗[K] monomialIsospectralFiberRing K ⊥ :=
  (Algebra.TensorProduct.rid K K (monomialIsospectralFiberRing K D)).symm.trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (monomialEmptyOrderedFiberEquiv K).symm)

@[simp]
theorem monomialEmptyRightOrderedFiberEquiv_apply (D : YoungDiagram) (x : monomialIsospectralFiberRing K D) :
    monomialEmptyRightOrderedFiberEquiv K D x = x ⊗ₜ[K] (1 : monomialIsospectralFiberRing K ⊥) := by
  simp [monomialEmptyRightOrderedFiberEquiv, Algebra.TensorProduct.congr_apply]

end QtSelection.Geometry.Character
