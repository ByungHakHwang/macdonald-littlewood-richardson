import QtSelection.LR.Horn.Spectra.CyclicFlagCoefficientSpan
import QtSelection.LR.Horn.Spectra.FlagPairPolynomialTensor

/-!
# Coefficient functionals for a pair of flags

A polynomial in the two flag minor spaces is a matrix coefficient of
the tensor of the two cyclic representations. Covariance tested on
the two flag frames is equivalent to covariance of its functional.
-/

noncomputable section

open scoped Matrix TensorProduct

namespace QtSelection.LR.Horn

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {n : ℕ}
variable {r N : ι → ℕ} {s M : κ → ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev MPoly (n : ℕ) := MvPolynomial (Fin (n+1) × Fin (n+1)) ℂ
private abbrev PairPoly (n : ℕ) := MvPolynomial (Fin 2 × Fin (n+1) × Fin (n+1)) ℂ
private abbrev CyclicSpan {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
    (h : ∀ i, r i ≤ n+1) (N : ι → ℕ) := (cyclicPluckerFlagSpan h N).toSubmodule

private theorem flagFrameEval_flagFramePolynomial (X : Fin 2 → Frame n) (k : Fin 2) (P : MPoly n) :
    flagFrameEval X (flagFramePolynomial k P) = MvPolynomial.eval (fun (i,j) ↦ X k i j) P :=
  MvPolynomial.eval_rename _ _ _

private theorem eval_flagPairTensorMap_dualDistrib
    (h : ∀ i, r i ≤ n+1) (h' : ∀ i, s i ≤ n+1)
    (V W : Submodule ℂ (MPoly n))
    (hV : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) = V)
    (hW : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h' M)) = W)
    (z : Module.Dual ℂ (CyclicSpan h N) ⊗[ℂ] Module.Dual ℂ (CyclicSpan h' M)) (X : Fin 2 → Frame n) :
    let e := (cyclicFlagDualEquivCoordinateSpan h N).trans (LinearEquiv.ofEq _ _ hV)
    let e' := (cyclicFlagDualEquivCoordinateSpan h' M).trans (LinearEquiv.ofEq _ _ hW)
    flagFrameEval X (flagPairTensorMap V W (TensorProduct.map e.toLinearMap e'.toLinearMap z)) =
      TensorProduct.dualDistrib ℂ _ _ z
        (cyclicFlagVector h N (X 0) ⊗ₜ[ℂ] cyclicFlagVector h' M (X 1)) := by
  intro e e'
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    rw [TensorProduct.map_tmul, flagPairTensorMap_tmul, TensorProduct.dualDistrib_apply]
    change MvPolynomial.eval _ _ = _
    rw [map_mul]
    change flagFrameEval X (flagFramePolynomial 0 (e f).val) *
      flagFrameEval X (flagFramePolynomial 1 (e' g).val) = _
    rw [flagFrameEval_flagFramePolynomial, flagFrameEval_flagFramePolynomial]
    change MvPolynomial.eval _ (cyclicFlagCoefficientMap h N f) *
      MvPolynomial.eval _ (cyclicFlagCoefficientMap h' M g) = _
    rw [eval_cyclicFlagCoefficientMap, eval_cyclicFlagCoefficientMap]
  | add z z' hz hz' =>
    simp only [map_add, LinearMap.add_apply] at hz hz' ⊢
    exact congrArg₂ (· + ·) hz hz'

/-- Every dual tensor is represented by a polynomial coefficient on
the two cyclic flag frames. -/
theorem exists_flagPairPolynomial_of_dualTensorFunction
    (h : ∀ i, r i ≤ n+1) (h' : ∀ i, s i ≤ n+1)
    (f : Module.Dual ℂ (CyclicSpan h N ⊗[ℂ] CyclicSpan h' M)) :
    ∃ P : PairPoly n, ∀ X : Fin 2 → Frame n, flagFrameEval X P =
      f (cyclicFlagVector h N (X 0) ⊗ₜ[ℂ] cyclicFlagVector h' M (X 1)) := by
  let V := Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N))
  let W := Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h' M))
  obtain ⟨z,hz⟩ := (TensorProduct.dualDistribEquiv ℂ (CyclicSpan h N) (CyclicSpan h' M)).surjective f
  have hf : TensorProduct.dualDistrib ℂ _ _ z = f := by
    change (TensorProduct.dualDistribEquiv ℂ (CyclicSpan h N) (CyclicSpan h' M)).toLinearMap z = f at hz
    rw [TensorProduct.toLinearMap_dualDistribEquiv] at hz
    exact hz
  refine ⟨flagPairTensorMap V W (TensorProduct.map (cyclicFlagDualEquivCoordinateSpan h N).toLinearMap
    (cyclicFlagDualEquivCoordinateSpan h' M).toLinearMap z), fun X ↦ ?_⟩
  have he := eval_flagPairTensorMap_dualDistrib h h' V W rfl rfl z X
  rw [hf] at he
  exact he

/-- Every nonzero polynomial in the product span gives a nonzero
functional on the two cyclic flag factors. -/
theorem exists_dualTensorFunction_of_flagFrameProductSpan
    (h : ∀ i, r i ≤ n+1) (h' : ∀ i, s i ≤ n+1)
    (V : Fin 2 → Submodule ℂ (MPoly n))
    (hV : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h N)) = V 0)
    (hW : Submodule.span ℂ (Set.range (singleFlagTensorPolynomial h' M)) = V 1)
    {P : PairPoly n} (hP : P ≠ 0) (hMem : P ∈ flagFrameProductSpan V) :
    ∃ f : Module.Dual ℂ (CyclicSpan h N ⊗[ℂ] CyclicSpan h' M), f ≠ 0 ∧
      ∀ X : Fin 2 → Frame n, flagFrameEval X P =
        f (cyclicFlagVector h N (X 0) ⊗ₜ[ℂ] cyclicFlagVector h' M (X 1)) := by
  let e := (cyclicFlagDualEquivCoordinateSpan h N).trans (LinearEquiv.ofEq _ _ hV)
  let e' := (cyclicFlagDualEquivCoordinateSpan h' M).trans (LinearEquiv.ofEq _ _ hW)
  let E := (TensorProduct.congr e e').trans (flagPairTensorEquiv V)
  obtain ⟨z,hz⟩ := E.surjective ⟨P,hMem⟩
  have hEval := eval_flagPairTensorMap_dualDistrib h h' (V 0) (V 1) hV hW z
  refine ⟨TensorProduct.dualDistrib ℂ _ _ z,?_,?_⟩
  · intro hZero
    have hz₀ : z = 0 := by
      let e := TensorProduct.dualDistribEquiv ℂ (CyclicSpan h N) (CyclicSpan h' M)
      apply e.injective
      change e.toLinearMap z = e.toLinearMap 0
      rw [show e.toLinearMap = TensorProduct.dualDistrib ℂ _ _ from TensorProduct.toLinearMap_dualDistribEquiv,
        map_zero]
      exact hZero
    rw [hz₀,map_zero] at hz
    exact hP (congrArg Subtype.val hz.symm)
  · intro X
    rw [← hEval X, ← flagPairTensorEquiv_val]
    exact congrArg (fun q : flagFrameProductSpan V ↦ flagFrameEval X q.val) hz.symm

/-- The full frame vectors linearly generate the cyclic flag space. -/
theorem span_range_cyclicFlagVector (h : ∀ i, r i ≤ n+1) (N : ι → ℕ) :
    Submodule.span ℂ (Set.range (cyclicFlagVector h N)) = ⊤ := by
  let U := CyclicSpan h N
  apply Submodule.map_injective_of_injective U.subtype_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
  rfl

private theorem cyclicFlagVector_action (h : ∀ i, r i ≤ n+1) (N : ι → ℕ) (G X : Frame n) :
    (cyclicPluckerFlagSpan h N).toRepresentation G (cyclicFlagVector h N X) =
      cyclicFlagVector h N (G * X) :=
  Subtype.ext (pluckerTensorRepresentation_cyclicPluckerFlagVector h N G X)

/-- Covariance of the polynomial on arbitrary frame pairs gives the
same scalar covariance for its functional on the entire tensor space. -/
theorem dualTensorFunction_covariance_of_flagFrameEval
    (h : ∀ i, r i ≤ n+1) (h' : ∀ i, s i ≤ n+1) (P : PairPoly n)
    (f : Module.Dual ℂ (CyclicSpan h N ⊗[ℂ] CyclicSpan h' M))
    (hEval : ∀ X : Fin 2 → Frame n, flagFrameEval X P =
      f (cyclicFlagVector h N (X 0) ⊗ₜ[ℂ] cyclicFlagVector h' M (X 1)))
    (G : Frame n) (c : ℂ)
    (hCov : ∀ X : Fin 2 → Frame n, flagFrameEval (fun i ↦ G * X i) P = c * flagFrameEval X P) :
    ∀ z, f (TensorProduct.map ((cyclicPluckerFlagSpan h N).toRepresentation G)
      ((cyclicPluckerFlagSpan h' M).toRepresentation G) z) = c * f z := by
  let A := TensorProduct.map ((cyclicPluckerFlagSpan h N).toRepresentation G)
    ((cyclicPluckerFlagSpan h' M).toRepresentation G)
  let T := f.comp A - c • f
  let S := Set.image2 (fun x y ↦ x ⊗ₜ[ℂ] y) (Set.range (cyclicFlagVector h N)) (Set.range (cyclicFlagVector h' M))
  have hS : Submodule.span ℂ S = ⊤ := by
    have hMap := Submodule.map₂_span_span ℂ (TensorProduct.mk ℂ (CyclicSpan h N) (CyclicSpan h' M))
      (Set.range (cyclicFlagVector h N)) (Set.range (cyclicFlagVector h' M))
    have hLeft := span_range_cyclicFlagVector h N
    have hRight := span_range_cyclicFlagVector h' M
    rw [hLeft,hRight,TensorProduct.map₂_mk_top_top_eq_top] at hMap
    exact hMap.symm
  have hKer : Submodule.span ℂ S ≤ LinearMap.ker T := Submodule.span_le.mpr (by
    rintro _ ⟨_, ⟨X,rfl⟩, _, ⟨Y,rfl⟩, rfl⟩
    let Z : Fin 2 → Frame n := ![X,Y]
    apply LinearMap.mem_ker.mpr
    change f (A (cyclicFlagVector h N X ⊗ₜ[ℂ] cyclicFlagVector h' M Y)) -
      c * f (cyclicFlagVector h N X ⊗ₜ[ℂ] cyclicFlagVector h' M Y) = 0
    rw [sub_eq_zero, show A _ = _ from TensorProduct.map_tmul _ _ _ _, cyclicFlagVector_action, cyclicFlagVector_action]
    have hPoint := hCov Z
    rw [hEval, hEval] at hPoint
    exact hPoint)
  intro z
  have hz : z ∈ LinearMap.ker T := hKer (hS ▸ Submodule.mem_top)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hz)

end QtSelection.LR.Horn
