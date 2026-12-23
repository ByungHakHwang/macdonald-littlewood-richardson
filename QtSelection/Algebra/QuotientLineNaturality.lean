import QtSelection.Algebra.SplitComplexDeterminant

/-!
# Naturality of the cancellation of a quotient determinant
-/

noncomputable section

namespace QtSelection.Algebra

open LinearMap Module
open scoped TensorProduct

variable {R M M' K K' Q Q' : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup K] [Module R K] [AddCommGroup K'] [Module R K']
  [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']

/-- Exterior evaluation is invariant under simultaneous transport of a
module and its dual. -/
theorem exteriorPairingDual_natural (n : ℕ) (u : M ≃ₗ[R] M')
    (x : ⋀[R]^n (Dual R M)) (y : ⋀[R]^n M) :
    exteriorPower.pairingDual R M' n (exteriorMapEquiv n u.symm.dualMap x)
      (exteriorMapEquiv n u y) = exteriorPower.pairingDual R M n x y := by
  let f := exteriorPower.map n u.symm.dualMap.toLinearMap
  let g := exteriorPower.map n u.toLinearMap
  have h : (exteriorPower.pairingDual R M' n).compl₁₂ f g =
      exteriorPower.pairingDual R M n := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro b
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply, f, g,
      exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
    apply congrArg Matrix.det
    ext i j
    change a j (u.symm (u (b i))) = a j (b i)
    rw [LinearEquiv.symm_apply_apply]
  have hxy := DFunLike.congr_fun (DFunLike.congr_fun h x) y
  exact hxy

theorem determinantDualEvaluation_natural {n : ℕ}
    (b : Basis (Fin n) R M) (b' : Basis (Fin n) R M') (u : M ≃ₗ[R] M')
    (x : ⋀[R]^n (Dual R M)) (y : ⋀[R]^n M) :
    determinantDualEvaluation b'
        (exteriorMapEquiv n u.symm.dualMap x ⊗ₜ[R] exteriorMapEquiv n u y) =
      determinantDualEvaluation b (x ⊗ₜ[R] y) := by
  change TensorProduct.lift (exteriorPower.pairingDual R M' n)
      (exteriorMapEquiv n u.symm.dualMap x ⊗ₜ[R] exteriorMapEquiv n u y) =
    TensorProduct.lift (exteriorPower.pairingDual R M n) (x ⊗ₜ[R] y)
  rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
  exact exteriorPairingDual_natural n u x y

private theorem exteriorOneEquiv_natural (u : K ≃ₗ[R] K') (x : ⋀[R]^1 K) :
    exteriorPower.oneEquiv R K' (exteriorMapEquiv 1 u x) = u (exteriorPower.oneEquiv R K x) := by
  have h : (exteriorPower.oneEquiv R K').toLinearMap.comp (exteriorPower.map 1 u.toLinearMap) =
      u.toLinearMap.comp (exteriorPower.oneEquiv R K).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro a
    simp [exteriorPower.oneEquiv_ιMulti]
  exact DFunLike.congr_fun h x

/-- Cancelling the quotient determinant on the two wedge factors evaluates the dual line. -/
theorem splitQuotientLineEquiv_on_wedges {n : ℕ}
    (bK : Basis (Fin 1) R K) (bQ : Basis (Fin n) R Q) (e : M ≃ₗ[R] K × Q)
    (x : ⋀[R]^1 K) (y : ⋀[R]^n Q) (z : ⋀[R]^n (Dual R Q)) :
    splitQuotientLineEquiv bK bQ e (splitDeterminantLineEquiv bK bQ e (x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      determinantDualEvaluation bQ (z ⊗ₜ[R] y) • exteriorPower.oneEquiv R K x := by
  simp only [splitQuotientLineEquiv, splitDeterminantLineCancel, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply,
    TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.rid_tmul, map_smul]

/-- Simultaneous transport of the middle term, kernel, quotient, and quotient
dual commutes with determinant cancellation for compatible splittings. -/
theorem splitQuotientLineEquiv_natural_of_compatible {n : ℕ}
    (bK : Basis (Fin 1) R K) (bK' : Basis (Fin 1) R K')
    (bQ : Basis (Fin n) R Q) (bQ' : Basis (Fin n) R Q')
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (u : K ≃ₗ[R] K') (f : M ≃ₗ[R] M') (v : Q ≃ₗ[R] Q')
    (he : f.toLinearMap.comp e.symm.toLinearMap =
      e'.symm.toLinearMap.comp (u.toLinearMap.prodMap v.toLinearMap)) :
    (splitQuotientLineEquiv bK bQ e).trans u =
      (TensorProduct.congr (exteriorMapEquiv (1 + n) f)
        (exteriorMapEquiv n v.symm.dualMap)).trans (splitQuotientLineEquiv bK' bQ' e') := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a z
  obtain ⟨t, rfl⟩ := (splitDeterminantLineEquiv bK bQ e).surjective a
  change u (splitQuotientLineEquiv bK bQ e (splitDeterminantLineEquiv bK bQ e t ⊗ₜ[R] z)) =
    splitQuotientLineEquiv bK' bQ' e' ((TensorProduct.congr (exteriorMapEquiv (1 + n) f)
      (exteriorMapEquiv n v.symm.dualMap)) (splitDeterminantLineEquiv bK bQ e t ⊗ₜ[R] z))
  rw [TensorProduct.congr_tmul]
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have hw := DFunLike.congr_fun
      (splitDeterminantLineMap_natural 1 n e e' u.toLinearMap f.toLinearMap v.toLinearMap he)
      (x ⊗ₜ[R] y)
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at hw
    rw [← splitDeterminantLineEquiv_toLinearMap bK bQ,
      ← splitDeterminantLineEquiv_toLinearMap bK' bQ'] at hw
    change exteriorMapEquiv (1 + n) f (splitDeterminantLineEquiv bK bQ e (x ⊗ₜ[R] y)) =
      splitDeterminantLineEquiv bK' bQ' e'
        (exteriorMapEquiv 1 u x ⊗ₜ[R] exteriorMapEquiv n v y) at hw
    rw [hw, splitQuotientLineEquiv_on_wedges, splitQuotientLineEquiv_on_wedges,
      determinantDualEvaluation_natural, exteriorOneEquiv_natural, map_smul]
  | add a b ha hb =>
    simp only [map_add, TensorProduct.add_tmul, ha, hb]

/-- The induced transport of the recovered line depends on the maps of
short exact sequences. -/
theorem splitQuotientLineEquiv_natural {n : ℕ}
    (bK : Basis (Fin 1) R K) (bK' : Basis (Fin 1) R K')
    (bQ : Basis (Fin n) R Q) (bQ' : Basis (Fin n) R Q')
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (u : K ≃ₗ[R] K') (f : M ≃ₗ[R] M') (v : Q ≃ₗ[R] Q')
    (hi : ∀ x, f (e.symm (x, 0)) = e'.symm (u x, 0))
    (hp : ∀ x, (e' (f x)).2 = v (e x).2) :
    (splitQuotientLineEquiv bK bQ e).trans u =
      (TensorProduct.congr (exteriorMapEquiv (1 + n) f)
        (exteriorMapEquiv n v.symm.dualMap)).trans (splitQuotientLineEquiv bK' bQ' e') := by
  let s := f.symm.trans (e.trans (u.prodCongr v))
  have hs (x : M) : s (f x) = (u (e x).1, v (e x).2) := by
    simp [s]
  have hinc (x : K') : s.symm (x, 0) = e'.symm (x, 0) := by
    obtain ⟨y, rfl⟩ := u.surjective x
    apply s.injective
    rw [LinearEquiv.apply_symm_apply, ← hi y, hs, LinearEquiv.apply_symm_apply]
    simp
  have hproj (x : M') : (s x).2 = (e' x).2 := by
    obtain ⟨y, rfl⟩ := f.surjective x
    rw [hs, hp]
  have hcomp : f.toLinearMap.comp e.symm.toLinearMap =
      s.symm.toLinearMap.comp (u.toLinearMap.prodMap v.toLinearMap) := by
    apply LinearMap.ext
    intro z
    apply s.injective
    change s (f (e.symm z)) = s (s.symm (u z.1, v z.2))
    rw [hs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [splitQuotientLineEquiv_natural_of_compatible bK bK' bQ bQ' e s u f v hcomp,
    splitQuotientLineEquiv_eq bK' bK' bQ' bQ' s e' hinc hproj]

end QtSelection.Algebra
