import QtSelection.Algebra.SplitDeterminant
import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Determinant lines of split exact sequences
-/

noncomputable section

namespace QtSelection.Algebra

open LinearMap Module
open scoped TensorProduct

variable {R K M Q : Type*} [CommRing R]
  [AddCommGroup K] [AddCommGroup M] [AddCommGroup Q]
  [Module R K] [Module R M] [Module R Q]

private def fullExteriorIndex (n : ℕ) : Set.powersetCard (Fin n) n :=
  Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)

private instance fullExteriorIndex_unique (n : ℕ) : Unique (Set.powersetCard (Fin n) n) where
  default := fullExteriorIndex n
  uniq s := Subtype.ext <| (Finset.eq_univ_of_card _ (by simp)).trans
    (Finset.eq_univ_of_card _ (by simp)).symm

/-- A basis indexed by `Fin n` gives a one-element basis of its top exterior power. -/
def topExteriorBasis {n : ℕ} (b : Basis (Fin n) R M) : Basis Unit R (⋀[R]^n M) :=
  (b.exteriorPower n).reindex (Equiv.ofUnique _ Unit)

theorem topExteriorBasis_apply {n : ℕ} (b : Basis (Fin n) R M) :
    topExteriorBasis b () = exteriorPower.ιMulti R n b := by
  rw [topExteriorBasis, Basis.reindex_apply,
    show (Equiv.ofUnique (Set.powersetCard (Fin n) n) Unit).symm () = fullExteriorIndex n from
      Subsingleton.elim _ _,
    exteriorPower.basis_apply, exteriorPower.ιMulti_family, fullExteriorIndex, Equiv.symm_apply_apply]
  rfl

theorem topExteriorBasis_repr_ιMulti {n : ℕ} (b : Basis (Fin n) R M) (v : Fin n → M) :
    (topExteriorBasis b).repr (exteriorPower.ιMulti R n v) () = b.det v := by
  rw [topExteriorBasis, Basis.repr_reindex_apply,
    show (Equiv.ofUnique (Set.powersetCard (Fin n) n) Unit).symm () = fullExteriorIndex n from
      Subsingleton.elim _ _,
    exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    fullExteriorIndex, Equiv.symm_apply_apply, Basis.det_apply]
  rw [← Matrix.det_transpose]
  rfl

/-- On the top exterior power a linear endomorphism acts by its determinant. -/
theorem topExteriorMap_eq_det_smul {n : ℕ} (b : Basis (Fin n) R M) (f : M →ₗ[R] M) :
    exteriorPower.map n f = LinearMap.det f • LinearMap.id := by
  apply (topExteriorBasis b).ext
  intro i
  cases i
  have hb := topExteriorBasis_apply b
  rw [hb, exteriorPower.map_apply_ιMulti, LinearMap.smul_apply, LinearMap.id_apply]
  apply (topExteriorBasis b).repr.injective
  apply Finsupp.ext
  rintro ⟨⟩
  rw [topExteriorBasis_repr_ιMulti, Basis.det_comp, Basis.det_self, mul_one, ← hb]
  simp

/-- The split determinant map wedges the first summand before the second. -/
def productDeterminantMap (n m : ℕ) :
    (⋀[R]^n K) ⊗[R] (⋀[R]^m Q) →ₗ[R] ⋀[R]^(n + m) (K × Q) :=
  TensorProduct.lift ((exteriorPower.wedge R (K × Q) n m).compl₁₂
    (exteriorPower.map n (LinearMap.inl R K Q)) (exteriorPower.map m (LinearMap.inr R K Q)))

theorem productDeterminantMap_ιMulti_tmul {n m : ℕ} (a : Fin n → K) (b : Fin m → Q) :
    productDeterminantMap n m
        (exteriorPower.ιMulti R n a ⊗ₜ[R] exteriorPower.ιMulti R m b) =
      exteriorPower.ιMulti R (n + m)
        (Fin.append (LinearMap.inl R K Q ∘ a) (LinearMap.inr R K Q ∘ b)) := by
  rw [productDeterminantMap, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti]
  apply Subtype.ext
  simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- The map from the determinant lines of the successive terms to the
determinant line of the middle term induced by a chosen splitting. -/
def splitDeterminantLineMap (n m : ℕ) (e : M ≃ₗ[R] K × Q) :
    (⋀[R]^n K) ⊗[R] (⋀[R]^m Q) →ₗ[R] ⋀[R]^(n + m) M :=
  exteriorPower.map (n + m) e.symm.toLinearMap ∘ₗ productDeterminantMap n m

theorem splitDeterminantLineMap_ιMulti_tmul {n m : ℕ} (e : M ≃ₗ[R] K × Q)
    (a : Fin n → K) (b : Fin m → Q) :
    splitDeterminantLineMap n m e
        (exteriorPower.ιMulti R n a ⊗ₜ[R] exteriorPower.ιMulti R m b) =
      exteriorPower.ιMulti R (n + m)
        (e.symm ∘ Fin.append (LinearMap.inl R K Q ∘ a) (LinearMap.inr R K Q ∘ b)) := by
  rw [splitDeterminantLineMap, LinearMap.comp_apply, productDeterminantMap_ιMulti_tmul,
    exteriorPower.map_apply_ιMulti]
  rfl

private def splitBasis {n m : ℕ} (bK : Basis (Fin n) R K) (bQ : Basis (Fin m) R Q)
    (e : M ≃ₗ[R] K × Q) : Basis (Fin (n + m)) R M :=
  ((bK.prod bQ).reindex finSumFinEquiv).map e.symm

private theorem splitBasis_eq_append {n m : ℕ} (bK : Basis (Fin n) R K) (bQ : Basis (Fin m) R Q)
    (e : M ≃ₗ[R] K × Q) :
    ⇑(splitBasis bK bQ e) =
      e.symm ∘ Fin.append (LinearMap.inl R K Q ∘ bK) (LinearMap.inr R K Q ∘ bQ) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [splitBasis, Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd]
  · simp [splitBasis, Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd]

/-- A splitting identifies the tensor product of the two determinant lines
with the determinant line of the middle term. -/
def splitDeterminantLineEquiv {n m : ℕ} (bK : Basis (Fin n) R K) (bQ : Basis (Fin m) R Q)
    (e : M ≃ₗ[R] K × Q) :
    (⋀[R]^n K) ⊗[R] (⋀[R]^m Q) ≃ₗ[R] ⋀[R]^(n + m) M :=
  LinearEquiv.ofBijective (splitDeterminantLineMap n m e) (by
    let B := (topExteriorBasis bK).tensorProduct (topExteriorBasis bQ)
    let C := topExteriorBasis (splitBasis bK bQ e)
    let eUnit : Unit × Unit ≃ Unit :=
      Equiv.ofBijective (fun _ ↦ ()) ⟨fun x y _ ↦ Subsingleton.elim x y, fun _ ↦ ⟨((), ()), rfl⟩⟩
    let q := B.equiv C eUnit
    have he : q.toLinearMap = splitDeterminantLineMap n m e := by
      apply B.ext
      rintro ⟨⟨⟩, ⟨⟩⟩
      change q (B ((), ())) = splitDeterminantLineMap n m e (B ((), ()))
      rw [show q (B ((), ())) = C () from Basis.equiv_apply _ _ _ _]
      dsimp only [B, C]
      rw [Basis.tensorProduct_apply, topExteriorBasis_apply, topExteriorBasis_apply,
        topExteriorBasis_apply, splitDeterminantLineMap_ιMulti_tmul, splitBasis_eq_append]
    rw [← he]
    exact q.bijective)

@[simp]
theorem splitDeterminantLineEquiv_toLinearMap {n m : ℕ}
    (bK : Basis (Fin n) R K) (bQ : Basis (Fin m) R Q) (e : M ≃ₗ[R] K × Q) :
    (splitDeterminantLineEquiv bK bQ e).toLinearMap = splitDeterminantLineMap n m e := rfl

/-- The split determinant map depends only on the injection and projection,
so it is unchanged by a different choice of section. -/
theorem splitDeterminantLineMap_eq {n m : ℕ} (bK : Basis (Fin n) R K) (bQ : Basis (Fin m) R Q)
    (e e' : M ≃ₗ[R] K × Q)
    (hi : ∀ x, e.symm (x, 0) = e'.symm (x, 0)) (hp : ∀ x, (e x).2 = (e' x).2) :
    splitDeterminantLineMap n m e = splitDeterminantLineMap n m e' := by
  let F := (e.symm.trans e').toLinearMap
  have hd : F.det = 1 := det_splitTransition bK bQ e e' hi hp
  have ht : exteriorPower.map (n + m) F = LinearMap.id := by
    rw [topExteriorMap_eq_det_smul ((bK.prod bQ).reindex finSumFinEquiv), hd, one_smul]
  have he : e.symm.toLinearMap = e'.symm.toLinearMap ∘ₗ F := by
    apply LinearMap.ext
    intro x
    change e.symm x = e'.symm (e' (e.symm x))
    rw [e'.symm_apply_apply]
  have hmap : exteriorPower.map (n + m) e.symm.toLinearMap =
      exteriorPower.map (n + m) e'.symm.toLinearMap := by
    rw [he, exteriorPower.map_comp, ht, LinearMap.comp_id]
  rw [splitDeterminantLineMap, splitDeterminantLineMap, hmap]

/-- Independence of splitting and of the auxiliary bases for the determinant-line equivalence. -/
theorem splitDeterminantLineEquiv_eq {n m : ℕ} (bK bK' : Basis (Fin n) R K)
    (bQ bQ' : Basis (Fin m) R Q) (e e' : M ≃ₗ[R] K × Q)
    (hi : ∀ x, e.symm (x, 0) = e'.symm (x, 0)) (hp : ∀ x, (e x).2 = (e' x).2) :
    splitDeterminantLineEquiv bK bQ e = splitDeterminantLineEquiv bK' bQ' e' := by
  apply LinearEquiv.toLinearMap_injective
  rw [splitDeterminantLineEquiv_toLinearMap, splitDeterminantLineEquiv_toLinearMap]
  exact splitDeterminantLineMap_eq bK bQ e e' hi hp

/-- The evaluation pairing identifies the determinant line of a dual,
tensored with the determinant line of the module, with the coefficient ring. -/
def determinantDualEvaluation {n : ℕ} (b : Basis (Fin n) R M) :
    (⋀[R]^n (Module.Dual R M)) ⊗[R] (⋀[R]^n M) ≃ₗ[R] R :=
  LinearEquiv.ofBijective (TensorProduct.lift (exteriorPower.pairingDual R M n)) (by
    let B := (topExteriorBasis b.dualBasis).tensorProduct (topExteriorBasis b)
    let C := Basis.singleton Unit R
    let eUnit : Unit × Unit ≃ Unit :=
      Equiv.ofBijective (fun _ ↦ ()) ⟨fun x y _ ↦ Subsingleton.elim x y, fun _ ↦ ⟨((), ()), rfl⟩⟩
    let q := B.equiv C eUnit
    have he : q.toLinearMap = TensorProduct.lift (exteriorPower.pairingDual R M n) := by
      apply B.ext
      rintro ⟨⟨⟩, ⟨⟩⟩
      change q (B ((), ())) = TensorProduct.lift _ (B ((), ()))
      rw [show q (B ((), ())) = C () from Basis.equiv_apply _ _ _ _]
      dsimp only [B, C]
      rw [Basis.tensorProduct_apply, topExteriorBasis_apply, topExteriorBasis_apply,
        TensorProduct.lift.tmul, exteriorPower.pairingDual_ιMulti_ιMulti]
      have hMatrix : Matrix.of (fun i j ↦ b.dualBasis j (b i)) = 1 := by
        ext i j
        simp [Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply]
      rw [hMatrix, Matrix.det_one]
      simp
    rw [← he]
    exact q.bijective)

@[simp]
theorem determinantDualEvaluation_toLinearMap {n : ℕ} (b : Basis (Fin n) R M) :
    (determinantDualEvaluation b).toLinearMap = TensorProduct.lift (exteriorPower.pairingDual R M n) :=
  rfl

theorem determinantDualEvaluation_eq {n : ℕ} (b b' : Basis (Fin n) R M) :
    determinantDualEvaluation b = determinantDualEvaluation b' := by
  apply LinearEquiv.toLinearMap_injective
  rfl

/-- Cancel the determinant of the quotient against its dual determinant
in the splitting of the determinant line of the middle term. -/
def splitDeterminantLineCancel {n m : ℕ} (bK : Basis (Fin n) R K) (bQ : Basis (Fin m) R Q)
    (e : M ≃ₗ[R] K × Q) :
    (⋀[R]^(n + m) M) ⊗[R] (⋀[R]^m (Module.Dual R Q)) ≃ₗ[R] ⋀[R]^n K :=
  (TensorProduct.congr (splitDeterminantLineEquiv bK bQ e).symm (LinearEquiv.refl R _)).trans
    ((TensorProduct.assoc R (⋀[R]^n K) (⋀[R]^m Q) (⋀[R]^m (Module.Dual R Q))).trans
      ((TensorProduct.congr (LinearEquiv.refl R _)
        ((TensorProduct.comm R _ _).trans (determinantDualEvaluation bQ))).trans
          (TensorProduct.rid R _)))

theorem splitDeterminantLineCancel_eq {n m : ℕ} (bK bK' : Basis (Fin n) R K)
    (bQ bQ' : Basis (Fin m) R Q) (e e' : M ≃ₗ[R] K × Q)
    (hi : ∀ x, e.symm (x, 0) = e'.symm (x, 0)) (hp : ∀ x, (e x).2 = (e' x).2) :
    splitDeterminantLineCancel bK bQ e = splitDeterminantLineCancel bK' bQ' e' := by
  rw [splitDeterminantLineCancel, splitDeterminantLineCancel,
    splitDeterminantLineEquiv_eq bK bK' bQ bQ' e e' hi hp, determinantDualEvaluation_eq bQ bQ']

/-- For a free rank-one kernel, cancelling the quotient determinant recovers
the kernel itself. -/
def splitQuotientLineEquiv {m : ℕ} (bK : Basis (Fin 1) R K) (bQ : Basis (Fin m) R Q)
    (e : M ≃ₗ[R] K × Q) :
    (⋀[R]^(1 + m) M) ⊗[R] (⋀[R]^m (Module.Dual R Q)) ≃ₗ[R] K :=
  (splitDeterminantLineCancel bK bQ e).trans (exteriorPower.oneEquiv R K)

theorem splitQuotientLineEquiv_eq {m : ℕ} (bK bK' : Basis (Fin 1) R K)
    (bQ bQ' : Basis (Fin m) R Q) (e e' : M ≃ₗ[R] K × Q)
    (hi : ∀ x, e.symm (x, 0) = e'.symm (x, 0)) (hp : ∀ x, (e x).2 = (e' x).2) :
    splitQuotientLineEquiv bK bQ e = splitQuotientLineEquiv bK' bQ' e' := by
  rw [splitQuotientLineEquiv, splitQuotientLineEquiv,
    splitDeterminantLineCancel_eq bK bK' bQ bQ' e e' hi hp]

section Naturality

variable {K' M' Q' : Type*} [AddCommGroup K'] [AddCommGroup M'] [AddCommGroup Q']
  [Module R K'] [Module R M'] [Module R Q']

/-- The wedge of the ordered summands is natural in linear maps on the two summands. -/
theorem productDeterminantMap_natural (n m : ℕ) (u : K →ₗ[R] K') (v : Q →ₗ[R] Q') :
    exteriorPower.map (n + m) (u.prodMap v) ∘ₗ productDeterminantMap n m =
      productDeterminantMap n m ∘ₗ TensorProduct.map (exteriorPower.map n u) (exteriorPower.map m v) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, productDeterminantMap, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply]
  apply Subtype.ext
  simp only [exteriorPower.coe_map, DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, map_mul]
  have hu : (u.prodMap v) ∘ₗ LinearMap.inl R K Q = LinearMap.inl R K' Q' ∘ₗ u := by
    apply LinearMap.ext
    intro k
    simp [LinearMap.prodMap_apply]
  have hv : (u.prodMap v) ∘ₗ LinearMap.inr R K Q = LinearMap.inr R K' Q' ∘ₗ v := by
    apply LinearMap.ext
    intro q
    simp [LinearMap.prodMap_apply]
  have hu' := congrArg (fun g : ExteriorAlgebra R K →ₐ[R] ExteriorAlgebra R (K' × Q') ↦ g x.val)
    (ExteriorAlgebra.map_comp_map (LinearMap.inl R K Q) (u.prodMap v))
  have hv' := congrArg (fun g : ExteriorAlgebra R Q →ₐ[R] ExteriorAlgebra R (K' × Q') ↦ g y.val)
    (ExteriorAlgebra.map_comp_map (LinearMap.inr R K Q) (u.prodMap v))
  rw [hu] at hu'
  rw [hv] at hv'
  simp only [AlgHom.comp_apply] at hu' hv'
  rw [hu', hv']
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

/-- Morphisms compatible with two splittings give the expected commutative
square on the three determinant lines. -/
theorem splitDeterminantLineMap_natural (n m : ℕ)
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (u : K →ₗ[R] K') (f : M →ₗ[R] M') (v : Q →ₗ[R] Q')
    (h : f ∘ₗ e.symm.toLinearMap = e'.symm.toLinearMap ∘ₗ (u.prodMap v)) :
    exteriorPower.map (n + m) f ∘ₗ splitDeterminantLineMap n m e =
      splitDeterminantLineMap n m e' ∘ₗ
        TensorProduct.map (exteriorPower.map n u) (exteriorPower.map m v) := by
  rw [splitDeterminantLineMap, splitDeterminantLineMap, ← LinearMap.comp_assoc,
    ← exteriorPower.map_comp, h, exteriorPower.map_comp, LinearMap.comp_assoc,
    productDeterminantMap_natural, ← LinearMap.comp_assoc]

end Naturality

end QtSelection.Algebra
