import QtSelection.LR.Horn.Spectra.HermitianInertia

/-!
# Hermitian differences on rectangular matrix entries

The map `X ↦ X A - B X` has the pairwise eigenvalue differences of
its two Hermitian coefficients. Both the matrix action and its inertia
count are stated in the coordinates used by Schur variations.
-/

noncomputable section

open scoped Matrix Kronecker

namespace QtSelection.LR.Horn

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {p q : ℕ}

private def sylvesterProduct (A : Square p) (B : Square q) :
    Matrix (Fin p × Fin q) (Fin p × Fin q) ℂ :=
  Aᵀ ⊗ₖ (1 : Square q) - (1 : Square p) ⊗ₖ B

/-- The Hermitian matrix acting by right multiplication by `A` minus
left multiplication by `B` on the rectangular entries. -/
def sylvesterDifference (A : Square p) (B : Square q) : Square (p*q) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (sylvesterProduct A B)

private theorem sylvesterProduct_isHermitian {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (sylvesterProduct A B).IsHermitian := by
  unfold sylvesterProduct Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    hA.transpose.eq, hB.eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]

theorem sylvesterDifference_isHermitian {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (sylvesterDifference A B).IsHermitian :=
  (sylvesterProduct_isHermitian hA hB).submatrix _

theorem sylvesterDifference_add (A C : Square p) (B D : Square q) :
    sylvesterDifference (A+C) (B+D) = sylvesterDifference A B + sylvesterDifference C D := by
  change Matrix.reindex finProdFinEquiv finProdFinEquiv (sylvesterProduct (A+C) (B+D)) =
    Matrix.reindex finProdFinEquiv finProdFinEquiv (sylvesterProduct A B +
      sylvesterProduct C D)
  congr 1
  simp only [sylvesterProduct, Matrix.transpose_add, Matrix.add_kronecker, Matrix.kronecker_add]
  abel

/-- The column of all rectangular entries in the order used by the
Sylvester difference matrix. -/
def sylvesterColumn (X : Matrix (Fin q) (Fin p) ℂ) : Matrix (Fin (p*q)) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ X.vec (finProdFinEquiv.symm i)

def sylvesterRect (u : Matrix (Fin (p*q)) (Fin 1) ℂ) : Matrix (Fin q) (Fin p) ℂ :=
  Matrix.of fun i j ↦ u (finProdFinEquiv (j,i)) 0

@[simp]
theorem sylvesterRect_column (X : Matrix (Fin q) (Fin p) ℂ) :
    sylvesterRect (sylvesterColumn X) = X := by
  ext i j
  simp only [sylvesterRect, sylvesterColumn, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.vec]

@[simp]
theorem sylvesterColumn_rect (u : Matrix (Fin (p*q)) (Fin 1) ℂ) :
    sylvesterColumn (sylvesterRect u) = u := by
  ext i j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  change u (finProdFinEquiv (finProdFinEquiv.symm i)) 0 = u i 0
  rw [Equiv.apply_symm_apply]

theorem sylvesterColumn_injective :
    Function.Injective (sylvesterColumn : Matrix (Fin q) (Fin p) ℂ → _) := by
  intro X Y h
  simpa only [sylvesterRect_column] using congrArg sylvesterRect h

theorem sylvesterDifference_mul_column (A : Square p) (B : Square q)
    (X : Matrix (Fin q) (Fin p) ℂ) :
    sylvesterDifference A B * sylvesterColumn X = sylvesterColumn (X*A-B*X) := by
  have hAct : sylvesterProduct A B *ᵥ X.vec = (X*A-B*X).vec := by
    rw [sylvesterProduct, Matrix.sub_mulVec, Matrix.kronecker_mulVec_vec,
      Matrix.transpose_transpose, Matrix.one_mul, ← Matrix.vec_mul_eq_mulVec, Matrix.vec_sub]
  ext i j
  change ∑ k : Fin (p*q), (sylvesterProduct A B) (finProdFinEquiv.symm i)
      (finProdFinEquiv.symm k) * X.vec (finProdFinEquiv.symm k) =
    (X*A-B*X).vec (finProdFinEquiv.symm i)
  rw [← finProdFinEquiv.sum_comp (fun k : Fin (p*q) ↦
    (sylvesterProduct A B) (finProdFinEquiv.symm i) (finProdFinEquiv.symm k) *
      X.vec (finProdFinEquiv.symm k))]
  simp only [Equiv.symm_apply_apply]
  exact congrFun hAct _

theorem sylvesterColumn_conjTranspose_mul (X Y : Matrix (Fin q) (Fin p) ℂ) :
    ((sylvesterColumn X)ᴴ*sylvesterColumn Y) 0 0 = (Xᴴ*Y).trace := by
  change (∑ k : Fin (p*q), star (X.vec (finProdFinEquiv.symm k)) *
    Y.vec (finProdFinEquiv.symm k)) = _
  rw [← finProdFinEquiv.sum_comp (fun k : Fin (p*q) ↦
    star (X.vec (finProdFinEquiv.symm k)) * Y.vec (finProdFinEquiv.symm k))]
  simp only [Equiv.symm_apply_apply]
  exact Matrix.star_vec_dotProduct_vec X Y

private theorem inertiaCount_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (d : ι → ℝ) (hD : (Matrix.diagonal fun i ↦ (d i : ℂ)).IsHermitian) :
    inertiaCount ε hD = (Finset.univ.filter fun k ↦ 0 < ε*d k).card := by
  classical
  rw [inertiaCount_eq_card_roots]
  have hR : (Matrix.diagonal fun i ↦ (d i : ℂ)).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (d i : ℂ)) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hR, Multiset.filter_map, Multiset.card_map]
  rfl

/-- The inertia of a Sylvester difference counts signed pairwise
differences of the ordered spectra of its two coefficients. -/
theorem inertiaCount_sylvesterDifference (ε : ℝ) {A : Square p} {B : Square q}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    inertiaCount ε (sylvesterDifference_isHermitian hA hB) =
      (Finset.univ.filter fun k : Fin p × Fin q ↦
        0 < ε*(sortedSpectrum hA k.1 - sortedSpectrum hB k.2)).card := by
  classical
  let hAt := hA.transpose
  let U := hAt.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let W := U.val ⊗ₖ V.val
  let d (k : Fin p × Fin q) := hAt.eigenvalues k.1 - hB.eigenvalues k.2
  let E := Matrix.diagonal fun k ↦ (d k : ℂ)
  let DA := Matrix.diagonal fun k ↦ (hAt.eigenvalues k : ℂ)
  let DB := Matrix.diagonal fun k ↦ (hB.eigenvalues k : ℂ)
  have hW : Wᴴ*W = 1 := by
    change (U.val ⊗ₖ V.val)ᴴ*(U.val ⊗ₖ V.val) = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      show U.valᴴ*U.val = 1 from Unitary.coe_star_mul_self U,
      show V.valᴴ*V.val = 1 from Unitary.coe_star_mul_self V, Matrix.one_kronecker_one]
  have hDA := hAt.spectral_theorem
  have hDB := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hDA hDB
  change Aᵀ = U.val*DA*U.valᴴ at hDA
  change B = V.val*DB*V.valᴴ at hDB
  have hE : E = DA ⊗ₖ (1 : Square q) - (1 : Square p) ⊗ₖ DB := by
    change Matrix.diagonal (fun k ↦ (d k : ℂ)) =
      Matrix.diagonal _ ⊗ₖ Matrix.diagonal _ - Matrix.diagonal _ ⊗ₖ Matrix.diagonal _
    rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_sub]
    congr 1
    funext k
    simp [d, Complex.ofReal_sub]
  have he : W*E*Wᴴ = sylvesterProduct A B := by
    rw [hE]
    change (U.val ⊗ₖ V.val) * (DA ⊗ₖ 1 - 1 ⊗ₖ DB) * (U.val ⊗ₖ V.val)ᴴ =
      sylvesterProduct A B
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_kronecker]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [show U.val*U.valᴴ = 1 from Unitary.coe_mul_star_self U,
      show V.val*V.valᴴ = 1 from Unitary.coe_mul_star_self V]
    change (U.val*DA*U.valᴴ) ⊗ₖ 1 - 1 ⊗ₖ (V.val*DB*V.valᴴ) = _
    rw [← hDA, ← hDB]
    rfl
  have hEPoly : (sylvesterDifference A B).charpoly = E.charpoly := by
    rw [sylvesterDifference, Matrix.charpoly_reindex, ← he, Matrix.charpoly_mul_comm, ← mul_assoc, hW, one_mul]
  have hEH : E.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [isSelfAdjoint_iff]
  rw [inertiaCount_eq_card_roots, hEPoly, ← inertiaCount_eq_card_roots ε hEH,
    inertiaCount_diagonal ε d hEH]
  have hSort : sortedSpectrum hAt = sortedSpectrum hA :=
    sortedSpectrum_eq_of_charpoly_eq hAt hA (Matrix.charpoly_transpose A)
  rw [← hSort]
  simp only [sortedSpectrum_eq_comp, Function.comp_apply]
  let e := Equiv.prodCongr (spectrumIndex p) (spectrumIndex q)
  let P (i : Fin p × Fin q) : Prop := 0 < ε*d i
  change (Finset.univ.filter P).card = (Finset.univ.filter fun i ↦ P (e i)).card
  calc
    _ = ((Finset.univ.map e.toEmbedding).filter P).card := by rw [Finset.map_univ_equiv]
    _ = _ := by rw [Finset.filter_map, Finset.card_map]; rfl

end QtSelection.LR.Horn
