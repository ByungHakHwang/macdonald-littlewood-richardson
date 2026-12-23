import QtSelection.LR.SchurCoproduct
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Extracting the two-input row divisibility

A tensor product of the input determinant functionals selects one term
in the Schur coproduct. After the selected row factors clear the
denominator, monicity descends the resulting identity.
-/

noncomputable section

open MvPolynomial TauCeti YoungDiagram Classical
open scoped TensorProduct Polynomial

namespace QtSelection.Geometry.RowPolynomial

section Coproduct

variable {S A B : Type*} [CommRing S] [CommRing A] [CommRing B]
    [Algebra S A] [Algebra S B]
variable {m n : ℕ}

/-- Evaluate the Schur polynomial of a diagram in a finite set of labels. -/
def rowSchurValue (S : Type*) [CommRing S] {A : Type*} [CommRing A] [Algebra S A]
    {m : ℕ} (y : Fin m → A) (shape : YoungDiagram) : A :=
  aeval y (diagramSchurPoly m S shape)

/-- The concatenated input labels, in the tensor product of the input algebras. -/
def rowTensorAlphabet (y : Fin m → A) (z : Fin n → B) : Fin (m + n) → A ⊗[S] B :=
  Fin.addCases ((Algebra.TensorProduct.includeLeft : A →ₐ[S] A ⊗[S] B) ∘ y)
    ((Algebra.TensorProduct.includeRight : B →ₐ[S] A ⊗[S] B) ∘ z)

private theorem schurPoly_fin_eq_diagram {d : ℕ} (k : ℕ) (p : d.Partition) :
    schurPoly (Fin k) S p = diagramSchurPoly k S (ofPartition p) := by
  rw [schurPoly_eq_rename, rename_diagramSchurPoly]

/-- Extend the Schur coproduct from rational coefficients to any rational algebra
and evaluate it on the two input alphabets. -/
theorem rowSchurValue_tensorAlphabet [Algebra ℚ S] (y : Fin m → A) (z : Fin n → B) {d : ℕ}
    (p : d.Partition) :
    rowSchurValue S (rowTensorAlphabet (S := S) y z) (ofPartition p) =
      ∑ ab ∈ Finset.antidiagonal d, ∑ l : ab.1.Partition, ∑ r : ab.2.Partition,
        LR.coefficient (ofPartition l) (ofPartition r) (ofPartition p) •
          (rowSchurValue S y (ofPartition l) ⊗ₜ[S] rowSchurValue S z (ofPartition r)) := by
  have h := congrArg (MvPolynomial.map (algebraMap ℚ S)) (LR.schurPoly_coproduct ℚ m n d p)
  simp only [map_schurPoly, map_sum, map_nsmul, map_mul, map_rename] at h
  rw [rowSchurValue, ← schurPoly_fin_eq_diagram, h]
  simp only [map_sum, map_nsmul, map_mul]
  apply Finset.sum_congr rfl
  intro ab _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  let yl : A →ₐ[S] A ⊗[S] B := Algebra.TensorProduct.includeLeft
  let zr : B →ₐ[S] A ⊗[S] B := Algebra.TensorProduct.includeRight
  have hyl :
      (aeval (rowTensorAlphabet (S := S) y z)).comp (rename (Fin.castAdd n)) =
        yl.comp (aeval y) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rowTensorAlphabet, yl]
  have hzr :
      (aeval (rowTensorAlphabet (S := S) y z)).comp (rename (Fin.natAdd m)) =
        zr.comp (aeval z) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rowTensorAlphabet, zr]
  rw [← AlgHom.comp_apply, hyl, ← AlgHom.comp_apply, hzr,
    AlgHom.comp_apply, AlgHom.comp_apply, schurPoly_fin_eq_diagram, schurPoly_fin_eq_diagram]
  simp [rowSchurValue, yl, zr, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- The tensor product of two scalar functionals, followed by scalar multiplication. -/
def rowTensorFunctional (φ : A →ₗ[S] S) (ψ : B →ₗ[S] S) : (A ⊗[S] B) →ₗ[S] S :=
  (LinearMap.mul' S S).comp (TensorProduct.map φ ψ)

@[simp] theorem rowTensorFunctional_tmul (φ : A →ₗ[S] S) (ψ : B →ₗ[S] S) (a : A) (b : B) :
    rowTensorFunctional φ ψ (a ⊗ₜ[S] b) = φ a * ψ b := by
  simp [rowTensorFunctional]

private theorem sum_partition_select {d : ℕ} (shape : YoungDiagram)
    (f : YoungDiagram → S) :
    (∑ p : d.Partition, if ofPartition p = shape then f (ofPartition p) else 0) =
      if shape.card = d then f shape else 0 := by
  classical
  split_ifs with hd
  · let p := shape.toPartition hd
    have hp : ofPartition p = shape := ofPartition_toPartition hd
    rw [Finset.sum_eq_single p, hp, ite_eq_left rfl]
    · intro q _ hq
      exact ite_eq_right fun he ↦ hq (ofPartition_injective (he.trans hp.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    intro hp
    exact hd (hp ▸ card_ofPartition p)

/-- The two input functionals extract a single LR coefficient from the tensor
Schur value, allowing the numerator factors to be included inside the functionals. -/
theorem rowTensorFunctional_schurValue [Algebra ℚ S] (φ : A →ₗ[S] S) (ψ : B →ₗ[S] S)
    (y : Fin m → A) (z : Fin n → B) (w : A) (v : B) (left right output : YoungDiagram)
    (a b : S)
    (hleft : ∀ shape, φ (w * rowSchurValue S y shape) = if shape = left then a else 0)
    (hright : ∀ shape, ψ (v * rowSchurValue S z shape) = if shape = right then b else 0)
    (hdeg : output.card = left.card + right.card) :
    rowTensorFunctional φ ψ ((w ⊗ₜ[S] v) * rowSchurValue S
      (rowTensorAlphabet (S := S) y z) output) = LR.coefficient left right output • (a * b) := by
  classical
  have houtput := ofPartition_toPartition (μ := output) rfl
  conv_lhs => rw [← houtput, rowSchurValue_tensorAlphabet]
  simp only [ofPartition_toPartition, Finset.mul_sum, map_sum]
  have hsum (ab : ℕ × ℕ) :
      (∑ l : ab.1.Partition, ∑ r : ab.2.Partition,
        LR.coefficient (ofPartition l) (ofPartition r) output •
          ((if ofPartition l = left then a else 0) * (if ofPartition r = right then b else 0))) =
      if left.card = ab.1 ∧ right.card = ab.2 then
        LR.coefficient left right output • (a * b) else 0 := by
    simp_rw [mul_ite, mul_zero, smul_ite, nsmul_zero]
    conv_lhs =>
      enter [2, l]
      rw [sum_partition_select right (fun r ↦ LR.coefficient (ofPartition l) r output •
        ((if ofPartition l = left then a else 0) * b))]
    by_cases hRight : right.card = ab.2
    · simp only [hRight, ite_true, and_true]
      simp_rw [ite_mul, zero_mul, smul_ite, nsmul_zero]
      exact sum_partition_select left (fun l ↦ LR.coefficient l right output • (a * b))
    · simp [hRight]
  simp only [Algebra.mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    map_nsmul, rowTensorFunctional_tmul, hleft, hright]
  simp only [hsum]
  rw [Finset.sum_eq_single (left.card, right.card)]
  · simp
  · intro ab _ hab
    exact ite_eq_right fun hh ↦ hab (Prod.ext hh.1.symm hh.2.symm)
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr hdeg.symm)).elim

end Coproduct

section Localization

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S]

local notation "U" => (S ⊗[R] A) ⊗[S] (S ⊗[R] B)

/-- Carry the two original input factors to their tensor product after scalar extension. -/
def rowTensorBaseChange : (A ⊗[R] B) →ₐ[R] U :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft : (S ⊗[R] A) →ₐ[S] U).restrictScalars R
      |>.comp Algebra.TensorProduct.includeRight)
    ((Algebra.TensorProduct.includeRight : (S ⊗[R] B) →ₐ[S] U).restrictScalars R
      |>.comp Algebra.TensorProduct.includeRight)
    (fun _ _ ↦ Commute.all _ _)

@[simp] theorem rowTensorBaseChange_tmul (a : A) (b : B) :
    rowTensorBaseChange R A B S (a ⊗ₜ[R] b) =
      ((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] b) := by
  simp [rowTensorBaseChange, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

private theorem rowTensorFunctional_baseChange (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R)
    (t : A ⊗[R] B) :
    rowTensorFunctional (Module.Dual.baseChange S φ) (Module.Dual.baseChange S ψ)
      (rowTensorBaseChange R A B S t) =
      algebraMap R S (rowTensorFunctional φ ψ t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [Algebra.smul_def]

private theorem rowTensorBaseChange_alphabet {m n : ℕ} (y : Fin m → A) (z : Fin n → B) :
    (rowTensorBaseChange R A B S) ∘ rowTensorAlphabet (S := R) y z =
      rowTensorAlphabet (S := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i) (fun j ↦ (1 : S) ⊗ₜ[R] z j) := by
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i <;>
    simp [rowTensorAlphabet, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.one_def]

private theorem rowTensorBaseChange_schurValue {m n : ℕ} (y : Fin m → A) (z : Fin n → B)
    (shape : YoungDiagram) :
    rowTensorBaseChange R A B S (rowSchurValue R (rowTensorAlphabet (S := R) y z) shape) =
      rowSchurValue S
        (rowTensorAlphabet (S := S) (fun i ↦ (1 : S) ⊗ₜ[R] y i) (fun j ↦ (1 : S) ⊗ₜ[R] z j))
        shape := by
  have hAlg :
      (rowTensorBaseChange R A B S).toRingHom.comp (algebraMap R (A ⊗[R] B)) =
        (algebraMap S U).comp (algebraMap R S) := by
    ext r
    exact (rowTensorBaseChange R A B S).commutes r
  change (rowTensorBaseChange R A B S).toRingHom
      (aeval (rowTensorAlphabet (S := R) y z) (diagramSchurPoly (m + n) R shape)) = _
  rw [map_aeval, hAlg, ← MvPolynomial.eval₂Hom_map_hom, map_diagramSchurPoly]
  exact congrArg (fun v ↦ aeval v (diagramSchurPoly (m + n) S shape))
    (rowTensorBaseChange_alphabet R A B S y z)

end BaseChange

variable (S : Type*) [CommRing S] [Algebra R S] [Algebra R[X] S]
    [IsScalarTower R R[X] S]

local notation "T" => A ⊗[R] B
local notation "U" => (S ⊗[R] A) ⊗[S] (S ⊗[R] B)
local notation "iS" => (algebraMap R[X] S)
local notation "u" => (iS (Polynomial.X : R[X]))

/-- Substitute the localized indeterminate after extending the input coefficients. -/
def rowTensorLocalization : T[X] →+* U :=
  Polynomial.eval₂RingHom (rowTensorBaseChange R A B S).toRingHom (algebraMap S U u)

private theorem rowTensorLocalization_scalar (p : R[X]) :
    rowTensorLocalization R A B S (p.map (algebraMap R T)) = (algebraMap S U) (iS p) := by
  have h : (rowTensorLocalization R A B S).comp (Polynomial.mapRingHom (algebraMap R T)) =
      (algebraMap S U).comp iS := by
    apply Polynomial.ringHom_ext
    · intro a
      change rowTensorLocalization R A B S ((Polynomial.C a).map (algebraMap R T)) =
        algebraMap S U (iS (Polynomial.C a))
      rw [Polynomial.map_C]
      simp only [rowTensorLocalization, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe]
      calc
        _ = algebraMap R U a := (rowTensorBaseChange R A B S).commutes a
        _ = algebraMap S U (algebraMap R S a) := IsScalarTower.algebraMap_apply R S U a
        _ = _ := congrArg (algebraMap S U) (IsScalarTower.algebraMap_apply R R[X] S a)
    · simp [rowTensorLocalization]
  exact DFunLike.congr_fun h p

private theorem rowTensorLocalization_functional (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R)
    (Xi : T[X]) :
    ∃ p : R[X], rowTensorFunctional (Module.Dual.baseChange S φ) (Module.Dual.baseChange S ψ)
      (rowTensorLocalization R A B S Xi) = iS p := by
  refine ⟨∑ k ∈ Xi.support, Polynomial.monomial k (rowTensorFunctional φ ψ (Xi.coeff k)), ?_⟩
  conv_lhs => rw [← Xi.sum_monomial_eq, Polynomial.sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [rowTensorLocalization, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← map_pow]
  rw [mul_comm, ← Algebra.smul_def, map_smul, rowTensorFunctional_baseChange, smul_eq_mul,
    mul_comm, IsScalarTower.algebraMap_apply R R[X] S, ← map_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  rfl

/-- The selected horizontal factors after adjoining the localized indeterminate. -/
def rowLocalizedDenominator {m : ℕ} (x : Fin m → A) : S ⊗[R] A :=
  ∏ i, (algebraMap S (S ⊗[R] A) u - ((1 : S) ⊗ₜ[R] x i))

omit [IsScalarTower R R[X] S] in
private theorem rowTensorLocalization_denominator {m n : ℕ} (x : Fin m → A) (z : Fin n → B) :
    rowTensorLocalization R A B S (∏ i, (Polynomial.X -
        Polynomial.C (rowTensorAlphabet (S := R) x z i))) =
      rowLocalizedDenominator R A S x ⊗ₜ[S] rowLocalizedDenominator R B S z := by
  let xl (i : Fin m) : S ⊗[R] A := (1 : S) ⊗ₜ[R] x i
  let zr (j : Fin n) : S ⊗[R] B := (1 : S) ⊗ₜ[R] z j
  let inclL : (S ⊗[R] A) →ₐ[S] U := Algebra.TensorProduct.includeLeft
  let inclR : (S ⊗[R] B) →ₐ[S] U := Algebra.TensorProduct.includeRight
  have heval (i : Fin (m + n)) :
      rowTensorLocalization R A B S (Polynomial.X -
        Polynomial.C (rowTensorAlphabet (S := R) x z i)) =
        algebraMap S U u - rowTensorAlphabet (S := S) xl zr i := by
    rw [map_sub]
    simp only [rowTensorLocalization, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe]
    exact congrArg (fun f : Fin (m+n) → U ↦ algebraMap S U u - f i)
      (rowTensorBaseChange_alphabet R A B S x z)
  have hleft : (∏ i : Fin m, (algebraMap S U u -
      rowTensorAlphabet (S := S) xl zr (Fin.castAdd n i))) =
        inclL (rowLocalizedDenominator R A S x) := by
    simp only [rowLocalizedDenominator, map_prod, map_sub, AlgHom.commutes,
      rowTensorAlphabet, Fin.addCases_left, Function.comp_apply, inclL, xl]
  have hright : (∏ j : Fin n, (algebraMap S U u -
      rowTensorAlphabet (S := S) xl zr (Fin.natAdd m j))) =
        inclR (rowLocalizedDenominator R B S z) := by
    simp only [rowLocalizedDenominator, map_prod, map_sub, AlgHom.commutes,
      rowTensorAlphabet, Fin.addCases_right, Function.comp_apply, inclR, zr]
  simp only [map_prod, heval]
  rw [Fin.prod_univ_add, hleft, hright]
  simp [inclL, inclR, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- The particle polynomial identity and the two one-block alternation
identities imply divisibility by the two sets of input row factors. The
coefficient ring may be any rational algebra, including a nonreduced one. -/
theorem dvd_rowProducts_of_tensor_alternation [Algebra ℚ R]
    (Δ : R[X]) (hΔ : Δ.Monic) [IsLocalization.Away Δ S]
    (inputLeft inputRight outputPoly : R[X])
    (left right output : YoungDiagram) (hc : 0 < LR.coefficient left right output)
    {m n : ℕ} (x1 y1 : Fin m → A) (x2 y2 : Fin n → B)
    (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R) (w : S ⊗[R] A) (v : S ⊗[R] B)
    (hw : w * rowLocalizedDenominator R A S x1 = 1)
    (hv : v * rowLocalizedDenominator R B S x2 = 1)
    (a b : S) (signLeft signRight : Rˣ)
    (ha : iS inputLeft * a = algebraMap R S (signLeft : R))
    (hb : iS inputRight * b = algebraMap R S (signRight : R))
    (hleft : ∀ shape, Module.Dual.baseChange S φ
      (w * rowSchurValue S (fun i ↦ (1 : S) ⊗ₜ[R] y1 i) shape) =
        if shape = left then a else 0)
    (hright : ∀ shape, Module.Dual.baseChange S ψ
      (v * rowSchurValue S (fun i ↦ (1 : S) ⊗ₜ[R] y2 i) shape) =
        if shape = right then b else 0)
    (Xi : T[X])
    (hXi : Xi * (∏ i : Fin (m + n), (Polynomial.X -
      Polynomial.C (rowTensorAlphabet (S := R) x1 x2 i))) =
        outputPoly.map (algebraMap R T) *
          Polynomial.C (rowSchurValue R (rowTensorAlphabet (S := R) y1 y2) output)) :
    inputLeft * inputRight ∣ outputPoly := by
  let _ : Algebra ℚ S := ((algebraMap R S).comp (algebraMap ℚ R)).toAlgebra
  have hdeg : output.card = left.card + right.card := by
    by_contra h
    exact (Nat.ne_of_gt hc) (LR.coefficient_eq_zero_of_card_ne h)
  let loc := rowTensorLocalization R A B S
  let Y1 (i : Fin m) : S ⊗[R] A := (1 : S) ⊗ₜ[R] y1 i
  let Y2 (j : Fin n) : S ⊗[R] B := (1 : S) ⊗ₜ[R] y2 j
  let schur := rowSchurValue S (rowTensorAlphabet (S := S) Y1 Y2) output
  have hschur : loc (Polynomial.C (rowSchurValue R (rowTensorAlphabet (S := R) y1 y2) output)) =
      schur := by
    simp only [loc, rowTensorLocalization, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      AlgHom.toRingHom_eq_coe]
    exact rowTensorBaseChange_schurValue R A B S y1 y2 output
  have hloc := congrArg loc hXi
  simp only [map_mul, rowTensorLocalization_denominator, rowTensorLocalization_scalar, hschur,
    loc] at hloc
  have hinv : (w ⊗ₜ[S] v) * (rowLocalizedDenominator R A S x1 ⊗ₜ[S]
      rowLocalizedDenominator R B S x2) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hw, hv, ← Algebra.TensorProduct.one_def]
  have hXiLoc :
      loc Xi = algebraMap S U (iS outputPoly) * ((w ⊗ₜ[S] v) * schur) := by
    calc
      _ = (w ⊗ₜ[S] v) * (loc Xi * (rowLocalizedDenominator R A S x1 ⊗ₜ[S]
          rowLocalizedDenominator R B S x2)) := by rw [mul_left_comm, hinv, mul_one]
      _ = _ := by rw [hloc, mul_left_comm]
  obtain ⟨p, hp⟩ := rowTensorLocalization_functional R A B S φ ψ Xi
  rw [show rowTensorLocalization R A B S Xi = loc Xi from rfl, hXiLoc,
    ← Algebra.smul_def, map_smul, smul_eq_mul,
    rowTensorFunctional_schurValue _ _ Y1 Y2 w v left right output a b hleft hright hdeg] at hp
  have hRat : IsUnit (LR.coefficient left right output : ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))
  have hCoeff : IsUnit (LR.coefficient left right output : R) := by
    simpa only [map_natCast] using hRat.map (algebraMap ℚ R)
  let ε := (LR.coefficient left right output : R) * (signLeft : R) * (signRight : R)
  have hε : IsUnit ε := (hCoeff.mul signLeft.isUnit).mul signRight.isUnit
  have hid : iS ((inputLeft * inputRight) * p) = iS (Polynomial.C ε * outputPoly) := by
    rw [map_mul, map_mul, ← hp, nsmul_eq_mul, map_mul, ← show algebraMap R R[X] ε =
      Polynomial.C ε from rfl, ← IsScalarTower.algebraMap_apply R R[X] S]
    dsimp only [ε]
    rw [map_mul, map_mul, map_natCast, ← ha, ← hb]
    ring
  have hEq := (IsLocalization.injective S
    (Submonoid.powers_le.mpr hΔ.mem_nonZeroDivisors)) hid
  apply (hε.map Polynomial.C).dvd_mul_left.mp
  rw [← hEq]
  exact dvd_mul_right _ _

end Localization

end QtSelection.Geometry.RowPolynomial
