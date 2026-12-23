import QtSelection.Algebra.SplitDeterminantLine
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Contraction

/-!
# Determinant of the middle cohomology of a split matrix complex

The three splittings are ordered as kernel then image, image then cokernel,
and gauge directions then cohomology. The scalar summand in the cokernel is
removed by evaluation in degree one.
-/

noncomputable section

namespace QtSelection.Algebra

open Module
open scoped TensorProduct

section Cancellation

variable {R P A B : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]

/-- Cancel a common determinant line on the left of a linear equivalence. -/
def cancelDeterminantLeft {p : ℕ} (b : Basis (Fin p) R P)
    (e : (⋀[R]^p P) ⊗[R] A ≃ₗ[R] (⋀[R]^p P) ⊗[R] B) : A ≃ₗ[R] B :=
  (TensorProduct.lid R A).symm ≪≫ₗ
    (determinantDualEvaluation b).symm.rTensor A ≪≫ₗ
    TensorProduct.assoc R _ _ _ ≪≫ₗ
    e.lTensor _ ≪≫ₗ
    (TensorProduct.assoc R _ _ _).symm ≪≫ₗ
    (determinantDualEvaluation b).rTensor B ≪≫ₗ
    TensorProduct.lid R B

theorem cancelDeterminantLeft_basis_eq {p : ℕ} (b b' : Basis (Fin p) R P)
    (e : (⋀[R]^p P) ⊗[R] A ≃ₗ[R] (⋀[R]^p P) ⊗[R] B) :
    cancelDeterminantLeft b e = cancelDeterminantLeft b' e := by
  unfold cancelDeterminantLeft
  rw [determinantDualEvaluation_eq b b']

/-- Evaluation gives `1` on a top wedge and the top wedge of its dual basis. -/
theorem determinantDualEvaluation_basis_tmul {p : ℕ} (b : Basis (Fin p) R P) :
    determinantDualEvaluation b ((topExteriorBasis b.dualBasis) () ⊗ₜ[R] (topExteriorBasis b) ()) = 1 := by
  change TensorProduct.lift (exteriorPower.pairingDual R P p) _ = 1
  rw [topExteriorBasis_apply, topExteriorBasis_apply, TensorProduct.lift.tmul,
    exteriorPower.pairingDual_ιMulti_ιMulti]
  have hM : Matrix.of (fun i j ↦ b.dualBasis j (b i)) = 1 := by
    ext i j
    simp [Basis.coord_apply, Matrix.one_apply, Finsupp.single_apply]
  rw [hM, Matrix.det_one]

/-- Cancelling a determinant factor takes the normalized top-wedge formula
to the corresponding map on the remaining factors. -/
theorem cancelDeterminantLeft_apply {p : ℕ} (b : Basis (Fin p) R P)
    (e : (⋀[R]^p P) ⊗[R] A ≃ₗ[R] (⋀[R]^p P) ⊗[R] B) (a : A) (c : B)
    (h : e ((topExteriorBasis b) () ⊗ₜ[R] a) = (topExteriorBasis b) () ⊗ₜ[R] c) :
    cancelDeterminantLeft b e a = c := by
  have hInv : (determinantDualEvaluation b).symm (1 : R) =
      (topExteriorBasis b.dualBasis) () ⊗ₜ[R] (topExteriorBasis b) () :=
    (LinearEquiv.symm_apply_eq _).mpr (determinantDualEvaluation_basis_tmul b).symm
  simp only [cancelDeterminantLeft, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    LinearEquiv.rTensor_tmul, hInv, TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul, h,
    TensorProduct.assoc_symm_tmul, determinantDualEvaluation_basis_tmul, TensorProduct.lid_tmul, one_smul]

end Cancellation

section Rank

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {a b : ℕ}

private def finBasisProduct (bA : Basis (Fin a) R A) (bB : Basis (Fin b) R B) :
    Basis (Fin (a + b)) R (A × B) :=
  (bA.prod bB).reindex finSumFinEquiv

private theorem finBasis_card_eq_of_equiv [Nontrivial R]
    (bA : Basis (Fin a) R A) (bB : Basis (Fin b) R B) (e : A ≃ₗ[R] B) :
    a = b := by
  have ha : Module.finrank R B = a := by
    rw [Module.finrank_eq_card_basis (bA.map e), Fintype.card_fin]
  have hb : Module.finrank R B = b := by
    rw [Module.finrank_eq_card_basis bB, Fintype.card_fin]
  exact ha.symm.trans hb

end Rank

section LineCalculation

variable {R P DK DI DV DW DH : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [AddCommMonoid DK] [Module R DK] [AddCommMonoid DI] [Module R DI]
  [AddCommMonoid DV] [Module R DV] [AddCommMonoid DW] [Module R DW]
  [AddCommMonoid DH] [Module R DH] {p : ℕ}

/-- The determinant calculation at the level of the three split determinant
equivalences. The target retains the order of the framing and dual test factors. -/
def splitComplexDeterminantFromLines (bP : Basis (Fin p) R P)
    (moment : DK ⊗[R] DI ≃ₗ[R] (⋀[R]^p P) ⊗[R] (⋀[R]^p P))
    (test : DI ⊗[R] DW ≃ₗ[R] ⋀[R]^p P)
    (gauge : (⋀[R]^p P) ⊗[R] DH ≃ₗ[R] DK ⊗[R] DV) :
    DH ≃ₗ[R] DV ⊗[R] DW := by
  let momentTest : ((⋀[R]^p P) ⊗[R] DK) ≃ₗ[R] ((⋀[R]^p P) ⊗[R] ((⋀[R]^p P) ⊗[R] DW)) :=
    TensorProduct.comm R _ _ ≪≫ₗ
      test.symm.lTensor DK ≪≫ₗ
      (TensorProduct.assoc R _ _ _).symm ≪≫ₗ
      moment.rTensor DW ≪≫ₗ
      TensorProduct.assoc R _ _ _
  let kernel := cancelDeterminantLeft bP momentTest
  exact cancelDeterminantLeft bP
    (gauge ≪≫ₗ kernel.rTensor DV ≪≫ₗ TensorProduct.assoc R _ _ _ ≪≫ₗ
      (TensorProduct.comm R DW DV).lTensor (⋀[R]^p P))

end LineCalculation

section Duality

variable {R M N H V W : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The exterior power of a finite free dual is the dual of the exterior power
via determinant evaluation. -/
def exteriorDualEquiv [Module.Finite R M] [Module.Free R M] (n : ℕ) :
    ⋀[R]^n (Dual R M) ≃ₗ[R] Dual R (⋀[R]^n M) :=
  LinearEquiv.ofBijective (exteriorPower.pairingDual R M n) (exteriorPower.bijective_pairingDual R M n)

/-- A displayed finite basis supplies the assumptions for exterior duality. -/
def exteriorDualEquivOfBasis {ι : Type*} [Finite ι] (b : Basis ι R M) (n : ℕ) :
    ⋀[R]^n (Dual R M) ≃ₗ[R] Dual R (⋀[R]^n M) :=
  let _ : Module.Finite R M := Module.Finite.of_basis b
  let _ : Module.Free R M := Module.Free.of_basis b
  exteriorDualEquiv n

@[simp]
theorem exteriorDualEquivOfBasis_toLinearMap {ι : Type*} [Finite ι] (b : Basis ι R M) (n : ℕ) :
    (exteriorDualEquivOfBasis b n).toLinearMap = exteriorPower.pairingDual R M n := rfl

theorem exteriorDualEquivOfBasis_eq {ι κ : Type*} [Finite ι] [Finite κ]
    (b : Basis ι R M) (c : Basis κ R M) (n : ℕ) :
    exteriorDualEquivOfBasis b n = exteriorDualEquivOfBasis c n := by
  apply LinearEquiv.toLinearMap_injective
  rfl

/-- The exterior-power functor maps a linear equivalence to a linear equivalence. -/
def exteriorMapEquiv (n : ℕ) (e : M ≃ₗ[R] N) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinearMap (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp]; simp)
    (by rw [← exteriorPower.map_comp]; simp)

/-- For a finite projective first factor the tensor product of the duals
identifies canonically with the dual of the tensor product. -/
def tensorProductDualEquiv [Module.Finite R M] [Module.Projective R M] :
    (Dual R M ⊗[R] Dual R N) ≃ₗ[R] Dual R (M ⊗[R] N) :=
  dualTensorHomEquiv R M (Dual R N) ≪≫ₗ TensorProduct.lift.equiv (RingHom.id R) M N R

theorem tensorProductDualEquiv_tmul [Module.Finite R M] [Module.Projective R M]
    (a : Dual R M) (b : Dual R N) (x : M) (y : N) :
    tensorProductDualEquiv (a ⊗ₜ[R] b) (x ⊗ₜ[R] y) = a x * b y := by
  simp [tensorProductDualEquiv, smul_eq_mul]

end Duality

section Complex

variable {R P K I V W H : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
  [AddCommGroup I] [Module R I] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
  {p k j v w h : ℕ}

private abbrev scalarBasis (R : Type*) [CommRing R] : Basis (Fin 1) R R :=
  Basis.singleton (Fin 1) R

/-- The three splittings give the expected rank of the middle cohomology. -/
theorem splitComplex_rank [Nontrivial R]
    (bP : Basis (Fin p) R P) (bK : Basis (Fin k) R K) (bI : Basis (Fin j) R I)
    (bV : Basis (Fin v) R V) (bW : Basis (Fin w) R W) (bH : Basis (Fin h) R H)
    (moment : (P × P) ≃ₗ[R] (K × I)) (test : P ≃ₗ[R] I × (Dual R W × R))
    (gauge : (K × V) ≃ₗ[R] (P × H)) :
    h = v + w + 1 := by
  have hm := finBasis_card_eq_of_equiv (finBasisProduct bP bP) (finBasisProduct bK bI) moment
  have ht := finBasis_card_eq_of_equiv bP
    (finBasisProduct bI (finBasisProduct bW.dualBasis (scalarBasis R))) test
  have hg := finBasis_card_eq_of_equiv (finBasisProduct bK bV) (finBasisProduct bP bH) gauge
  omega

section Local

variable [IsLocalRing R]
  [Module.Free R P] [Module.Finite R P] [Module.Free R V] [Module.Finite R V]

private theorem finiteFree_first_of_equiv {A B C : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    [Module.Finite R A] [Module.Projective R A] (e : A ≃ₗ[R] B × C) :
    Module.Finite R B ∧ Module.Free R B := by
  let i := e.symm.toLinearMap.comp (LinearMap.inl R B C)
  let p := (LinearMap.fst R B C).comp e.toLinearMap
  have hpi : p.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro b
    change (e (e.symm (b, 0))).1 = b
    rw [e.apply_symm_apply]
  let _ : Module.Finite R B := Module.Finite.of_surjective p
    (fun b ↦ ⟨i b, DFunLike.congr_fun hpi b⟩)
  let _ : Module.Projective R B := Module.Projective.of_split i p hpi
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

private def splitComplexLocalBases
    (moment : (P × P) ≃ₗ[R] (K × I)) (test : P ≃ₗ[R] I × (Dual R W × R))
    (gauge : (K × V) ≃ₗ[R] (P × H)) :
    Basis (Fin (Module.finrank R K)) R K ×
      Basis (Fin (Module.finrank R I)) R I × Basis (Fin (Module.finrank R H)) R H := by
  let bPP := finBasisProduct (Module.finBasis R P) (Module.finBasis R P)
  let _ : Module.Finite R (P × P) := Module.Finite.of_basis bPP
  let _ : Module.Projective R (P × P) := Module.Projective.of_basis bPP
  obtain ⟨hKf, hK⟩ := finiteFree_first_of_equiv moment
  let _ : Module.Finite R K := hKf
  let _ : Module.Free R K := hK
  obtain ⟨hIf, hI⟩ := finiteFree_first_of_equiv test
  let _ : Module.Finite R I := hIf
  let _ : Module.Free R I := hI
  let bKV := finBasisProduct (Module.finBasis R K) (Module.finBasis R V)
  let _ : Module.Finite R (K × V) := Module.Finite.of_basis bKV
  let _ : Module.Projective R (K × V) := Module.Projective.of_basis bKV
  obtain ⟨hHf, hH⟩ := finiteFree_first_of_equiv (gauge ≪≫ₗ LinearEquiv.prodComm R P H)
  let _ : Module.Finite R H := hHf
  let _ : Module.Free R H := hH
  exact ⟨Module.finBasis R K, Module.finBasis R I, Module.finBasis R H⟩

variable [Module.Free R W] [Module.Finite R W]

theorem splitComplex_finrank_local
    (moment : (P × P) ≃ₗ[R] (K × I)) (test : P ≃ₗ[R] I × (Dual R W × R))
    (gauge : (K × V) ≃ₗ[R] (P × H)) :
    Module.finrank R H = Module.finrank R V + Module.finrank R W + 1 :=
  let bases := splitComplexLocalBases moment test gauge
  splitComplex_rank (Module.finBasis R P) bases.1 bases.2.1
    (Module.finBasis R V) (Module.finBasis R W) bases.2.2 moment test gauge

end Local

end Complex

end QtSelection.Algebra
