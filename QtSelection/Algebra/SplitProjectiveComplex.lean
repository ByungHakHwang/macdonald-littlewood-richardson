import QtSelection.Algebra.SplitProjectiveDeterminant

/-!
# Determinants of split complexes with projective cohomology
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

variable {R P K I V W H : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
  [AddCommGroup I] [Module R I] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
  [Module.Finite R K] [Module.Projective R K]
  [Module.Finite R I] [Module.Projective R I]
  [Module.Finite R H] [Module.Projective R H]
  {p k i v w h : ℕ}

section Degrees

variable {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {n m : ℕ}

private def degreeEquiv (e : n = m) :
    ⋀[R]^n A ≃ₗ[R] ⋀[R]^m A := by
  subst m
  exact LinearEquiv.refl R _

/-- Change exterior degree along the equality in a determinant sequence. -/
abbrev projectiveExteriorDegreeIso (e : n = m) : ⋀[R]^n A ≃ₗ[R] ⋀[R]^m A := degreeEquiv e

/-- The change of exterior degree along an equality commutes with linear maps. -/
theorem splitProjectiveDegreeEquiv_natural (e : n = m) (f : A →ₗ[R] B) (x : ⋀[R]^n A) :
    degreeEquiv e (exteriorPower.map n f x) = exteriorPower.map m f (degreeEquiv e x) := by
  subst m
  rfl

/-- The same transport commutes with maps between varying coefficient rings. -/
theorem splitProjectiveDegreeEquiv_coefficient {S N : Type*} [CommRing S]
    [AddCommGroup N] [Module S N] (f : (i : ℕ) → (⋀[R]^i A) → (⋀[S]^i N))
    (e : n = m) (x : ⋀[R]^n A) : degreeEquiv e (f n x) = f m (degreeEquiv e x) := by
  subst m
  rfl

end Degrees

/-- A finite basis computes the rank at each prime. -/
theorem rankAtStalk_of_finBasis {A : Type*} [AddCommGroup A] [Module R A] {n : ℕ}
    (b : Basis (Fin n) R A) (x : PrimeSpectrum R) :
    Module.rankAtStalk A x = n := by
  let _ : Nontrivial R := x.nontrivial
  let _ : Module.Free R A := Module.Free.of_basis b
  rw [Module.rankAtStalk_eq_finrank_of_free]
  simp [Module.finrank_eq_card_basis b]

/-- The determinant calculation for the moment, test, and gauge
sequences with finite projective moving terms of constant rank. -/
def splitProjectiveComplexDeterminant
    (bP : Basis (Fin p) R P) (bV : Basis (Fin v) R V) (bW : Basis (Fin w) R W)
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = k)
    (hI : ∀ x : PrimeSpectrum R, Module.rankAtStalk I x = i)
    (hH : ∀ x : PrimeSpectrum R, Module.rankAtStalk H x = h)
    (hm : k + i = p + p) (ht : i + (w + 1) = p) (hg : p + h = k + v)
    (moment : (P × P) ≃ₗ[R] K × I) (test : P ≃ₗ[R] I × (Dual R W × R))
    (gauge : (K × V) ≃ₗ[R] P × H) :
    ⋀[R]^h H ≃ₗ[R] (⋀[R]^v V) ⊗[R] (⋀[R]^w (Dual R W)) := by
  let bR := Basis.singleton (Fin 1) R
  let bTest := (bW.dualBasis.prod bR).reindex finSumFinEquiv
  let _ : Module.Finite R P := Module.Finite.of_basis bP
  let _ : Module.Projective R P := Module.Projective.of_basis bP
  let _ : Module.Finite R V := Module.Finite.of_basis bV
  let _ : Module.Projective R V := Module.Projective.of_basis bV
  let _ : Module.Finite R (Dual R W × R) := Module.Finite.of_basis bTest
  let _ : Module.Projective R (Dual R W × R) := Module.Projective.of_basis bTest
  let f := splitProjectiveDeterminantEquiv moment hK hI ≪≫ₗ degreeEquiv hm ≪≫ₗ
    (splitDeterminantLineEquiv bP bP (LinearEquiv.refl R _)).symm
  let g := (TensorProduct.rid R _).symm.lTensor (⋀[R]^i I) ≪≫ₗ
    ((exteriorPower.oneEquiv R R).symm.lTensor (⋀[R]^w (Dual R W))).lTensor (⋀[R]^i I) ≪≫ₗ
    (splitDeterminantLineEquiv bW.dualBasis bR (LinearEquiv.refl R _)).lTensor (⋀[R]^i I) ≪≫ₗ
    splitProjectiveDeterminantEquiv test hI (rankAtStalk_of_finBasis bTest) ≪≫ₗ degreeEquiv ht
  let a := splitProjectiveDeterminantEquiv gauge (rankAtStalk_of_finBasis bP) hH ≪≫ₗ
    degreeEquiv hg ≪≫ₗ
    (splitProjectiveDeterminantEquiv (LinearEquiv.refl R _) hK (rankAtStalk_of_finBasis bV)).symm
  exact splitComplexDeterminantFromLines bP f g a

end QtSelection.Algebra
