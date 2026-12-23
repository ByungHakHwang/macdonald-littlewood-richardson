import QtSelection.Algebra.SplitProjectiveComplex
import QtSelection.Algebra.SplitProjectiveDeterminantCoefficient

/-!
# Coefficient extension of the determinant of a split projective complex
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

set_option quotPrecheck false
set_option hygiene false
local notation "extMap" => exteriorCoefficientMap (A := A)
local notation "tensorMap" => tensorCoefficientMap (A := A)
set_option hygiene true

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {P K I V W H P' K' I' V' W' H' : Type*}
  [AddCommGroup P] [Module R P] [AddCommGroup K] [Module R K]
  [AddCommGroup I] [Module R I] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
  [AddCommGroup P'] [Module R P'] [Module A P'] [IsScalarTower R A P']
  [AddCommGroup K'] [Module R K'] [Module A K'] [IsScalarTower R A K']
  [AddCommGroup I'] [Module R I'] [Module A I'] [IsScalarTower R A I']
  [AddCommGroup V'] [Module R V'] [Module A V'] [IsScalarTower R A V']
  [AddCommGroup W'] [Module A W']
  [AddCommGroup H'] [Module R H'] [Module A H'] [IsScalarTower R A H']
  [Module.Finite R K] [Module.Projective R K] [Module.Finite A K'] [Module.Projective A K']
  [Module.Finite R I] [Module.Projective R I] [Module.Finite A I'] [Module.Projective A I']
  [Module.Finite R H] [Module.Projective R H] [Module.Finite A H'] [Module.Projective A H']
  {p k i v w h : ℕ}

set_option maxHeartbeats 5200000 in
/-- The projective determinant of the moment, test, and gauge sequences
commutes with coefficient extension. The coefficient maps intertwine the
kernel inclusions and quotient projections of the three sequences. -/
theorem splitProjectiveComplexDeterminant_coefficient_of_exact
    (bP : Basis (Fin p) R P) (bP' : Basis (Fin p) A P')
    (bV : Basis (Fin v) R V) (bV' : Basis (Fin v) A V')
    (bW : Basis (Fin w) R W) (bW' : Basis (Fin w) A W')
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = k)
    (hK' : ∀ x : PrimeSpectrum A, Module.rankAtStalk K' x = k)
    (hI : ∀ x : PrimeSpectrum R, Module.rankAtStalk I x = i)
    (hI' : ∀ x : PrimeSpectrum A, Module.rankAtStalk I' x = i)
    (hH : ∀ x : PrimeSpectrum R, Module.rankAtStalk H x = h)
    (hH' : ∀ x : PrimeSpectrum A, Module.rankAtStalk H' x = h)
    (hm : k + i = p + p) (ht : i + (w + 1) = p) (hg : p + h = k + v)
    (uP : P →ₗ[R] P') (uK : K →ₗ[R] K') (uI : I →ₗ[R] I')
    (uV : V →ₗ[R] V') (uW : Dual R W →ₗ[R] Dual A W') (uH : H →ₗ[R] H')
    (hu : extMap p uP (topExteriorBasis bP ()) = topExteriorBasis bP' ())
    (hPbase : IsBaseChange A uP) (hKbase : IsBaseChange A uK) (hIbase : IsBaseChange A uI)
    (hVbase : IsBaseChange A uV) (hWbase : IsBaseChange A uW) (hHbase : IsBaseChange A uH)
    (moment : (P × P) ≃ₗ[R] K × I) (moment' : (P' × P') ≃ₗ[A] K' × I')
    (test : P ≃ₗ[R] I × (Dual R W × R)) (test' : P' ≃ₗ[A] I' × (Dual A W' × A))
    (gauge : (K × V) ≃ₗ[R] P × H) (gauge' : (K' × V') ≃ₗ[A] P' × H')
    (hm₁ : ∀ z, (uP.prodMap uP) (moment.symm (z, 0)) = moment'.symm (uK z, 0))
    (hm₂ : ∀ z, uI (moment z).2 = (moment' ((uP.prodMap uP) z)).2)
    (ht₁ : ∀ z, uP (test.symm (z, 0)) = test'.symm (uI z, 0))
    (ht₂ : ∀ z, (uW.prodMap (Algebra.linearMap R A)) (test z).2 = (test' (uP z)).2)
    (hg₁ : ∀ z, (uK.prodMap uV) (gauge.symm (z, 0)) = gauge'.symm (uP z, 0))
    (hg₂ : ∀ z, uH (gauge z).2 = (gauge' ((uK.prodMap uV) z)).2)
    (x : ⋀[R]^h H) :
    splitProjectiveComplexDeterminant bP' bV' bW' hK' hI' hH' hm ht hg moment' test' gauge'
      (extMap h uH x) =
    tensorMap (extMap v uV) (extMap w uW)
      (splitProjectiveComplexDeterminant bP bV bW hK hI hH hm ht hg moment test gauge x) := by
  let s := Algebra.linearMap R A
  let uT := uW.prodMap s
  let bR := Basis.singleton (Fin 1) R
  let bA := Basis.singleton (Fin 1) A
  let bT := (bW.dualBasis.prod bR).reindex finSumFinEquiv
  let bT' := (bW'.dualBasis.prod bA).reindex finSumFinEquiv
  let _ : Module.Finite R P := Module.Finite.of_basis bP
  let _ : Module.Projective R P := Module.Projective.of_basis bP
  let _ : Module.Finite A P' := Module.Finite.of_basis bP'
  let _ : Module.Projective A P' := Module.Projective.of_basis bP'
  let _ : Module.Finite R V := Module.Finite.of_basis bV
  let _ : Module.Projective R V := Module.Projective.of_basis bV
  let _ : Module.Finite A V' := Module.Finite.of_basis bV'
  let _ : Module.Projective A V' := Module.Projective.of_basis bV'
  let _ : Module.Finite R (Dual R W × R) := Module.Finite.of_basis bT
  let _ : Module.Projective R (Dual R W × R) := Module.Projective.of_basis bT
  let _ : Module.Finite A (Dual A W' × A) := Module.Finite.of_basis bT'
  let _ : Module.Projective A (Dual A W' × A) := Module.Projective.of_basis bT'
  have hPP (z : P × P) : uP.prodMap uP ((LinearEquiv.refl R (P × P)).symm z) =
      (LinearEquiv.refl A (P' × P')).symm (uP z.1, uP z.2) := rfl
  have hWS (z : Dual R W × R) : uT ((LinearEquiv.refl R (Dual R W × R)).symm z) =
      (LinearEquiv.refl A (Dual A W' × A)).symm (uW z.1, s z.2) := rfl
  have hpre (z : (⋀[R]^i I) ⊗[R] (⋀[R]^w (Dual R W))) :
      ((exteriorPower.oneEquiv A A).symm.lTensor (⋀[A]^w (Dual A W'))).lTensor (⋀[A]^i I')
        (((TensorProduct.rid A _).symm.lTensor (⋀[A]^i I'))
            (tensorMap (extMap i uI) (extMap w uW) z)) =
        tensorMap (extMap i uI) (tensorMap (extMap w uW) (extMap 1 s))
          (((exteriorPower.oneEquiv R R).symm.lTensor (⋀[R]^w (Dual R W))).lTensor (⋀[R]^i I)
            ((TensorProduct.rid R _).symm.lTensor (⋀[R]^i I) z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearEquiv.lTensor_tmul, TensorProduct.rid_symm_apply, tensorCoefficientMap_tmul]
      rw [show extMap 1 s ((exteriorPower.oneEquiv R R).symm (1 : R)) =
        (exteriorPower.oneEquiv A A).symm (1 : A) from exteriorScalarOne_coefficient]
    | add a b ha hb => simp only [map_add, ha, hb]
  unfold splitProjectiveComplexDeterminant
  dsimp only
  refine splitComplexDeterminantFromLines_coefficient bP bP' (extMap p uP) hu
    (extMap k uK) (extMap i uI) (extMap v uV) (extMap w uW) (extMap h uH)
    _ _ _ _ _ _ ?_ ?_ ?_ x
  · intro z
    simp only [LinearEquiv.trans_apply]
    rw [splitProjectiveDeterminantEquiv_coefficient_of_exact moment moment' hK hI hK' hI'
      uK (uP.prodMap uP) uI hKbase (IsBaseChange.prodMap _ _ hPbase hPbase) hIbase hm₁ hm₂,
      splitProjectiveDegreeEquiv_coefficient (fun n y ↦ extMap n (uP.prodMap uP) y),
      splitDeterminantLineEquiv_symm_coefficient bP bP' bP bP' _ _ uP (uP.prodMap uP) uP hPP]
  · intro z
    have hSplit := splitDeterminantLineEquiv_coefficient bW.dualBasis bW'.dualBasis
      bR bA (LinearEquiv.refl R (Dual R W × R)) (LinearEquiv.refl A (Dual A W' × A))
      uW uT s hWS
    simp only [LinearEquiv.trans_apply]
    rw [hpre, tensorCoefficientMap_lTensor (extMap i uI) (tensorMap (extMap w uW) (extMap 1 s))
        (extMap (w + 1) uT) _ _ hSplit]
    erw [splitProjectiveDeterminantEquiv_coefficient_of_exact test test' hI
      (rankAtStalk_of_finBasis bT) hI' (rankAtStalk_of_finBasis bT') uI uP uT hIbase hPbase
      (IsBaseChange.prodMap _ _ hWbase (IsBaseChange.linearMap R A)) ht₁ ht₂]
    exact splitProjectiveDegreeEquiv_coefficient (fun n y ↦ extMap n uP y) ht _
  · intro z
    simp only [LinearEquiv.trans_apply]
    have hKV := IsBaseChange.prodMap _ _ hKbase hVbase
    rw [splitProjectiveDeterminantEquiv_coefficient_of_exact gauge gauge' (rankAtStalk_of_finBasis bP)
      hH (rankAtStalk_of_finBasis bP') hH' uP (uK.prodMap uV) uH hPbase hKV hHbase hg₁ hg₂,
      splitProjectiveDegreeEquiv_coefficient (fun n y ↦ extMap n (uK.prodMap uV) y),
      splitProjectiveDeterminantEquiv_symm_coefficient_of_exact (LinearEquiv.refl R (K × V))
        (LinearEquiv.refl A (K' × V')) hK (rankAtStalk_of_finBasis bV)
        hK' (rankAtStalk_of_finBasis bV') uK (uK.prodMap uV) uV hKbase hKV hVbase
        (fun _ ↦ by simp) (fun _ ↦ rfl)]

end QtSelection.Algebra
