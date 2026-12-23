import QtSelection.Algebra.SplitProjectiveComplex
import QtSelection.Algebra.SplitProjectiveDeterminantExact

/-!
# Naturality of the determinant of a split projective complex
-/

noncomputable section

open Module
open scoped TensorProduct

namespace QtSelection.Algebra

section Split

variable {R K K' Q Q' M M' : Type*} [CommRing R]
  [AddCommGroup K] [Module R K] [AddCommGroup K'] [Module R K']
  [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [Module.Finite R K] [Module.Projective R K] [Module.Finite R K'] [Module.Projective R K']
  [Module.Finite R Q] [Module.Projective R Q] [Module.Finite R Q'] [Module.Projective R Q']
  {n m : ℕ}

/-- Naturality of the inverse determinant isomorphism requires only the
maps of the exact sequence to commute. -/
theorem splitProjectiveDeterminantEquiv_symm_natural_of_exact
    (e : M ≃ₗ[R] K × Q) (e' : M' ≃ₗ[R] K' × Q')
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = n)
    (hQ : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q x = m)
    (hK' : ∀ x : PrimeSpectrum R, Module.rankAtStalk K' x = n)
    (hQ' : ∀ x : PrimeSpectrum R, Module.rankAtStalk Q' x = m)
    (u : K ≃ₗ[R] K') (f : M ≃ₗ[R] M') (v : Q ≃ₗ[R] Q')
    (hi : ∀ z, f (e.symm (z, 0)) = e'.symm (u z, 0))
    (hp : ∀ z, v (e z).2 = (e' (f z)).2)
    (z : ⋀[R]^(n + m) M) :
    (splitProjectiveDeterminantEquiv e' hK' hQ').symm (exteriorPower.map (n + m) f.toLinearMap z) =
      TensorProduct.map (exteriorPower.map n u.toLinearMap) (exteriorPower.map m v.toLinearMap)
        ((splitProjectiveDeterminantEquiv e hK hQ).symm z) := by
  apply (splitProjectiveDeterminantEquiv e' hK' hQ').injective
  rw [LinearEquiv.apply_symm_apply,
    ← splitProjectiveDeterminantEquiv_natural_of_exact e e' hK hQ hK' hQ' u f v hi hp,
    LinearEquiv.apply_symm_apply]

end Split

section Complex

private theorem exteriorMapEquiv_toLinearMap {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (n : ℕ) (e : A ≃ₗ[R] B) :
    (exteriorMapEquiv n e).toLinearMap = exteriorPower.map n e.toLinearMap := rfl

variable {R P P' K K' I I' V V' W W' H H' : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup P'] [Module R P']
  [AddCommGroup K] [Module R K] [AddCommGroup K'] [Module R K']
  [AddCommGroup I] [Module R I] [AddCommGroup I'] [Module R I']
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']
  [Module.Finite R K] [Module.Projective R K] [Module.Finite R K'] [Module.Projective R K']
  [Module.Finite R I] [Module.Projective R I] [Module.Finite R I'] [Module.Projective R I']
  [Module.Finite R H] [Module.Projective R H] [Module.Finite R H'] [Module.Projective R H']
  {p k j v w h : ℕ}

set_option maxHeartbeats 4400000 in
/-- The determinant of a split complex with projective moving terms is
natural under isomorphisms of the three exact sequences. The chosen
sections can vary independently on both sides. -/
theorem splitProjectiveComplexDeterminant_natural_of_exact
    (bP : Basis (Fin p) R P) (bP' : Basis (Fin p) R P')
    (bV : Basis (Fin v) R V) (bV' : Basis (Fin v) R V')
    (bW : Basis (Fin w) R W) (bW' : Basis (Fin w) R W')
    (hK : ∀ x : PrimeSpectrum R, Module.rankAtStalk K x = k)
    (hK' : ∀ x : PrimeSpectrum R, Module.rankAtStalk K' x = k)
    (hI : ∀ x : PrimeSpectrum R, Module.rankAtStalk I x = j)
    (hI' : ∀ x : PrimeSpectrum R, Module.rankAtStalk I' x = j)
    (hH : ∀ x : PrimeSpectrum R, Module.rankAtStalk H x = h)
    (hH' : ∀ x : PrimeSpectrum R, Module.rankAtStalk H' x = h)
    (hm : k + j = p + p) (ht : j + (w + 1) = p) (hg : p + h = k + v)
    (uP : P ≃ₗ[R] P') (uK : K ≃ₗ[R] K') (uI : I ≃ₗ[R] I')
    (uV : V ≃ₗ[R] V') (uW : W ≃ₗ[R] W') (uH : H ≃ₗ[R] H')
    (moment : (P × P) ≃ₗ[R] (K × I)) (moment' : (P' × P') ≃ₗ[R] (K' × I'))
    (test : P ≃ₗ[R] I × (Dual R W × R)) (test' : P' ≃ₗ[R] I' × (Dual R W' × R))
    (gauge : (K × V) ≃ₗ[R] (P × H)) (gauge' : (K' × V') ≃ₗ[R] (P' × H'))
    (hm₁ : ∀ z, (uP.prodCongr uP) (moment.symm (z, 0)) = moment'.symm (uK z, 0))
    (hm₂ : ∀ z, uI (moment z).2 = (moment' ((uP.prodCongr uP) z)).2)
    (ht₁ : ∀ z, uP (test.symm (z, 0)) = test'.symm (uI z, 0))
    (ht₂ : ∀ z, (uW.symm.dualMap.prodCongr (LinearEquiv.refl R R)) (test z).2 = (test' (uP z)).2)
    (hg₁ : ∀ z, (uK.prodCongr uV) (gauge.symm (z, 0)) = gauge'.symm (uP z, 0))
    (hg₂ : ∀ z, uH (gauge z).2 = (gauge' ((uK.prodCongr uV) z)).2)
    (x : ⋀[R]^h H) :
    splitProjectiveComplexDeterminant bP' bV' bW' hK' hI' hH' hm ht hg moment' test' gauge'
      (exteriorPower.map h uH.toLinearMap x) =
    TensorProduct.map (exteriorPower.map v uV.toLinearMap)
      (exteriorPower.map w uW.symm.dualMap.toLinearMap)
      (splitProjectiveComplexDeterminant bP bV bW hK hI hH hm ht hg moment test gauge x) := by
  let uD := uW.symm.dualMap
  let uR := LinearEquiv.refl R R
  let bR := Basis.singleton (Fin 1) R
  let bT := (bW.dualBasis.prod bR).reindex finSumFinEquiv
  let bT' := (bW'.dualBasis.prod bR).reindex finSumFinEquiv
  let _ : Module.Finite R P := Module.Finite.of_basis bP
  let _ : Module.Projective R P := Module.Projective.of_basis bP
  let _ : Module.Finite R P' := Module.Finite.of_basis bP'
  let _ : Module.Projective R P' := Module.Projective.of_basis bP'
  let _ : Module.Finite R V := Module.Finite.of_basis bV
  let _ : Module.Projective R V := Module.Projective.of_basis bV
  let _ : Module.Finite R V' := Module.Finite.of_basis bV'
  let _ : Module.Projective R V' := Module.Projective.of_basis bV'
  let _ : Module.Finite R (Dual R W × R) := Module.Finite.of_basis bT
  let _ : Module.Projective R (Dual R W × R) := Module.Projective.of_basis bT
  let _ : Module.Finite R (Dual R W' × R) := Module.Finite.of_basis bT'
  let _ : Module.Projective R (Dual R W' × R) := Module.Projective.of_basis bT'
  have hId : ∀ z : P × P, (uP.prodCongr uP) ((LinearEquiv.refl R (P × P)).symm z) =
      (LinearEquiv.refl R (P' × P')).symm ((uP.prodCongr uP) z) := fun _ ↦ rfl
  have hIdD : ∀ z : Dual R W × R,
      (uD.prodCongr uR) ((LinearEquiv.refl R (Dual R W × R)).symm z) =
      (LinearEquiv.refl R (Dual R W' × R)).symm ((uD.prodCongr uR) z) := fun _ ↦ rfl
  have hR (z : (⋀[R]^j I) ⊗[R] (⋀[R]^w (Dual R W))) :
      ((exteriorPower.oneEquiv R R).symm.lTensor (⋀[R]^w (Dual R W'))).lTensor (⋀[R]^j I')
        (((TensorProduct.rid R _).symm.lTensor (⋀[R]^j I'))
            (TensorProduct.map (exteriorPower.map j uI.toLinearMap)
              (exteriorPower.map w uD.toLinearMap) z)) =
        TensorProduct.map (exteriorPower.map j uI.toLinearMap)
          (TensorProduct.map (exteriorPower.map w uD.toLinearMap) (exteriorPower.map 1 uR.toLinearMap))
          (((exteriorPower.oneEquiv R R).symm.lTensor (⋀[R]^w (Dual R W))).lTensor (⋀[R]^j I)
            ((TensorProduct.rid R _).symm.lTensor (⋀[R]^j I) z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [uR, TensorProduct.rid_symm_apply, LinearEquiv.lTensor_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]
  unfold splitProjectiveComplexDeterminant
  dsimp only
  refine splitComplexDeterminantFromLines_natural bP bP' uP
    (exteriorPower.map k uK.toLinearMap) (exteriorPower.map j uI.toLinearMap)
    (exteriorPower.map v uV.toLinearMap) (exteriorPower.map w uD.toLinearMap)
    (exteriorPower.map h uH.toLinearMap) _ _ _ _ _ _ ?_ ?_ ?_ x
  · intro z
    simp only [LinearEquiv.trans_apply]
    rw [← splitProjectiveDeterminantEquiv_natural_of_exact moment moment' hK hI hK' hI'
      uK (uP.prodCongr uP) uI hm₁ hm₂, splitProjectiveDegreeEquiv_natural,
      splitDeterminantLineEquiv_symm_natural bP bP' bP bP' _ _ uP (uP.prodCongr uP) uP hId]
    rfl
  · intro z
    simp only [LinearEquiv.trans_apply]
    rw [hR]
    have hD : (splitDeterminantLineEquiv bW'.dualBasis bR
        (LinearEquiv.refl R (Dual R W' × R))).toLinearMap.comp
        (TensorProduct.map (exteriorPower.map w uD.toLinearMap) (exteriorPower.map 1 uR.toLinearMap)) =
      (exteriorPower.map (w + 1) (uD.prodCongr uR).toLinearMap).comp
        (splitDeterminantLineEquiv bW.dualBasis bR
          (LinearEquiv.refl R (Dual R W × R))).toLinearMap :=
      LinearMap.ext (splitDeterminantLineEquiv_natural bW.dualBasis bW'.dualBasis bR bR _ _
        uD (uD.prodCongr uR) uR hIdD)
    have hD' (y : (⋀[R]^j I) ⊗[R] ((⋀[R]^w (Dual R W)) ⊗[R] (⋀[R]^1 R))) :
        (splitDeterminantLineEquiv bW'.dualBasis bR
          (LinearEquiv.refl R (Dual R W' × R))).lTensor (⋀[R]^j I')
            (TensorProduct.map (exteriorPower.map j uI.toLinearMap)
              (TensorProduct.map (exteriorPower.map w uD.toLinearMap) (exteriorPower.map 1 uR.toLinearMap)) y) =
        TensorProduct.map (exteriorPower.map j uI.toLinearMap)
          (exteriorPower.map (w + 1) (uD.prodCongr uR).toLinearMap)
          ((splitDeterminantLineEquiv bW.dualBasis bR
            (LinearEquiv.refl R (Dual R W × R))).lTensor (⋀[R]^j I) y) := by
      change (splitDeterminantLineEquiv bW'.dualBasis bR
        (LinearEquiv.refl R (Dual R W' × R))).toLinearMap.lTensor (⋀[R]^j I') _ =
        TensorProduct.map (exteriorPower.map j uI.toLinearMap)
          (exteriorPower.map (w + 1) (uD.prodCongr uR).toLinearMap)
          ((splitDeterminantLineEquiv bW.dualBasis bR
            (LinearEquiv.refl R (Dual R W × R))).toLinearMap.lTensor (⋀[R]^j I) y)
      rw [LinearMap.lTensor_map, hD, ← LinearMap.map_lTensor]
    rw [hD', ← splitProjectiveDeterminantEquiv_natural_of_exact test test' hI (rankAtStalk_of_finBasis bT)
      hI' (rankAtStalk_of_finBasis bT') uI uP (uD.prodCongr uR) ht₁ ht₂,
      splitProjectiveDegreeEquiv_natural]
    rfl
  · intro z
    simp only [LinearEquiv.trans_apply, exteriorMapEquiv_toLinearMap]
    rw [← splitProjectiveDeterminantEquiv_natural_of_exact gauge gauge' (rankAtStalk_of_finBasis bP) hH
      (rankAtStalk_of_finBasis bP') hH' uP (uK.prodCongr uV) uH hg₁ hg₂,
      splitProjectiveDegreeEquiv_natural,
      splitProjectiveDeterminantEquiv_symm_natural_of_exact (LinearEquiv.refl R (K × V))
        (LinearEquiv.refl R (K' × V')) hK (rankAtStalk_of_finBasis bV)
        hK' (rankAtStalk_of_finBasis bV') uK (uK.prodCongr uV) uV
        (fun _ ↦ by simp) (fun _ ↦ rfl)]

end Complex

end QtSelection.Algebra
