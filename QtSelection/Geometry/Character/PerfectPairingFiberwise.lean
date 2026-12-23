import QtSelection.Geometry.Column.SplittingPairingBaseChange
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Fibrewise detection of perfect product pairings

For a finite free algebra, perfectness of the multiplication pairing of a
functional is detected by its base changes to all maximal residue fields.
The argument works more generally with any family of maps detecting units.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Column

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private def pairingGram {ι : Type*} (b : Module.Basis ι R A) (τ : A →ₗ[R] R) :
    Matrix ι ι R := fun i j ↦ τ (b j * b i)

private theorem bijective_iff_isUnit_gram_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (τ : A →ₗ[R] R) :
    Function.Bijective (splittingProductPairing τ) ↔ IsUnit (pairingGram b τ).det := by
  let : Module.Finite R A := Module.Finite.of_basis b
  let : Module.Free R A := Module.Free.of_basis b
  let f : Module.End R A := b.toDualEquiv.symm.toLinearMap.comp (splittingProductPairing τ)
  have hMatrix : LinearMap.toMatrix b b f = pairingGram b τ := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change b.repr (b.toDualEquiv.symm (splittingProductPairing τ (b j))) i = τ (b j * b i)
    rw [← b.toDual_apply_left]
    change b.toDualEquiv (b.toDualEquiv.symm (splittingProductPairing τ (b j))) (b i) = _
    rw [b.toDualEquiv.apply_symm_apply, splittingProductPairing_apply]
  have hdet : f.det = (pairingGram b τ).det := by
    rw [← LinearMap.det_toMatrix b f, hMatrix]
  rw [← hdet, ← f.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  constructor
  · exact fun h ↦ b.toDualEquiv.symm.bijective.comp h
  · intro h
    simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Function.comp_def] using b.toDualEquiv.bijective.comp h

private theorem pairingGram_det_baseChange (S : Type*) [CommRing S] [Algebra R S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (τ : A →ₗ[R] R) :
    (pairingGram (b.baseChange S) (Module.Dual.baseChange S τ)).det =
      algebraMap R S (pairingGram b τ).det := by
  have hGram : pairingGram (b.baseChange S) (Module.Dual.baseChange S τ) =
      (algebraMap R S).mapMatrix (pairingGram b τ) := by
    ext i j
    change Module.Dual.baseChange S τ (b.baseChange S j * b.baseChange S i) =
      algebraMap R S (τ (b j * b i))
    simp [Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul, Algebra.smul_def]
  rw [hGram, (algebraMap R S).map_det]

/-- A perfect pairing on the fibre at a field-valued point is perfect over the
localization of the base at that point, if the localized algebra is finite free. -/
theorem splittingProductPairing_bijective_atPrime_of_point_of_free {K : Type*} [Field K]
    [Module.Finite R A] (f : R →+* K) (τ : A →ₗ[R] R)
    (hFree : letI := RingHom.ker_isPrime f
      Module.Free (Localization.AtPrime (RingHom.ker f))
        ((Localization.AtPrime (RingHom.ker f)) ⊗[R] A))
    (h : letI := f.toAlgebra
      Function.Bijective (splittingProductPairing (Module.Dual.baseChange K τ))) :
    letI := RingHom.ker_isPrime f
    Function.Bijective (splittingProductPairing
      (Module.Dual.baseChange (Localization.AtPrime (RingHom.ker f)) τ)) := by
  classical
  let : Algebra R K := f.toAlgebra
  let p := RingHom.ker f
  let : p.IsPrime := RingHom.ker_isPrime f
  let S := Localization.AtPrime p
  let : Module.Free S (S ⊗[R] A) := hFree
  have hDen (s : p.primeCompl) : IsUnit (f s) :=
    isUnit_iff_ne_zero.mpr fun hs ↦ s.property (RingHom.mem_ker.mpr hs)
  let g : S →+* K := IsLocalization.lift (M := p.primeCompl) hDen
  let : Algebra S K := g.toAlgebra
  let : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq
    fun r ↦ (IsLocalization.lift_eq (S := S) hDen r).symm
  let e := Algebra.TensorProduct.cancelBaseChange R S K K A
  let τS := Module.Dual.baseChange S τ
  have hChange : Module.Dual.baseChange K τS =
      (Module.Dual.baseChange K τ).comp e.toLinearEquiv.toLinearMap := by
    rw [Module.Dual.baseChange_baseChange S τ]
    rfl
  have hK := splittingProductPairing_bijective_comp_algEquiv e (Module.Dual.baseChange K τ) h
  rw [← hChange] at hK
  let b := Module.Free.chooseBasis S (S ⊗[R] A)
  have hUnit := (bijective_iff_isUnit_gram_det (b.baseChange K) (Module.Dual.baseChange K τS)).mp hK
  rw [pairingGram_det_baseChange K b τS] at hUnit
  apply (bijective_iff_isUnit_gram_det b τS).mpr
  obtain ⟨r, s, hdet⟩ := IsLocalization.exists_mk'_eq p.primeCompl (pairingGram b τS).det
  rw [← hdet] at hUnit ⊢
  apply (IsLocalization.AtPrime.isUnit_mk'_iff S p r s).mpr
  intro hr
  have hEq : f r = f (s : R) * g (IsLocalization.mk' S r s) :=
    (IsLocalization.lift_mk'_spec (S := S) hDen r _ s).mp rfl
  exact (mul_ne_zero (hDen s).ne_zero hUnit.ne_zero) (hEq.symm.trans (RingHom.mem_ker.mp hr))

end QtSelection.Geometry.Character
