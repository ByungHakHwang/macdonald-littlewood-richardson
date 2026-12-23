import QtSelection.Algebra.FlatQuasiFiniteDepth
import QtSelection.Algebra.SmoothStalkDomain
import QtSelection.Geometry.Punctual.AffineMaximalHeight

/-!
# A local algebraic criterion for smoothness transfer

After cutting by equations with an invertible Jacobian minor, the local
ambient space of the cut is smooth. If the full quotient still has the full
local dimension of that cut, it has the same local ring.
-/

noncomputable section

namespace QtSelection.Geometry.HamiltonianFlow

open Ideal

universe u

/-- A surjective map out of a domain cannot preserve its finite dimension
unless the map is injective. -/
theorem injective_of_surjective_of_le_krullDim
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {d : ℕ}
    (hR : ringKrullDim R ≤ (d : WithBot ℕ∞))
    (hS : (d : WithBot ℕ∞) ≤ ringKrullDim S) : Function.Injective f := by
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  by_contra hker
  obtain ⟨chain, hchain⟩ := Order.le_krullDim_iff.mp hS
  have hmono : Monotone (PrimeSpectrum.comap f) := fun _ _ h ↦ Ideal.comap_mono h
  have hc : StrictMono (PrimeSpectrum.comap f) :=
    hmono.strictMono_of_injective
      (PrimeSpectrum.comap_injective_of_surjective f hf)
  let image := chain.map (PrimeSpectrum.comap f) hc
  have hHead : (⊥ : PrimeSpectrum R) < image.head := by
    apply bot_lt_iff_ne_bot.mpr
    intro hbot
    apply hker
    refine le_antisymm ?_ bot_le
    intro a ha
    have hmem : a ∈ image.head.asIdeal := by
      change f a ∈ chain.head.asIdeal
      have ha' : f a = 0 := ha
      rw [ha']
      exact chain.head.asIdeal.zero_mem
    rw [hbot] at hmem
    exact hmem
  have h := (Order.LTSeries.length_le_krullDim (image.cons ⊥ hHead)).trans hR
  have hn : ((chain.length + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    have hLength : image.length = chain.length := rfl
    simpa only [RelSeries.cons_length, hLength] using h
  have hn' : chain.length + 1 ≤ d := by exact_mod_cast hn
  omega

/-- A rational point on a standard smooth chart of relative dimension (d)
has local dimension (d). -/
theorem ringKrullDim_at_rational_of_standardSmoothDimension
    {K A : Type u} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension d K A] (e : A →ₐ[K] K) :
    letI : (RingHom.ker e.toRingHom).IsPrime := RingHom.ker_isPrime e.toRingHom
    ringKrullDim (Localization.AtPrime (RingHom.ker e.toRingHom)) = (d : WithBot ℕ∞) := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial d K A
  let R := MvPolynomial (Fin d) K
  let : Algebra R A := g.toRingHom.toAlgebra
  let : Algebra.Etale R A := RingHom.etale_algebraMap.mp hg
  let p := RingHom.ker e.toRingHom
  let : p.IsPrime := RingHom.ker_isPrime e.toRingHom
  let q := p.under R
  let : q.IsPrime := inferInstance
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective (e.comp g).toRingHom
    (fun k ↦ ⟨algebraMap K R k, (e.comp g).commutes k⟩)
  let : p.LiesOver q := ⟨rfl⟩
  let C := Localization.AtPrime q
  let B := Localization.AtPrime p
  let : Algebra C B := Localization.AtPrime.algebraOfLiesOver q p
  let : IsScalarTower R C B := inferInstance
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let : Module.Flat R B := inferInstance
  let : Module.Flat C B := (Module.flat_iff_of_isLocalization C q.primeCompl B).mpr ‹_›
  let : Algebra.QuasiFinite R B := inferInstance
  let : Algebra.QuasiFinite C B := Algebra.QuasiFinite.of_restrictScalars R C B
  change ringKrullDim B = (d : WithBot ℕ∞)
  rw [QtSelection.Algebra.ringKrullDim_eq_of_flat_quasiFinite (R := C) (S := B)]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q C,
    QtSelection.Geometry.Punctual.height_maximal_mvPolynomial_fin K d q]
  rfl

/-- A closed quotient of a smooth local affine chart is smooth if its local
dimension is at least the dimension of the source local ring. -/
theorem isSmoothAt_of_surjective_of_localDimension
    {K B A : Type*} [Field K] [CommRing B] [CommRing A] [Algebra K B] [Algebra K A]
    [Algebra.FinitePresentation K B] (f : B →ₐ[K] A) (hf : Function.Surjective f)
    (p : Ideal A) [p.IsPrime] {d : ℕ}
    (hSmooth : Algebra.IsSmoothAt K (p.comap f.toRingHom))
    (hB : ringKrullDim (Localization.AtPrime (p.comap f.toRingHom)) ≤ (d : WithBot ℕ∞))
    (hA : (d : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p)) :
    Algebra.IsSmoothAt K p := by
  let q := p.comap f.toRingHom
  let : q.IsPrime := ‹p.IsPrime›.comap f.toRingHom
  let T := Localization.AtPrime q
  let R := Localization.AtPrime p
  let g : T →ₐ[K] R := Localization.localAlgHom q p f rfl
  let : IsDomain T := isDomain_atPrime_of_isSmoothAt K q
  have hDenom : q.primeCompl.map f.toRingHom = p.primeCompl :=
    p.map_primeCompl_comap_of_surjective f.toRingHom hf
  let : IsLocalization (q.primeCompl.map f.toRingHom) R := by rw [hDenom]; infer_instance
  have hs : Function.Surjective g := IsLocalization.map_surjective_of_surjective
    q.primeCompl T R hf
  have hi : Function.Injective g :=
    injective_of_surjective_of_le_krullDim g.toRingHom hs hB hA
  let e := AlgEquiv.ofBijective g ⟨hi, hs⟩
  exact Algebra.FormallySmooth.of_equiv e

end QtSelection.Geometry.HamiltonianFlow
