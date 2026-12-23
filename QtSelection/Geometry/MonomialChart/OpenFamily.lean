import QtSelection.Geometry.MonomialChart.FieldFiber

/-!
# Principal open neighbourhoods for monomial-basis charts

A prescribed family of sections of a finite projective module that gives a
basis in a residue-field fibre is a basis on a principal neighbourhood.
For quotients of the plane polynomial algebra, the same monomial words
therefore give a chart after localizing on such a neighbourhood.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

open MonomialChart (HasMonomialBasis word)
open QuadraticChart (Plane PlaneVar)
open TensorProduct

private theorem baseChange_map_bijective_iff
    {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submonoid R) [IsLocalization S A] (l : M →ₗ[R] N) :
    Function.Bijective (l.baseChange A) ↔ Function.Bijective (LocalizedModule.map S l) := by
  let fM := TensorProduct.mk R A M 1
  let fN := TensorProduct.mk R A N 1
  let : IsLocalizedModule S fM :=
    (isLocalizedModule_iff_isBaseChange S A fM).mpr (TensorProduct.isBaseChange R M A)
  let : IsLocalizedModule S fN :=
    (isLocalizedModule_iff_isBaseChange S A fN).mpr (TensorProduct.isBaseChange R N A)
  have hMap : IsLocalizedModule.map S fM fN l = (l.baseChange A).restrictScalars R := by
    apply IsLocalizedModule.ext S fM (IsLocalizedModule.map_units fN)
    apply LinearMap.ext
    intro x
    change IsLocalizedModule.map S fM fN l (fM x) = l.baseChange A (1 ⊗ₜ[R] x)
    rw [IsLocalizedModule.map_apply, LinearMap.baseChange_tmul]
    rfl
  have h := IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective (S := S) fM fN (l := l)
  rw [hMap] at h
  simpa only [LinearMap.coe_restrictScalars] using h

private theorem baseChange_linearCombination
    {R A M ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] (v : ι → M)
    (B : Module.Basis ι A (A ⊗[R] M)) (hB : ∀ i, B i = 1 ⊗ₜ[R] v i) :
    Function.Bijective ((Finsupp.linearCombination R v).baseChange A) := by
  let b := (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange A
  let e := b.equiv B (Equiv.refl ι)
  have hMap : (Finsupp.linearCombination R v).baseChange A = e.toLinearMap := by
    apply b.ext
    intro i
    change (Finsupp.linearCombination R v).baseChange A (b i) = e (b i)
    rw [show e (b i) = B i from b.equiv_apply i B (Equiv.refl ι), hB]
    simp [b]
  rw [hMap]
  exact e.bijective

private theorem exists_stalk_basis_of_fiber_basis
    {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M]
    (p : PrimeSpectrum R) (v : ι → M)
    (B : Module.Basis ι p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M))
    (hB : ∀ i, B i = 1 ⊗ₜ[R] v i) :
    ∃ C : Module.Basis ι (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[R] M),
      ∀ i, C i = 1 ⊗ₜ[R] v i := by
  let S := Localization.AtPrime p.asIdeal
  let K := IsLocalRing.ResidueField S
  let e : K ⊗[S] (S ⊗[R] M) ≃ₗ[K] K ⊗[R] M :=
    AlgebraTensorModule.cancelBaseChange R S K K M
  let w : ι → S ⊗[R] M := fun i ↦ 1 ⊗ₜ[R] v i
  let C := B.map e.symm
  have hC (i : ι) : C i = 1 ⊗ₜ[S] w i := by
    change e.symm (B i) = _
    rw [hB, AlgebraTensorModule.cancelBaseChange_symm_tmul]
  have hLocalFlat : Module.Flat S (S ⊗[R] M) := Module.Flat.baseChange R S M
  have hLocalFinite : Module.Finite S (S ⊗[R] M) := inferInstance
  have hli : LinearIndependent S w := Module.IsLocalRing.linearIndependent_of_flat w
    (show LinearIndependent K (fun i ↦ 1 ⊗ₜ[S] w i) from
      (funext hC) ▸ C.linearIndependent)
  have hsp := IsLocalRing.span_eq_top_of_tmul_eq_basis w C (fun i ↦ (hC i).symm)
  exact ⟨Module.Basis.mk hli hsp.ge, fun i ↦ Module.Basis.mk_apply hli hsp.ge i⟩

private theorem exists_away_baseChange_bijective
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.FinitePresentation R N]
    (p : PrimeSpectrum R) (l : M →ₗ[R] N)
    (hLp : Function.Bijective (l.baseChange (Localization.AtPrime p.asIdeal))) :
    ∃ r : R, r ∉ p.asIdeal ∧ Function.Bijective (l.baseChange (Localization.Away r)) := by
  let T := p.asIdeal.primeCompl
  let fp := LocalizedModule.mkLinearMap T M
  let fm := LocalizedModule.mkLinearMap T N
  have hLp' : Function.Bijective (IsLocalizedModule.map T fp fm l) :=
    (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective (S := T) fp fm).mpr
      ((baseChange_map_bijective_iff (A := Localization.AtPrime p.asIdeal) T l).mp hLp)
  obtain ⟨r, hr, hLr⟩ := Module.FinitePresentation.exists_notMem_bijective l p.asIdeal fp fm hLp'
  exact ⟨r, hr, (baseChange_map_bijective_iff (A := Localization.Away r) (.powers r) l).mpr hLr⟩

private theorem exists_away_basis_of_stalk_basis
    {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.FinitePresentation R M] [Finite ι]
    (p : PrimeSpectrum R) (v : ι → M)
    (B : Module.Basis ι (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[R] M))
    (hB : ∀ i, B i = 1 ⊗ₜ[R] v i) :
    ∃ (r : R) (_ : r ∉ p.asIdeal)
      (C : Module.Basis ι (Localization.Away r) (Localization.Away r ⊗[R] M)),
      ∀ i, C i = 1 ⊗ₜ[R] v i := by
  let l := Finsupp.linearCombination R v
  have hLp : Function.Bijective (l.baseChange (Localization.AtPrime p.asIdeal)) :=
    baseChange_linearCombination v B hB
  have : Module.Finite R (ι →₀ R) := Module.Finite.of_basis Finsupp.basisSingleOne
  obtain ⟨r, hr, hLr⟩ := exists_away_baseChange_bijective p l hLp
  let E := LinearEquiv.ofBijective (l.baseChange (Localization.Away r)) hLr
  let b := (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).baseChange (Localization.Away r)
  refine ⟨r, hr, b.map E, ?_⟩
  intro i
  change l.baseChange (Localization.Away r) (b i) = 1 ⊗ₜ[R] v i
  simp [l, b]

/-- The same monomial words that form a basis in a residue fibre form a
basis of the family over some principal neighbourhood of that prime. -/
theorem exists_away_monomial_basis_of_residue
    {R ι : Type*} [CommRing R] [Finite ι] {n : ℕ}
    (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) (exponents : ι → ℕ × ℕ)
    (h : HasMonomialBasis exponents (F.baseChange (algebraMap R p.asIdeal.ResidueField)).ideal) :
    ∃ r : R, r ∉ p.asIdeal ∧
      HasMonomialBasis exponents (F.baseChange (algebraMap R (Localization.Away r))).ideal := by
  let K := p.asIdeal.ResidueField
  let M := Plane (R := R) ⧸ F.ideal
  let v : ι → M := fun i ↦ Ideal.Quotient.mk F.ideal (word (exponents i))
  obtain ⟨b, hb⟩ := h
  let e := (quotientBaseChangeEquiv (S := K) F.ideal).toLinearEquiv
  let B := b.map e.symm
  have hB (i : ι) : B i = 1 ⊗ₜ[R] v i := by
    apply e.injective
    have hbi : e (B i) = b i :=
      (congrArg e (Module.Basis.map_apply b e.symm i)).trans (e.apply_symm_apply (b i))
    rw [hbi, hb i]
    change _ = quotientBaseChangeEquiv (S := K) F.ideal
      (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal (word (exponents i)))
    rw [quotientBaseChangeEquiv_one_tmul_mk]
    have hWord : MvPolynomial.map (algebraMap R K) (word (exponents i)) =
        word (exponents i) := by simp [word]
    rw [hWord]
    rfl
  obtain ⟨Bp, hBp⟩ := exists_stalk_basis_of_fiber_basis p v B hB
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  obtain ⟨r, hr, C, hC⟩ := exists_away_basis_of_stalk_basis p v Bp hBp
  let A := Localization.Away r
  let e' : A ⊗[R] M ≃ₗ[A] Plane (R := A) ⧸ (F.baseChange (algebraMap R A)).ideal :=
    (quotientBaseChangeEquiv (S := A) F.ideal).toLinearEquiv
  refine ⟨r, hr, C.map e', ?_⟩
  intro i
  change e' (C i) = _
  have h' : e' (C i) = e' (1 ⊗ₜ[R] v i) := congrArg e' (hC i)
  refine h'.trans ?_
  change quotientBaseChangeEquiv (S := A) F.ideal
    (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal (word (exponents i))) = _
  rw [quotientBaseChangeEquiv_one_tmul_mk]
  have hWord : MvPolynomial.map (algebraMap R A) (word (exponents i)) =
      word (exponents i) := by simp [word]
  rw [hWord]
  rfl

/-- The principal open charts of Ferrers monomial bases cover every
prime of the base of a finite projective affine-plane family. -/
theorem exists_away_ferrers_basis
    {R : Type*} [CommRing R] {n : ℕ}
    (F : AffineFamily PlaneVar R n) (p : PrimeSpectrum R) :
    ∃ (D : YoungDiagram) (_ : D.card = n) (r : R), r ∉ p.asIdeal ∧
      HasMonomialBasis (fun c : ↥D.cells ↦ c.val.swap)
        (F.baseChange (algebraMap R (Localization.Away r))).ideal := by
  obtain ⟨D, hD, bD⟩ := F.exists_residue_ferrers_basis p
  obtain ⟨r, hr, h⟩ := F.exists_away_monomial_basis_of_residue p _ bD
  exact ⟨D, hD, r, hr, h⟩

/-- Changing coefficients preserves a prescribed monomial basis of a plane family. -/
theorem hasMonomialBasis_baseChange
    {R A ι : Type*} [CommRing R] [CommRing A] {n : ℕ}
    (F : AffineFamily PlaneVar R n) (f : R →+* A) (exponents : ι → ℕ × ℕ)
    (h : HasMonomialBasis exponents F.ideal) :
    HasMonomialBasis exponents (F.baseChange f).ideal := by
  let : Algebra R A := f.toAlgebra
  obtain ⟨B, hB⟩ := h
  let e : A ⊗[R] (Plane (R := R) ⧸ F.ideal) ≃ₗ[A] Plane (R := A) ⧸ (F.baseChange f).ideal :=
    (quotientBaseChangeEquiv (S := A) F.ideal).toLinearEquiv
  refine ⟨(B.baseChange A).map e, ?_⟩
  intro i
  have h1 : ((B.baseChange A).map e) i = e ((B.baseChange A) i) :=
    Module.Basis.map_apply _ _ _
  have h2 : (B.baseChange A) i = 1 ⊗ₜ[R] B i :=
    Module.Basis.baseChange_apply _ _ _
  refine h1.trans ((congrArg e h2).trans ?_)
  rw [hB i]
  change quotientBaseChangeEquiv (S := A) F.ideal
    (1 ⊗ₜ[R] Ideal.Quotient.mk F.ideal (word (exponents i))) = _
  rw [quotientBaseChangeEquiv_one_tmul_mk]
  have hWord : MvPolynomial.map (algebraMap R A) (word (exponents i)) =
      word (exponents i) := by simp [word]
  rw [hWord]
  rfl

end QtSelection.Geometry.AffineFamily
