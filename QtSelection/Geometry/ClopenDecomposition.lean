import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.RingTheory.Idempotents

/-!
# Coordinate rings of disjoint affine open covers

A finite disjoint open cover by affine schemes decomposes the coordinate
ring as a product. The component maps are the original restrictions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry

universe u

section Quotients

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A] [Fintype I]
  {B : I → Type*} [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

/-- The product map of surjective algebra maps with idempotent kernels is
bijective if their spectral images partition the spectrum. -/
theorem bijective_pi_of_idempotent_kernels (f : ∀ i, A →ₐ[K] B i)
    (hf : ∀ i, Function.Surjective (f i)) (e : I → A) (he : ∀ i, IsIdempotentElem (e i))
    (hKer : ∀ i, RingHom.ker (f i) = Ideal.span {e i})
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Set.range (PrimeSpectrum.comap (f i).toRingHom))
      (Set.range (PrimeSpectrum.comap (f j).toRingHom)))
    (hCover : ∀ p : PrimeSpectrum A, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i).toRingHom)) :
    Function.Bijective (AlgHom.pi f) := by
  classical
  have hRange (i : I) : Set.range (PrimeSpectrum.comap (f i).toRingHom) =
      PrimeSpectrum.zeroLocus ({e i} : Set A) := by
    rw [range_comap_of_surjective _ _ (hf i)]
    change PrimeSpectrum.zeroLocus (↑(RingHom.ker (f i)) : Set A) = _
    rw [hKer i, PrimeSpectrum.zeroLocus_span]
  have hBasic (i : I) : Set.range (PrimeSpectrum.comap (f i).toRingHom) =
      (PrimeSpectrum.basicOpen (1 - e i) : Set (PrimeSpectrum A)) :=
    (hRange i).trans (PrimeSpectrum.zeroLocus_eq_basicOpen_of_isIdempotentElem _ (he i))
  have hOrthogonal (i j : I) (hij : i ≠ j) : (1 - e i) * (1 - e j) = 0 := by
    apply ((he i).one_sub.mul (he j).one_sub).eq_zero_of_isNilpotent
    rw [← PrimeSpectrum.basicOpen_eq_bot_iff, PrimeSpectrum.basicOpen_mul,
      ← TopologicalSpace.Opens.coe_inj, TopologicalSpace.Opens.coe_inf,
      TopologicalSpace.Opens.coe_bot, ← hBasic i, ← hBasic j]
    exact Set.disjoint_iff_inter_eq_empty.mp (hDisjoint hij)
  have hProduct : ∏ i, e i = 0 := by
    have hIdem : IsIdempotentElem (∏ i, e i) := by
      rw [IsIdempotentElem, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (he i).eq
    apply hIdem.eq_zero_of_isNilpotent
    rw [nilpotent_iff_mem_prime]
    intro P hP
    obtain ⟨i, hi⟩ := hCover ⟨P, hP⟩
    have hMem : e i ∈ P := (PrimeSpectrum.mem_zeroLocus _ _).mp (hRange i ▸ hi) (by simp)
    exact P.mem_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ i)) hMem
  let q (i : I) : (A ⧸ Ideal.span {e i}) ≃ₐ[K] B i :=
    (Ideal.quotientEquivAlgOfEq K (hKer i).symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective (hf i))
  have hEq : ⇑(AlgHom.pi f) =
      (AlgEquiv.piCongrRight q) ∘ (RingHom.pi fun i ↦ Ideal.Quotient.mk (Ideal.span {e i})) := by
    funext x i
    change (f i) x = q i (Ideal.Quotient.mk (Ideal.span {e i}) x)
    unfold q
    rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_mk]
  rw [hEq]
  exact (AlgEquiv.piCongrRight q).bijective.comp
    (RingHom.pi_bijective_of_isIdempotentElem e he hOrthogonal hProduct)

end Quotients

private theorem surjective_of_open_immersion_closed_range
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (hOpen : IsOpenImmersion (Spec.map (CommRingCat.ofHom f)))
    (hClosed : IsClosed (Set.range (PrimeSpectrum.comap f))) : Function.Surjective f := by
  let g := CommRingCat.ofHom f
  let : IsOpenImmersion (Spec.map g) := hOpen
  obtain ⟨e, he, heRange⟩ := PrimeSpectrum.isClopen_iff_zeroLocus.mp
    ⟨hClosed, (Spec.map g).isOpenEmbedding.isOpen_range⟩
  let q : CommRingCat.of A ⟶ CommRingCat.of (A ⧸ Ideal.span {e}) :=
    CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e}))
  let : IsOpenImmersion (Spec.map q) :=
    (isOpenImmersion_SpecMap_iff_of_surjective q Ideal.Quotient.mk_surjective).mpr
      ⟨e, he, Ideal.mk_ker⟩
  have hRange : Set.range (Spec.map q) = Set.range (Spec.map g) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {e}))) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span, ← heRange]
    rfl
  let z : CommRingCat.of B ≅ CommRingCat.of (A ⧸ Ideal.span {e}) :=
    (Scheme.Spec.preimageIso (IsOpenImmersion.isoOfRangeEq (Spec.map q) (Spec.map g) hRange)).unop
  have hEq : g = q ≫ z.inv := by
    apply Spec.map_injective
    simp [z, ← Scheme.Spec_map]
  change Function.Surjective g.hom
  rw [hEq, CommRingCat.hom_comp]
  exact (ConcreteCategory.bijective_of_isIso z.inv).2.comp Ideal.Quotient.mk_surjective

section OpenCover

variable {K I : Type*} {A : Type u} [CommRing K] [CommRing A] [Algebra K A] [Fintype I]
  {B : I → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra K (B i)]

/-- The coordinate ring of an affine scheme with a finite disjoint affine open
cover is the product of the coordinate rings of the members of that cover. -/
def clopenSpecProductEquiv (f : ∀ i, A →ₐ[K] B i)
    (hOpen : ∀ i, IsOpenImmersion (Spec.map (CommRingCat.ofHom (f i).toRingHom)))
    (hDisjoint : Pairwise fun i j ↦ Disjoint (Set.range (PrimeSpectrum.comap (f i).toRingHom))
      (Set.range (PrimeSpectrum.comap (f j).toRingHom)))
    (hCover : ∀ p : PrimeSpectrum A, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (f i).toRingHom)) :
    A ≃ₐ[K] (∀ i, B i) := by
  let U (i : I) := Set.range (PrimeSpectrum.comap (f i).toRingHom)
  have hUOpen (i : I) : IsOpen (U i) := by
    let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (f i).toRingHom)) := hOpen i
    exact (Spec.map (CommRingCat.ofHom (f i).toRingHom)).isOpenEmbedding.isOpen_range
  have hUClosed (i : I) : IsClosed (U i) := by
    apply isOpen_compl_iff.mp
    have hComplement : (U i)ᶜ = ⋃ j : {j : I // j ≠ i}, U j.1 := by
      ext p
      constructor
      · intro hp
        obtain ⟨j, hj⟩ := hCover p
        have hji : j ≠ i := by
          intro h
          subst j
          exact hp hj
        exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
      · intro hp hpi
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
        exact Set.disjoint_left.mp (hDisjoint j.2) hj hpi
    rw [hComplement]
    exact isOpen_iUnion fun j ↦ hUOpen j.1
  have hSurj (i : I) : Function.Surjective (f i) :=
    surjective_of_open_immersion_closed_range (f i).toRingHom (hOpen i) (hUClosed i)
  have hKernels (i : I) : ∃ e : A, IsIdempotentElem e ∧
      RingHom.ker (f i) = Ideal.span {e} :=
    (isOpenImmersion_SpecMap_iff_of_surjective _ (hSurj i)).mp (hOpen i)
  choose e he hKer using hKernels
  exact AlgEquiv.ofBijective (AlgHom.pi f)
    (bijective_pi_of_idempotent_kernels f hSurj e he hKer hDisjoint hCover)

@[simp]
theorem clopenSpecProductEquiv_apply (f : ∀ i, A →ₐ[K] B i) (hOpen) (hDisjoint) (hCover)
    (a : A) (i : I) : clopenSpecProductEquiv f hOpen hDisjoint hCover a i = f i a := rfl

@[simp]
theorem clopenSpecProductEquiv_symm_apply (f : ∀ i, A →ₐ[K] B i) (hOpen) (hDisjoint) (hCover)
    (x : ∀ i, B i) (i : I) : f i ((clopenSpecProductEquiv f hOpen hDisjoint hCover).symm x) = x i :=
  congrFun ((clopenSpecProductEquiv f hOpen hDisjoint hCover).apply_symm_apply x) i

end OpenCover

end QtSelection.Geometry
