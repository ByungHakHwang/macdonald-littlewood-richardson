import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.Smooth.Flat
import QtSelection.Geometry.Column.VariableRegular

/-!
# Equations of smooth closed immersions

A polynomial coordinate map defined by a differential basis of a smooth
algebra is étale. Consequently every initial segment of the coordinates
forms a weakly regular sequence. Nakayama lifts a basis of the fiber of
a local ideal to generators of that ideal.
-/

open Algebra KaehlerDifferential RingTheory.Sequence
open scoped TensorProduct Pointwise

namespace QtSelection.Geometry.Character

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A formally smooth algebra is formally étale over any polynomial ring
whose variables map to a differential basis. -/
theorem formallyEtale_aeval_of_kaehlerBasis [Algebra.FormallySmooth K A]
    {d : ℕ} (f : Fin d → A) (b : Module.Basis (Fin d) A Ω[A⁄K])
    (hb : ∀ i, b i = D K A (f i)) :
    letI : Algebra (MvPolynomial (Fin d) K) A := (MvPolynomial.aeval f).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial (Fin d) K) A := by
  let P := MvPolynomial (Fin d) K
  let : Algebra P A := (MvPolynomial.aeval f).toRingHom.toAlgebra
  let : IsScalarTower K P A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((MvPolynomial.aeval f).commutes c).symm
  let c := (KaehlerDifferential.mvPolynomialBasis K (Fin d)).baseChange A
  have hmap : KaehlerDifferential.mapBaseChange K P A = (c.equiv b (Equiv.refl _)).toLinearMap := by
    apply c.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, hb]
    simp [c, P, RingHom.algebraMap_toAlgebra]
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange K P A) := by
    rw [hmap]
    exact (c.equiv b (Equiv.refl _)).bijective
  constructor
  · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective K P A x
    obtain ⟨z, rfl⟩ := hbij.surjective y
    exact (KaehlerDifferential.exact_mapBaseChange_map K P A).apply_apply_eq_zero z
  · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hx : H1Cotangent.δ K P A x = 0 := by
      apply hbij.injective
      rw [map_zero]
      exact (H1Cotangent.exact_δ_mapBaseChange K P A).apply_apply_eq_zero x
    obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ K P A x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

/-- Coordinates on an affine algebra whose differentials give a basis in its
stalk are regular in that stalk. -/
theorem isWeaklyRegular_atPrime_take_of_kaehlerBasis [Algebra.FiniteType K A]
    (p : Ideal A) [p.IsPrime] [Algebra.IsSmoothAt K p]
    {d : ℕ} (f : Fin d → A)
    (b : Module.Basis (Fin d) (Localization.AtPrime p) Ω[Localization.AtPrime p⁄K])
    (hb : ∀ i, b i = D K (Localization.AtPrime p) (algebraMap A _ (f i))) (r : ℕ) :
    IsWeaklyRegular (Localization.AtPrime p)
      ((List.ofFn (algebraMap A (Localization.AtPrime p) ∘ f)).take r) := by
  let P := MvPolynomial (Fin d) K
  let φ : P →ₐ[K] A := MvPolynomial.aeval f
  let : Algebra P A := φ.toRingHom.toAlgebra
  let T := Localization.AtPrime p
  have hf : (algebraMap P A).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K P)
    rw [show (algebraMap P A).comp (algebraMap K P) = algebraMap K A from φ.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FinitePresentation P A :=
    (Algebra.FinitePresentation.of_finiteType (R := P)).mp (RingHom.finiteType_algebraMap.mp hf)
  have heq : algebraMap P T =
      (MvPolynomial.aeval (algebraMap A T ∘ f) : P →ₐ[K] T).toRingHom := by
    rw [IsScalarTower.algebraMap_eq P A T]
    exact congrArg AlgHom.toRingHom ((MvPolynomial.aeval_unique
      ((IsScalarTower.toAlgHom K A T).comp φ)).trans (by
        congr 1
        funext i
        simp [φ]))
  have hEtale : Algebra.IsEtaleAt P p := by
    have h := formallyEtale_aeval_of_kaehlerBasis (algebraMap A T ∘ f) b hb
    change @Algebra.FormallyEtale P T _ _ (inferInstance : Algebra P T)
    have halg : (inferInstance : Algebra P T) =
        (MvPolynomial.aeval (algebraMap A T ∘ f) : P →ₐ[K] T).toRingHom.toAlgebra :=
      (toAlgebra_algebraMap (R := P) (S := T)).symm.trans (congrArg RingHom.toAlgebra heq)
    exact halg.symm ▸ h
  obtain ⟨g, hg, hgEtale⟩ := Algebra.exists_etale_of_isEtaleAt (R := P) p
  let B := Localization.Away g
  let q := p.map (algebraMap A B)
  have hdisj : Disjoint (Submonoid.powers g : Set A) (p : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hg
  let : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers g) B p
    inferInstance hdisj
  have hq : q.comap (algebraMap A B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers g) B ‹_› hdisj
  let e : T ≃ₐ[A] Localization.AtPrime q := by
    have aux (P' : Ideal A) [P'.IsPrime] (hP' : q.comap (algebraMap A B) = P') :
        Localization.AtPrime P' ≃ₐ[A] Localization.AtPrime q := by
      subst P'
      exact IsLocalization.localizationLocalizationAtPrimeIsoLocalization (.powers g) q
    exact aux p hq
  let : Algebra.Etale P B := hgEtale
  have hreg := (Column.mvPolynomial_X_isWeaklyRegular K d).of_flat (S := B)
  have hloc := hreg.of_isLocalization (Localization.AtPrime q) q.primeCompl
  let e' := e.symm.toRingEquiv
  let : RingHomInvPair (e' : Localization.AtPrime q →+* T) (e'.symm : T →+* Localization.AtPrime q) :=
    RingHomInvPair.of_ringEquiv e'
  let : RingHomInvPair (e'.symm : T →+* Localization.AtPrime q) (e' : Localization.AtPrime q →+* T) :=
    RingHomInvPair.symm _ _
  have hTrans := (e'.toSemilinearEquiv.isWeaklyRegular_congr' _).mp hloc
  have hlist :
      (((List.ofFn (MvPolynomial.X (R := K) (σ := Fin d))).map (algebraMap P B)).map
        (algebraMap B (Localization.AtPrime q))).map e.symm.toRingEquiv =
        List.ofFn (algebraMap A T ∘ f) := by
    simp only [List.map_ofFn]
    congr 1
    funext i
    have hcoord : algebraMap P B (MvPolynomial.X i) = algebraMap A B (f i) := by
      rw [IsScalarTower.algebraMap_eq P A B]
      exact congrArg (algebraMap A B) (MvPolynomial.aeval_X f i)
    simp only [Function.comp_apply, hcoord, ← IsScalarTower.algebraMap_apply A B]
    exact e.symm.commutes (f i)
  change IsWeaklyRegular T
    ((((List.ofFn (MvPolynomial.X (R := K) (σ := Fin d))).map (algebraMap P B)).map
      (algebraMap B (Localization.AtPrime q))).map e.symm.toRingEquiv) at hTrans
  rw [hlist] at hTrans
  exact ((isWeaklyRegular_append_iff T
    ((List.ofFn (algebraMap A T ∘ f)).take r)
    ((List.ofFn (algebraMap A T ∘ f)).drop r)).mp (by simpa using hTrans)).1

private theorem extend_basis_from_span {k V X : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] (u : X → V)
    (hs : Submodule.span k (Set.range u) = ⊤)
    {r : ℕ} (f : Fin r → X) (hf : LinearIndependent k (u ∘ f)) :
    ∃ (s : ℕ) (g : Fin s → X) (b : Module.Basis (Fin (r + s)) k V),
      ∀ i, b i = u (Fin.append f g i) := by
  classical
  let v := u ∘ f
  let t := Set.range u
  have hsub : Set.range v ⊆ t := by
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  let S := hf.linearIndepOn_id.extend hsub
  let b := Module.Basis.extendLe hf.linearIndepOn_id hsub hs.ge
  have hvs : Set.range v ⊆ S := hf.linearIndepOn_id.subset_extend hsub
  let C : Set V := S \ Set.range v
  let : Finite S := Module.Finite.finite_basis b
  let : Finite C := Finite.of_injective (fun x : C ↦ (⟨x.1, x.2.1⟩ : S))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ (x : V)) h))
  let : Fintype C := Fintype.ofFinite C
  let s := Fintype.card C
  let e : C ≃ Fin s := Fintype.equivFin C
  let j : Fin r ⊕ C ≃ S := (Equiv.sumCongr (Equiv.ofInjective v hf.injective)
    (Equiv.refl C)).trans (Equiv.Set.sumDiffSubset hvs)
  have hC (i : C) : (i : V) ∈ Set.range u := hf.linearIndepOn_id.extend_subset hsub i.2.1
  choose g hg using hC
  let g' := g ∘ e.symm
  let j' : Fin (r + s) ≃ S := finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr (Equiv.refl _) e.symm).trans j
  refine ⟨s, g', b.reindex j'.symm, ?_⟩
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp [b, j', j, v]
    rfl
  | right i =>
    change (b.reindex j'.symm) (Fin.natAdd r i) = _
    rw [Module.Basis.reindex_apply]
    change b ((j'.symm).symm (Fin.natAdd r i)) = _
    simp only [Equiv.symm_symm, j', Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, j, Equiv.refl_apply, Fin.append_right, g',
      Function.comp_apply]
    rw [show b ((Equiv.Set.sumDiffSubset hvs) (Sum.inr (e.symm i))) =
        (((Equiv.Set.sumDiffSubset hvs) (Sum.inr (e.symm i)) : S) : V) from
      Module.Basis.extendLe_apply_self _ _ _ _]
    exact (congrArg (fun x : S ↦ (x : V))
      (Equiv.Set.sumDiffSubset_apply_inr hvs (e.symm i))).trans (hg (e.symm i)).symm

/-- Independent coordinate differentials in the cotangent fiber give
weakly regular equations at the selected prime. -/
theorem isWeaklyRegular_atPrime_of_independent_differentials [Algebra.FiniteType K A]
    (p : Ideal A) [p.IsPrime] [Algebra.IsSmoothAt K p] {r : ℕ} (f : Fin r → A)
    (hf : LinearIndependent (IsLocalRing.ResidueField (Localization.AtPrime p))
      (fun i ↦ (1 : IsLocalRing.ResidueField (Localization.AtPrime p)) ⊗ₜ[Localization.AtPrime p]
        D K (Localization.AtPrime p) (algebraMap A _ (f i)))) :
    IsWeaklyRegular (Localization.AtPrime p)
      (List.ofFn (algebraMap A (Localization.AtPrime p) ∘ f)) := by
  let T := Localization.AtPrime p
  let k := IsLocalRing.ResidueField T
  let δ : A → Ω[T⁄K] := fun a ↦ D K T (algebraMap A T a)
  let π := TensorProduct.mk T k Ω[T⁄K] 1
  have hδ : Submodule.span T (Set.range δ) = ⊤ := by
    have heq : δ = KaehlerDifferential.map K K A T ∘ D K A := by
      funext a
      exact (KaehlerDifferential.map_D K K A T a).symm
    rw [heq]
    exact KaehlerDifferential.span_range_map_derivation_of_isLocalization K A T p.primeCompl
  have hspan : Submodule.span k (Set.range (π ∘ δ)) = ⊤ := by
    have hπ : Function.Surjective π :=
      TensorProduct.mk_surjective T Ω[T⁄K] k IsLocalRing.residue_surjective
    have hs := congrArg (Submodule.map π) hδ
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hπ, ← Set.range_comp] at hs
    rwa [← Submodule.restrictScalars_eq_top_iff T,
      Submodule.restrictScalars_span T k IsLocalRing.residue_surjective]
  obtain ⟨s, g, b, hb⟩ := extend_basis_from_span (π ∘ δ) hspan f hf
  let v : Fin (r + s) → Ω[T⁄K] := δ ∘ Fin.append f g
  have hb' : Function.Bijective (Finsupp.linearCombination k (π ∘ v)) := by
    have heq : Finsupp.linearCombination k (π ∘ v) = b.repr.symm.toLinearMap := by
      ext i
      simp [hb, v, π]
    rw [heq]
    exact b.repr.symm.bijective
  let e := LinearEquiv.ofBijective (Finsupp.linearCombination T v) <|
    Module.IsLocalRing.linearCombination_bijective_of_flat v hb'
  let c : Module.Basis (Fin (r + s)) T Ω[T⁄K] := Module.Basis.ofRepr e.symm
  have hc (i : Fin (r + s)) :
      c i = D K T (algebraMap A T (Fin.append f g i)) := by
    change Finsupp.linearCombination T v (Finsupp.single i 1) = _
    simp [v, δ]
  have hreg := isWeaklyRegular_atPrime_take_of_kaehlerBasis p (Fin.append f g) c hc r
  have happ : (algebraMap A T ∘ Fin.append f g) =
      Fin.append (algebraMap A T ∘ f) (algebraMap A T ∘ g) := by
    funext i
    induction i using Fin.addCases <;> simp
  rw [happ, List.ofFn_fin_append] at hreg
  convert hreg using 1
  simpa only [List.length_ofFn] using (List.take_left
    (l₁ := List.ofFn (algebraMap A T ∘ f)) (l₂ := List.ofFn (algebraMap A T ∘ g))).symm

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Lifts of a residue-field basis of an ideal fiber generate the actual
local ideal. -/
theorem span_eq_ideal_of_fiberBasis {ι : Type*} (I : Ideal R) (f : ι → I)
    (b : Module.Basis ι (IsLocalRing.ResidueField R)
      ((IsLocalRing.ResidueField R) ⊗[R] I))
    (hb : ∀ i, b i = (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f i) :
    Ideal.span (Set.range fun i ↦ ((f i : I) : R)) = I := by
  have hspan : Submodule.span R (Set.range f) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis (R := R) f b (fun i ↦ (hb i).symm)
  have h := congrArg (Submodule.map I.subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
  apply SetLike.coe_injective
  exact congrArg (fun J : Submodule R R ↦ (J : Set R)) (show
    Submodule.span R (Set.range fun i ↦ ((f i : I) : R)) = I from by
      rwa [← Set.range_comp] at h)

/-- For a smooth quotient of a formally smooth local algebra, the
residue-field conormal space maps injectively to the ambient cotangent
space by taking differentials of equations. -/
theorem independent_differentials_of_smooth_quotient
    [Algebra K R] [Algebra.FormallySmooth K R] [Module.Finite R Ω[R⁄K]]
    [Module.Free R Ω[R⁄K]]
    {ι : Type*} (I : Ideal R) (hI : I ≤ IsLocalRing.maximalIdeal R)
    [Algebra.FormallySmooth K (R ⧸ I)] (f : ι → I)
    (hf : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i ↦ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] f i)) :
    LinearIndependent (IsLocalRing.ResidueField R)
      (fun i ↦ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] D K R (f i : R)) := by
  let S := R ⧸ I
  let k := IsLocalRing.ResidueField R
  let ρ : S →+* k := Ideal.Quotient.lift I (IsLocalRing.residue R)
    (fun x hx ↦ (IsLocalRing.residue_eq_zero_iff x).mpr (hI hx))
  let : Algebra S k := ρ.toAlgebra
  let : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq' rfl
  have hρ : Function.Surjective ρ := by
    intro x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
    exact ⟨Ideal.Quotient.mk I y, rfl⟩
  let : Nontrivial S := ρ.domain_nontrivial
  let : IsLocalRing S := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hκ : RingHom.ker (algebraMap R S) = I := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hfg : (RingHom.ker (algebraMap R S)).FG := IsNoetherian.noetherian _
  have hmax : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S k) :=
    (IsLocalRing.ker_eq_maximalIdeal ρ hρ).ge
  let F := cotangentComplexBaseChange K S R k
  have hF : Function.Injective F :=
    (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange R k
      (R := K) (S := S) Ideal.Quotient.mk_surjective hfg hmax).mp inferInstance
  let e : I ≃ₗ[R] RingHom.ker (algebraMap R S) := LinearEquiv.ofEq _ _ hκ.symm
  have hg := hf.map' (e.baseChange (A := k)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (e.baseChange (A := k)).injective)
  have res := hg.map' F (LinearMap.ker_eq_bot.mpr hF)
  convert res using 1
  funext i
  simp [F, cotangentComplexBaseChange_tmul, KaehlerDifferential.kerToTensor_apply, e]

/-- A smooth closed immersion into a smooth point of an affine finite-type
algebra has local regular equations. The equations lift from the affine
contraction of the ideal, and their residue classes are a basis of its
conormal fiber. -/
theorem exists_regular_generators_at_smooth_point [Algebra.FiniteType K A]
    (p : Ideal A) [p.IsPrime] [Algebra.IsSmoothAt K p]
    (I : Ideal (Localization.AtPrime p)) (hI : I ≤ IsLocalRing.maximalIdeal (Localization.AtPrime p))
    [Algebra.FormallySmooth K (Localization.AtPrime p ⧸ I)] :
    let T := Localization.AtPrime p
    let k := IsLocalRing.ResidueField T
    ∃ (r : ℕ) (f : Fin r → I.comap (algebraMap A T))
      (b : Module.Basis (Fin r) k (k ⊗[T] I)),
      (∀ i, b i = (1 : k) ⊗ₜ[T] (⟨algebraMap A T (f i), (f i).2⟩ : I)) ∧
      Ideal.ofList (List.ofFn fun i ↦ algebraMap A T (f i)) = I ∧
      IsRegular T (List.ofFn fun i ↦ algebraMap A T (f i)) := by
  let T := Localization.AtPrime p
  let k := IsLocalRing.ResidueField T
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsNoetherianRing T := IsLocalization.isNoetherianRing p.primeCompl T inferInstance
  let : Module.Free T Ω[T⁄K] := Module.free_of_flat_of_isLocalRing
  let J := I.comap (algebraMap A T)
  let j : J → I := fun x ↦ ⟨algebraMap A T x, x.2⟩
  have hgen : Submodule.span T (Set.range j) = ⊤ := by
    apply (Submodule.map_injective_of_injective I.subtype_injective)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    change (Ideal.span (Set.range ((algebraMap A T) ∘ ((↑) : J → A))) : Submodule T T) = I
    rw [Set.range_comp, Subtype.range_coe_subtype]
    change (Ideal.span ((algebraMap A T) '' (J : Set A)) : Submodule T T) = I
    change (J.map (algebraMap A T) : Submodule T T) = I
    exact congrArg (fun L : Ideal T ↦ (L : Submodule T T))
      (IsLocalization.map_under p.primeCompl T I)
  let π := TensorProduct.mk T k I 1
  have hspan : Submodule.span k (Set.range (π ∘ j)) = ⊤ := by
    have hπ : Function.Surjective π := TensorProduct.mk_surjective T I k IsLocalRing.residue_surjective
    have hs := congrArg (Submodule.map π) hgen
    rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr hπ, ← Set.range_comp] at hs
    rwa [← Submodule.restrictScalars_eq_top_iff T,
      Submodule.restrictScalars_span T k IsLocalRing.residue_surjective]
  let S := (linearIndepOn_empty k (id : (k ⊗[T] I) → (k ⊗[T] I))).extend
    (Set.empty_subset (Set.range (π ∘ j)))
  let b₀ : Module.Basis S k (k ⊗[T] I) := Module.Basis.ofSpan hspan.ge
  let : Finite S := Module.Finite.finite_basis b₀
  let : Fintype S := Fintype.ofFinite S
  let e := Fintype.equivFin S
  let b := b₀.reindex e
  have hRange : Set.range b ⊆ Set.range (π ∘ j) := by
    rw [Module.Basis.range_reindex]
    exact Module.Basis.ofSpan_subset hspan.ge
  choose f hf using fun i ↦ hRange ⟨i, rfl⟩
  have hb (i : Fin (Fintype.card S)) : b i = (1 : k) ⊗ₜ[T] j (f i) := (hf i).symm
  have hDiff := independent_differentials_of_smooth_quotient (K := K) I hI (j ∘ f)
    (show LinearIndependent k (fun i ↦ (1 : k) ⊗ₜ[T] j (f i)) from
      (funext hb) ▸ b.linearIndependent)
  have hWeak := isWeaklyRegular_atPrime_of_independent_differentials (K := K) p
    (fun i ↦ (f i : A)) hDiff
  refine ⟨_, f, b, hb, ?_, ?_⟩
  · have h := span_eq_ideal_of_fiberBasis I (j ∘ f) b hb
    convert h using 2
    ext x
    exact List.mem_ofFn
  · exact IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal T
      (fun x hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact hI (j (f i)).2) hWeak

end

end QtSelection.Geometry.Character
