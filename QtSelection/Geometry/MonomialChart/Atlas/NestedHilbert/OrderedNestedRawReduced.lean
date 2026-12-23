import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.GenericReducedFlat
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedIncidenceField
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FiberBlockSelector
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Quotient
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.RankOfFlat

/-!
# Reduced fibres of the flat ordered cover over distinct support

Each ordering gives a distinct point of the geometric fibre. The rank of
the flat cover equals the number of orderings, so its fibre has no room
for nilpotents.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Function

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

set_option backward.isDefEq.respectTransparency false

private theorem isReduced_of_evaluations {L A ι : Type*} [Field L] [CommRing A]
    [Algebra L A] [FiniteDimensional L A] [Fintype ι]
    (f : ι → A →ₐ[L] L) (hf : Function.Injective f) (hDim : Module.finrank L A = Fintype.card ι) :
    IsReduced A := by
  let I (i : ι) := RingHom.ker (f i).toRingHom
  have hSurj (i : ι) : Function.Surjective (f i) := fun a ↦ ⟨algebraMap L A a, (f i).commutes a⟩
  have hMax (i : ι) : (I i).IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hSurj i)
  have hInj : Function.Injective I := by
    intro i j hEq
    apply hf
    apply AlgHom.ext
    intro a
    have h : a - algebraMap L A (f j a) ∈ I j := by
      change f j (a - algebraMap L A (f j a)) = 0
      rw [map_sub, (f j).commutes, Algebra.algebraMap_self_apply, sub_self]
    rw [← hEq] at h
    change f i (a - algebraMap L A (f j a)) = 0 at h
    rwa [map_sub, (f i).commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h
  have hCoprime : Pairwise (IsCoprime on I) := by
    intro i j hij
    let : (I i).IsMaximal := hMax i
    let : (I j).IsMaximal := hMax j
    exact Ideal.isCoprime_of_isMaximal (fun h ↦ hij (hInj h))
  let φ : A →ₐ[L] (ι → L) := AlgHom.pi f
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective hCoprime
      (fun i ↦ Ideal.Quotient.mk (I i) (algebraMap L A (x i)))
    refine ⟨a, funext fun i ↦ ?_⟩
    have hi : a - algebraMap L A (x i) ∈ I i := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, sub_eq_zero]
      exact ha i
    change f i (a - algebraMap L A (x i)) = 0 at hi
    rwa [map_sub, (f i).commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hi
  have hFinrank : Module.finrank L A = Module.finrank L (ι → L) := by
    simpa using hDim
  have hInjective : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFinrank (f := φ.toLinearMap)).mpr hφ
  exact isReduced_of_injective φ.toRingHom hInjective

private theorem isReduced_of_finite_fieldPoints {L ι : Type u} [Field L] [Fintype ι]
    {W : Scheme.{u}} (q : W ⟶ Spec (CommRingCat.of L)) [IsFinite q] [Flat q]
    (v : ι → (Spec (CommRingCat.of L) ⟶ W)) (hv : ∀ i, v i ≫ q = 𝟙 _)
    (hInj : Function.Injective v)
    (hRank : q.finrank (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L) = Fintype.card ι) : IsReduced W := by
  let c : Spec (CommRingCat.of L) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L)
  let : IsAffine W := isAffine_of_isAffineHom q
  let A := Γ(W, ⊤)
  let a : Spec A ⟶ _ := W.isoSpec.inv ≫ q
  let g := Spec.preimage a
  let : Algebra L A := g.hom.toAlgebra
  have ha : Spec.algebraMap L A = a := Spec.map_preimage a
  let : IsFinite a := by dsimp only [a]; infer_instance
  have hSpec : IsFinite (Spec.algebraMap L A) := by rw [ha]; infer_instance
  let : Module.Finite L A := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap L A))).mp hSpec)
  have hDim : Module.finrank L A = Fintype.card ι := by
    calc
      _ = (Spec.algebraMap L A).finrank c := by
        rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
        rfl
      _ = a.finrank c := congrArg (fun f : Spec A ⟶ Spec (CommRingCat.of L) ↦ f.finrank c) ha
      _ = q.finrank c := congrFun (Scheme.Hom.finrank_comp_left_of_isIso W.isoSpec.inv q) c
      _ = _ := hRank
  let t (i : ι) : Spec (CommRingCat.of L) ⟶ Spec A := v i ≫ W.isoSpec.hom
  have ht (i : ι) : t i ≫ a = 𝟙 _ := by simp [t, a, hv]
  let ev (i : ι) : A →ₐ[L] L :=
    { __ := (Spec.preimage (t i)).hom
      commutes' := by
        intro z
        have h := ht i
        rw [← Spec.map_preimage (t i), ← Spec.map_preimage a, ← Spec.map_comp, ← Spec.map_id] at h
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) z }
  have hEv : Function.Injective ev := by
    intro i j heq
    apply hInj
    apply (cancel_mono W.isoSpec.hom).mp
    change t i = t j
    rw [← Spec.map_preimage (t i), ← Spec.map_preimage (t j)]
    exact congrArg (fun e : A →ₐ[L] L ↦ Spec.map (CommRingCat.ofHom e.toRingHom)) heq
  let : _root_.IsReduced A := isReduced_of_evaluations ev hEv hDim
  let : IsReduced (Spec A) := (affine_isReduced_iff _).mpr inferInstance
  exact isReduced_of_isOpenImmersion W.isoSpec.hom

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {n : ℕ} (hn : 0 < n)

local notation "ρ" => isospectralToHilbert K hn
local notation "o" => isospectralToOrderedPoints K hn

/-- The raw fibre over a geometric field point with distinct support is
reduced if the isospectral cover is flat. -/
theorem isospectralFieldPullback_isReduced_of_distinct [Flat ρ]
    {L : Type u} [Field L] [IsAlgClosed L] [Algebra K L]
    (x : Spec (CommRingCat.of L) ⟶ ferrersScheme K hn)
    (hx : x ≫ ferrersToBase K hn = Spec.algebraMap K L)
    (hDistinct : x (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L) ∈ distinctHilbertImage K hn) :
    IsReduced (pullback ρ x) := by
  classical
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let c : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq hn x hx
  obtain ⟨p, hp⟩ := exists_orderedPointForm_of_planeFamily hn F
  have hLift (σ : Equiv.Perm (OrderedLabel.{u} n)) : ∃ w : Spec (CommRingCat.of L) ⟶ _,
      w ≫ ρ = x ∧ w ≫ o = orderedPointOf K (p ∘ σ) := by
    obtain ⟨w, hwF, hwP⟩ := (hasIsospectralLift_family_iff K hn F (p ∘ σ)).mpr
      (hp.trans (orderedPointForm_comp_perm p σ).symm)
    exact ⟨w, hwF.trans hF, hwP⟩
  choose w hwF hwP using hLift
  have hpInj : Function.Injective p := by
    let σ := Equiv.refl (OrderedLabel.{u} n)
    have hImage : w σ c ∈ ρ ⁻¹' distinctHilbertImage K hn := by
      change ρ (w σ c) ∈ distinctHilbertImage K hn
      rwa [← Scheme.Hom.comp_apply, hwF]
    have h : w σ c ∈ (isospectralDistinctOpen K hn : Set _) := by
      rw [isospectralDistinctOpen_eq_preimage_distinctHilbertImage]
      exact hImage
    change o (w σ c) ∈ orderedDistinctOpen K n at h
    rw [← Scheme.Hom.comp_apply, hwP] at h
    exact (orderedPointOf_mem_orderedDistinctOpen_iff K p).mp h
  let W := pullback ρ x
  let q : W ⟶ _ := pullback.snd ρ x
  let v (σ) : Spec (CommRingCat.of L) ⟶ W := pullback.lift (w σ) (𝟙 _) (by rw [hwF, Category.id_comp])
  have hv (σ) : v σ ≫ q = 𝟙 _ := pullback.lift_snd _ _ _
  have hInj : Function.Injective v := by
    intro σ τ heq
    have hw : w σ = w τ := by
      simpa only [v, pullback.lift_fst] using congrArg (· ≫ pullback.fst ρ x) heq
    have hOrder : p ∘ σ = p ∘ τ := orderedPointOf_injective K
      ((hwP σ).symm.trans ((congrArg (· ≫ o) hw).trans (hwP τ)))
    exact Equiv.ext fun i ↦ hpInj (congrFun hOrder i)
  apply isReduced_of_finite_fieldPoints q v hv hInj
  change (pullback.snd ρ x).finrank c = _
  rw [Scheme.Hom.finrank_pullback_snd, isospectralToHilbert_finrank_of_flat K hn]
  simp [Fintype.card_perm]

/-- The reducedness of the distinct fibre descends from an algebraic closure
of the coefficient field. -/
theorem isospectralFieldPullback_isReduced_of_distinctPoint [Flat ρ]
    {L : Type u} [Field L] (x : Spec (CommRingCat.of L) ⟶ ferrersScheme K hn)
    (hDistinct : x (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum L) ∈ distinctHilbertImage K hn) :
    IsReduced (pullback ρ x) := by
  let E := AlgebraicClosure L
  let j := Spec.algebraMap L E
  let z := j ≫ x
  let b := z ≫ ferrersToBase K hn
  let : Algebra K E := affinePointAlgebra (A := CommRingCat.of E) b
  have hz : z ≫ ferrersToBase K hn = Spec.algebraMap K E := (affinePointAlgebra_map b).symm
  let e₀ : PrimeSpectrum E := ⟨⊥, Ideal.isPrime_bot⟩
  let c : PrimeSpectrum L := ⟨⊥, Ideal.isPrime_bot⟩
  have hj : j e₀ = c := Subsingleton.elim _ _
  have hzDistinct : z e₀ ∈ distinctHilbertImage K hn := by
    change (j ≫ x) e₀ ∈ distinctHilbertImage K hn
    rwa [Scheme.Hom.comp_apply, hj]
  let : IsReduced (pullback ρ z) := isospectralFieldPullback_isReduced_of_distinct K hn z hz hzDistinct
  let : Surjective j := ⟨fun y ↦ ⟨e₀, Subsingleton.elim _ _⟩⟩
  let : QuasiCompact j := inferInstanceAs (QuasiCompact (Spec.algebraMap L E))
  let : IsSchemeTheoreticallyDominant j := IsSchemeTheoreticallyDominant.of_isDominant _
  let e := pullbackLeftPullbackSndIso ρ x j
  let : IsReduced (pullback (pullback.snd ρ x) j) := isReduced_of_isOpenImmersion e.hom
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst (pullback.snd ρ x) j)

end QtSelection.Geometry.MonomialChart.Atlas
