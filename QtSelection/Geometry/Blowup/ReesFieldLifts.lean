import QtSelection.Geometry.Blowup.ReesProjection
import QtSelection.Geometry.Blowup.ReesCover

/-!
# Field-valued points above the generic point of a blowup

An embedding of the base ring into a field has at most one lift to the Rees
projective spectrum. In any standard chart, the base embedding determines the
values of homogeneous fractions by clearing denominators.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace QtSelection.Geometry.Blowup

open QtSelection.Algebra.Rees

universe u

variable {R : Type u} [CommRing R] [IsDomain R] (I : Ideal R)

private abbrev reesAway (e : R) (he : e ∈ I) :=
  HomogeneousLocalization.Away (grading I) (chartGenerator I e he)

private def awayBase (e : R) (he : e ∈ I) : R →+* reesAway I e he :=
  (fromZeroRingHom (grading I) (Submonoid.powers (chartGenerator I e he))).comp
    (degreeZeroRingEquiv I).symm.toRingHom

private abbrev awayChart (e : R) (he : e ∈ I) :
    Spec (CommRingCat.of (reesAway I e he)) ⟶ Proj (grading I) :=
  Proj.awayι (grading I) _ (chartGenerator_mem_grading I e he) Nat.one_pos

omit [IsDomain R] in
@[reassoc]
private theorem awayChart_projection (e : R) (he : e ∈ I) :
    awayChart I e he ≫ reesProjection I = Spec.map (CommRingCat.ofHom (awayBase I e he)) := by
  unfold reesProjection awayBase
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

omit [IsDomain R] in
private theorem eval_awayBase (e : R) (he : e ∈ I) (r : R) :
    homogeneousChartEvaluation I e he (awayBase I e he r) =
      algebraMap R (Localization.Away e) r := by
  change homogeneousChartEvaluation I e he
    (fromZeroRingHom (grading I) (Submonoid.powers (chartGenerator I e he))
      ((degreeZeroRingEquiv I).symm r)) = _
  rw [homogeneousChartEvaluation_fromZeroRingHom, RingEquiv.apply_symm_apply]

private theorem awayBase_mul_mk (e : R) (he : e ∈ I) (hne : e ≠ 0)
    (m : ℕ) (a : reesAlgebra I) (ha : a ∈ grading I (m • (1 : ℕ))) :
    awayBase I e he (e ^ m) * Away.mk (grading I) (chartGenerator_mem_grading I e he) m a ha =
      awayBase I e he (a.val.coeff m) := by
  apply (homogeneousChartEquiv I e he hne).injective
  apply Subtype.ext
  rw [homogeneousChartEquiv_toLocalization, homogeneousChartEquiv_toLocalization, map_mul,
    eval_awayBase, eval_awayBase, homogeneousChartEvaluation_mk]
  have ha' : a ∈ grading I m := by simpa [nsmul_eq_mul] using ha
  have hc := chartEvaluation_monomial I e (a.property m)
  change chartEvaluation I e (monomial I m (a.val.coeff m) (a.property m)) = _ at hc
  rw [monomial_coeff_eq_of_mem_grading I ha'] at hc
  rw [hc, map_pow]
  calc
    _ = (chartInverse e * algebraMap R (Localization.Away e) e) ^ m *
        algebraMap R (Localization.Away e) (a.val.coeff m) := by rw [mul_pow]; ac_rfl
    _ = _ := by rw [chartInverse_mul_algebraMap, one_pow, one_mul]

private theorem awayBase_mul_isLocalizationElem (e : R) (he : e ∈ I) (hne : e ≠ 0)
    (d : R) (hd : d ∈ I) :
    awayBase I e he e * Away.isLocalizationElem (chartGenerator_mem_grading I e he)
      (chartGenerator_mem_grading I d hd) = awayBase I e he d := by
  let s := Away.isLocalizationElem (chartGenerator_mem_grading I e he)
    (chartGenerator_mem_grading I d hd)
  have h := awayBase_mul_mk I e he hne 1 (chartGenerator I d hd ^ 1)
    (by simpa only [pow_one, one_nsmul] using chartGenerator_mem_grading I d hd)
  calc
    awayBase I e he e * s = awayBase I e he (e ^ 1) * s := by rw [pow_one]
    _ = awayBase I e he ((chartGenerator I d hd ^ 1).val.coeff 1) := h
    _ = _ := by
      rw [pow_one]
      apply congrArg (awayBase I e he)
      exact Polynomial.coeff_monomial_same 1 d

omit [IsDomain R] in
private theorem span_nonzero_elements :
    Ideal.span (Set.range (fun d : {d : R // d ∈ I ∧ d ≠ 0} ↦ d.val)) = I := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨d, rfl⟩
    exact d.property.1
  · intro d hd
    by_cases h : d = 0
    · rw [h]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨⟨d, hd, h⟩, rfl⟩

variable {L : Type u} [Field L]

omit [IsDomain R] in
private theorem away_lift_comp_base (e : R) (he : e ∈ I)
    (φ : R →+* L) (q : Spec (CommRingCat.of L) ⟶ Proj (grading I))
    (hq : q ≫ reesProjection I = Spec.map (CommRingCat.ofHom φ))
    (w : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (reesAway I e he)))
    (hw : w ≫ awayChart I e he = q) :
    (Spec.preimage w).hom.comp (awayBase I e he) = φ := by
  have hw' : Spec.map (Spec.preimage w) = w := Spec.map_preimage w
  have hc : Spec.map (CommRingCat.ofHom ((Spec.preimage w).hom.comp (awayBase I e he))) =
      Spec.map (CommRingCat.ofHom φ) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change Spec.map (Spec.preimage w) ≫ Spec.map (CommRingCat.ofHom (awayBase I e he)) = _
    rw [hw', ← awayChart_projection, ← Category.assoc, hw, hq]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hc)

private theorem range_subset_awayChart (d : R) (hd : d ∈ I) (hnd : d ≠ 0)
    (φ : R →+* L) (hφ : Function.Injective φ)
    (q : Spec (CommRingCat.of L) ⟶ Proj (grading I))
    (hq : q ≫ reesProjection I = Spec.map (CommRingCat.ofHom φ)) :
    Set.range q ⊆ Set.range (awayChart I d hd) := by
  classical
  let Z := Spec (CommRingCat.of L)
  let z : Z := ⟨⊥, Ideal.isPrime_bot⟩
  have hsub : Subsingleton Z := inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let S := {e : R // e ∈ I ∧ e ≠ 0}
  let f (e : S) := e.val
  let hf (e : S) := e.property.1
  have hp := iSup_basicOpen_generator_eq_top I f hf (span_nonzero_elements I)
  have hmem : q z ∈ ⨆ e : S, Proj.basicOpen (grading I) (generator I f hf e) := by
    rw [hp]
    trivial
  obtain ⟨e, he⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  have hrange : Set.range q ⊆ Set.range (awayChart I e.val e.property.1) := by
    rintro _ ⟨x, rfl⟩
    rw [show x = z from Subsingleton.elim _ _]
    change q z ∈ (awayChart I e.val e.property.1).opensRange
    rw [Proj.opensRange_awayι]
    exact he
  let w := IsOpenImmersion.lift (awayChart I e.val e.property.1) q hrange
  have hw : w ≫ awayChart I e.val e.property.1 = q := IsOpenImmersion.lift_fac _ _ _
  let ξ := (Spec.preimage w).hom
  have hξ := away_lift_comp_base I e.val e.property.1 φ q hq w hw
  let s := Away.isLocalizationElem (chartGenerator_mem_grading I e.val e.property.1)
    (chartGenerator_mem_grading I d hd)
  have hξs : ξ s ≠ 0 := by
    have heq := congrArg ξ (awayBase_mul_isLocalizationElem I e.val e.property.1 e.property.2 d hd)
    rw [map_mul] at heq
    change (ξ.comp (awayBase I e.val e.property.1)) e.val * ξ s =
      (ξ.comp (awayBase I e.val e.property.1)) d at heq
    rw [hξ] at heq
    intro hz
    rw [hz, mul_zero] at heq
    exact hnd (hφ (heq.symm.trans (map_zero φ).symm))
  have hwz : w z ∈ PrimeSpectrum.basicOpen s := by
    rw [← Spec.map_preimage w]
    change ξ s ∉ (⊥ : Ideal L)
    exact fun h ↦ hξs (Ideal.mem_bot.mp h)
  rintro _ ⟨x, rfl⟩
  rw [show x = z from Subsingleton.elim _ _]
  change q z ∈ (awayChart I d hd).opensRange
  rw [Proj.opensRange_awayι, ← hw, Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen (grading I) (chartGenerator_mem_grading I e.val e.property.1)
      Nat.one_pos (chartGenerator_mem_grading I d hd) Nat.one_pos]
  exact hwz

/-- Two field-valued points of the Rees projective spectrum above the same
embedding of the base domain into a field coincide. -/
theorem reesProj_fieldLift_unique (d : R) (hd : d ∈ I) (hnd : d ≠ 0)
    (φ : R →+* L) (hφ : Function.Injective φ)
    (q₁ q₂ : Spec (CommRingCat.of L) ⟶ Proj (grading I))
    (hq₁ : q₁ ≫ reesProjection I = Spec.map (CommRingCat.ofHom φ))
    (hq₂ : q₂ ≫ reesProjection I = Spec.map (CommRingCat.ofHom φ)) : q₁ = q₂ := by
  let w₁ := IsOpenImmersion.lift (awayChart I d hd) q₁ (range_subset_awayChart I d hd hnd φ hφ q₁ hq₁)
  let w₂ := IsOpenImmersion.lift (awayChart I d hd) q₂ (range_subset_awayChart I d hd hnd φ hφ q₂ hq₂)
  have hw₁ : w₁ ≫ awayChart I d hd = q₁ := IsOpenImmersion.lift_fac _ _ _
  have hw₂ : w₂ ≫ awayChart I d hd = q₂ := IsOpenImmersion.lift_fac _ _ _
  let ξ₁ := (Spec.preimage w₁).hom
  let ξ₂ := (Spec.preimage w₂).hom
  have hξ₁ := away_lift_comp_base I d hd φ q₁ hq₁ w₁ hw₁
  have hξ₂ := away_lift_comp_base I d hd φ q₂ hq₂ w₂ hw₂
  have hξ : ξ₁ = ξ₂ := by
    apply RingHom.ext
    intro x
    obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective (grading I) (chartGenerator_mem_grading I d hd) x
    let b := Away.mk (grading I) (chartGenerator_mem_grading I d hd) m a ha
    have h (ξ : reesAway I d hd →+* L) (hξ : ξ.comp (awayBase I d hd) = φ) :
        φ (d ^ m) * ξ b = φ (a.val.coeff m) := by
      have hb := congrArg ξ (awayBase_mul_mk I d hd hnd m a ha)
      rw [map_mul] at hb
      change (ξ.comp (awayBase I d hd)) (d ^ m) * ξ b =
        (ξ.comp (awayBase I d hd)) (a.val.coeff m) at hb
      rwa [hξ] at hb
    have hne : φ (d ^ m) ≠ 0 := fun hz ↦
      (pow_ne_zero m hnd) (hφ (hz.trans (map_zero φ).symm))
    exact mul_left_cancel₀ hne ((h ξ₁ hξ₁).trans (h ξ₂ hξ₂).symm)
  have hw : w₁ = w₂ := by
    rw [← Spec.map_preimage w₁, ← Spec.map_preimage w₂]
    exact congrArg (fun f : reesAway I d hd →+* L ↦ Spec.map (CommRingCat.ofHom f)) hξ
  rw [← hw₁, ← hw₂, hw]

private theorem injective_of_dominant_spec_map (φ : R →+* L)
    (h : IsDominant (Spec.map (CommRingCat.ofHom φ))) : Function.Injective φ := by
  apply (injective_iff_map_eq_zero φ).mpr
  intro r hr
  by_contra hn
  let U := PrimeSpectrum.basicOpen r
  have hU : (U : Set (PrimeSpectrum R)).Nonempty :=
    ⟨⊥, (PrimeSpectrum.mem_basicOpen r ⊥).mpr fun hh ↦ hn (Ideal.mem_bot.mp hh)⟩
  have hDense : Dense (Set.range (Spec.map (CommRingCat.ofHom φ))) := h.denseRange
  obtain ⟨_, hx, x, rfl⟩ := hDense.inter_open_nonempty (U : Set (PrimeSpectrum R)) U.isOpen hU
  let y := PrimeSpectrum.comap φ (x : PrimeSpectrum L)
  have hy : y ∈ PrimeSpectrum.basicOpen r := hx
  have hnmem := (PrimeSpectrum.mem_basicOpen r y).mp hy
  change φ r ∉ (x : PrimeSpectrum L).asIdeal at hnmem
  rw [hr] at hnmem
  exact hnmem (Ideal.zero_mem _)

/-- A dominant morphism from a field spectrum to the base has at most one Rees Proj lift. -/
theorem reesProj_fieldLift_unique_of_isDominant (d : R) (hd : d ∈ I) (hnd : d ≠ 0)
    (p : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R)) [IsDominant p]
    (q₁ q₂ : Spec (CommRingCat.of L) ⟶ Proj (grading I))
    (hq₁ : q₁ ≫ reesProjection I = p) (hq₂ : q₂ ≫ reesProjection I = p) : q₁ = q₂ := by
  let φ := (Spec.preimage p).hom
  have hφ : Spec.map (CommRingCat.ofHom φ) = p := Spec.map_preimage p
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom φ)) := hφ.symm ▸ ‹IsDominant p›
  exact reesProj_fieldLift_unique I d hd hnd φ (injective_of_dominant_spec_map φ hdom)
    q₁ q₂ (hq₁.trans hφ.symm) (hq₂.trans hφ.symm)

end QtSelection.Geometry.Blowup
