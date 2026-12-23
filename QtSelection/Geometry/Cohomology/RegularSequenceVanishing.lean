import QtSelection.Geometry.Cohomology.AffineCechVanishing
import QtSelection.Geometry.Cohomology.AffineComplementDepth
import QtSelection.Geometry.Cohomology.OpenRestrictionSections
import QtSelection.Geometry.Cohomology.WeightedCechExactness

/-!
# Higher cohomology of open complements

A depth bound along a closed complement controls the derived direct image
of the structure module of the complementary open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Pointwise

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : Scheme.{u}} {U W : X.Opens}

set_option backward.isDefEq.respectTransparency false in
/-- Depth at least `p + 3` at primes outside a finite principal union makes
degree `p + 1` structure cohomology on the union vanish. -/
theorem isZero_structureHgroup_succ_of_principal_primeLocalDepth
    (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)]
    {n : ℕ} (g : Fin n → Γ(X, U)) (p : ℕ)
    (hDepth : ∀ (q : Ideal Γ(X, U)) [q.IsPrime], Ideal.span (Set.range g) ≤ q →
      ((p + 3 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
        (LocalizedModule.AtPrime q Γ(X, U)))) :
    IsZero (Hgroup X.ringCatSheaf (⨆ i, X.basicOpen (g i)) (p + 1)
      (SheafOfModules.unit X.ringCatSheaf)) := by
  let I := Ideal.span (Set.range g)
  let := structureUnit_isQuasicoherent X
  by_cases htop : I = ⊤
  · have hcover : (⨆ i, X.basicOpen (g i)) = U := by
      simpa only [iSup_range'] using (hU.iSup_basicOpen_eq_self_iff (s := Set.range g)).2 htop
    rw [hcover]
    exact Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X _ U hU _ (Nat.succ_pos p)
  · apply isZero_hgroup_succ_of_principalCechExact _ hU g p
    intro j hj
    apply principalCechExact_of_regularListPowers (M := Γ(SheafOfModules.unit X.ringCatSheaf, U))
    intro k hk
    let Ik := Ideal.span (Set.range fun i ↦ g i ^ k)
    have hle : Ik ≤ I := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      have hm : g i ∈ I := Ideal.subset_span (Set.mem_range_self i)
      exact I.pow_mem_of_mem hm k hk)
    have hIk : Ik • (⊤ : Submodule Γ(X, U) Γ(X, U)) < ⊤ := by
      change Ik • (⊤ : Ideal Γ(X, U)) < ⊤
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr htop)
    have hDepthK (q : Ideal Γ(X, U)) [q.IsPrime] (hq : Ik ≤ q) :
        ((p + 3 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
          (LocalizedModule.AtPrime q Γ(X, U))) := by
      apply hDepth q
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ‹q.IsPrime›.mem_of_pow_mem k (hq (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨rs, hlen, hmem, hreg⟩ :=
      QtSelection.Algebra.exists_regular_list_of_primeLocalDepth_ge_of_smulTop_lt_top
        Ik hIk (p + 3) hDepthK
    exact ⟨rs, by omega, hreg.toIsWeaklyRegular, hmem⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise depth criterion over a Noetherian affine open. -/
theorem isZero_structureHgroup_succ_of_affineOpen_complement_depth (hU : IsAffineOpen U)
    [IsNoetherianRing Γ(X, U)] (hWU : W ≤ U) (j : ℕ)
    (hDepth : ∀ p : PrimeSpectrum Γ(X, U), hU.fromSpec p ∉ W →
      ((j + 3 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal Γ(X, U)))) :
    IsZero (Hgroup X.ringCatSheaf W (j + 1) (SheafOfModules.unit X.ringCatSheaf)) := by
  have hc : IsCompact (W : Set X) := by
    have he : hU.fromSpec ''ᵁ hU.fromSpec ⁻¹ᵁ W = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right.mpr hWU]
    rw [← he]
    exact (NoetherianSpace.isCompact
      (hU.fromSpec ⁻¹ᵁ W : Set (Spec Γ(X, U)))).image hU.fromSpec.continuous
  obtain ⟨n, g, hg⟩ := exists_finite_principalCover_of_isCompact hU hWU hc
  rw [← hg]
  refine isZero_structureHgroup_succ_of_principal_primeLocalDepth hU g j ?_
  intro p hp hspan
  let q : PrimeSpectrum Γ(X, U) := ⟨p, hp⟩
  apply hDepth q
  intro hq
  rw [← hg, Opens.mem_iSup] at hq
  obtain ⟨i, hi⟩ := hq
  change q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen (g i) at hi
  rw [hU.fromSpec_preimage_basicOpen] at hi
  exact (PrimeSpectrum.mem_basicOpen _ q).mp hi (hspan (Ideal.subset_span ⟨i, rfl⟩))

/-- Depth along the closed complement controls the higher direct image of
the open immersion in each positive degree. -/
theorem isZero_succRightDerivedOpenStructurePushforward_of_complement_depth
    [IsLocallyNoetherian X] (W : X.Opens) (j : ℕ)
    (hDepth : ∀ (U : X.Opens) (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)),
      hU.fromSpec p ∉ W →
      ((j + 3 : ℕ) : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule.AtPrime p.asIdeal Γ(X, U)))) :
    IsZero (((Scheme.Modules.pushforward W.ι).rightDerived (j + 1)).obj
      (SheafOfModules.unit W.toScheme.ringCatSheaf)) := by
  apply isZero_rightDerivedOpenStructurePushforward_of_localAmbientSectionVanishing W (j + 1)
  intro U x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  change IsAffineOpen V at hV
  let : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  refine ⟨V, hVU, hxV,
    isZero_structureHgroup_succ_of_affineOpen_complement_depth hV inf_le_right j ?_⟩
  intro p hp
  apply hDepth V hV p
  intro hpW
  apply hp
  exact ⟨hpW, hV.opensRange_fromSpec.le ⟨p, rfl⟩⟩

end QtSelection.Geometry.Cohomology
