import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AlternantBlowupChart

/-!
# The common generic ordered configuration of the Ferrers charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] {n : ℕ}

local notation "B" => OrderedCoordinateRing K n
local notation "F" => FractionRing B
local notation "W" => Spec (CommRingCat.of F)

omit [Algebra ℚ K] [IsAlgClosed K] in
/-- The generic ordered configuration over the rational function field of
the ordered plane. -/
def orderedConfigurationGenericPoint (n : ℕ) :
    Spec (CommRingCat.of (FractionRing (OrderedCoordinateRing K n))) ⟶ orderedPointSpace K n :=
  Spec.map (CommRingCat.ofHom (algebraMap (OrderedCoordinateRing K n) _))

private theorem specMap_isDominant_of_injective {R T : Type u} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Injective f) : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
  constructor
  change DenseRange (PrimeSpectrum.comap f)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

omit [Algebra ℚ K] [IsAlgClosed K] in
instance orderedConfigurationGenericPoint_isDominant (n : ℕ) :
    IsDominant (orderedConfigurationGenericPoint K n) :=
  specMap_isDominant_of_injective _ (IsFractionRing.injective (OrderedCoordinateRing K n) _)

variable (D : FerrersIndex.{u} n) (hn : 0 < n)

local notation "δ" => orderedPolynomialAlternant K (ferrersWords D)
local notation "Q" => Localization.Away δ
local notation "A" => reducedOrderedChartRing K D

/-- Include the elementary localization of the ordered coordinate ring in its fraction field. -/
def ferrersLocalizationToFractionRing : Q →+* F :=
  IsLocalization.Away.lift δ (IsUnit.mk0 _ (fun hz ↦
    orderedPolynomialFerrersAlternant_ne_zero K D hn
      (IsFractionRing.injective B F (hz.trans (map_zero (algebraMap B F)).symm))))

@[simp]
theorem ferrersLocalizationToFractionRing_algebraMap (p : B) :
    ferrersLocalizationToFractionRing K D hn (algebraMap B Q p) = algebraMap B F p :=
  IsLocalization.Away.lift_eq _ _ _

theorem ferrersLocalizationToFractionRing_injective :
    Function.Injective (ferrersLocalizationToFractionRing K D hn) := by
  unfold ferrersLocalizationToFractionRing IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  exact ⟨fun h ↦ congrArg (algebraMap B F)
    (IsLocalization.injective Q (powers_le_nonZeroDivisors_of_noZeroDivisors
      (orderedPolynomialFerrersAlternant_ne_zero K D hn)) h),
    fun h ↦ congrArg (algebraMap B Q) (IsFractionRing.injective B F h)⟩

/-- The generic ordered configuration, realized on this actual Ferrers chart. -/
def isospectralChartGenericPoint : W ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom ((ferrersLocalizationToFractionRing K D hn).comp
    (reducedOrderedChartToAlternantLocalization K D hn)))

instance isospectralChartGenericPoint_isDominant : IsDominant (isospectralChartGenericPoint K D hn) :=
  specMap_isDominant_of_injective _ ((ferrersLocalizationToFractionRing_injective K D hn).comp
    (reducedOrderedChartToAlternantLocalization_injective K D hn))

@[reassoc (attr := simp)]
theorem isospectralChartGenericPoint_toOrdered :
    isospectralChartGenericPoint K D hn ≫ isospectralChartInclusion K hn D ≫
      isospectralToOrderedPoints K hn = orderedConfigurationGenericPoint K n := by
  rw [isospectralChartInclusion_toOrderedPoints, isospectralChartGenericPoint, orderedConfigurationGenericPoint,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : B →+* F ↦ Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro p
  change ferrersLocalizationToFractionRing K D hn
    (reducedOrderedChartToAlternantLocalization K D hn (reducedOrderedChartOrderedHom K D p)) = _
  rw [reducedOrderedChartToAlternantLocalization_ordered, ferrersLocalizationToFractionRing_algebraMap]

variable {D}

omit [Algebra ℚ K] [IsAlgClosed K] in
private theorem genericOrderedConfig_mem_distinct (x : W) :
    orderedConfigurationGenericPoint K n x ∈ orderedDistinctOpen K n := by
  obtain ⟨y, hy⟩ := (orderedConfigurationGenericPoint K n).denseRange.exists_mem_open
    (orderedDistinctOpen K n).isOpen (orderedDistinctOpen_nonempty K)
  rw [Subsingleton.elim x y]
  exact hy

omit [IsAlgClosed K] in
/-- The generic ordered configuration has a unique lift to the reduced
isospectral scheme, independent of the Ferrers chart used to realize it. -/
theorem isospectralGenericPoint_eq (hn : 0 < n)
    (g h : W ⟶ isospectralHilbertScheme K hn)
    (hg : g ≫ isospectralToOrderedPoints K hn = orderedConfigurationGenericPoint K n)
    (hh : h ≫ isospectralToOrderedPoints K hn = orderedConfigurationGenericPoint K n) : g = h := by
  let V := isospectralDistinctOpen K hn
  let e := isospectralDistinctIso K hn
  have hrange (f : W ⟶ isospectralHilbertScheme K hn)
      (hf : f ≫ isospectralToOrderedPoints K hn = orderedConfigurationGenericPoint K n) :
      Set.range f ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (f ≫ isospectralToOrderedPoints K hn) z ∈ orderedDistinctOpen K n
    rw [hf]
    exact genericOrderedConfig_mem_distinct K z
  let g' := IsOpenImmersion.lift V.ι g (hrange g hg)
  let h' := IsOpenImmersion.lift V.ι h (hrange h hh)
  have he : e.hom ≫ (orderedDistinctOpen K n).ι = V.ι ≫ isospectralToOrderedPoints K hn :=
    isospectralDistinctToOrdered_comp_ι K hn
  have hw : (g' ≫ e.hom) ≫ (orderedDistinctOpen K n).ι =
      (h' ≫ e.hom) ≫ (orderedDistinctOpen K n).ι := by
    rw [Category.assoc g', Category.assoc h', he, ← Category.assoc g', ← Category.assoc h',
      show g' ≫ V.ι = g from IsOpenImmersion.lift_fac _ _ _,
      show h' ≫ V.ι = h from IsOpenImmersion.lift_fac _ _ _, hg, hh]
  have h'Eq : g' = h' := (cancel_mono e.hom).mp ((cancel_mono (orderedDistinctOpen K n).ι).mp hw)
  simpa only [g', h', IsOpenImmersion.lift_fac] using congrArg (· ≫ V.ι) h'Eq

end QtSelection.Geometry.MonomialChart.Atlas
