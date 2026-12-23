import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.OrderedNestedCompatibleChart
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.LengthThree
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.Integral
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.RankOfFlat
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedTripleLowerDimension
import QtSelection.Geometry.Punctual.AffineAltitude
import QtSelection.Geometry.Punctual.IntegralOpenDimension

/-!
# Depth on closed subsets of the length-three ordered projection
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [Algebra ℚ K]

local notation "h₃" => Nat.succ_pos 2
local notation "Z" => isospectralHilbertScheme K h₃
local notation "p" => isospectralToHilbert K h₃

/-- The finite length-three isospectral target has Cohen–Macaulay stalks. -/
theorem lengthThreeIsospectral_stalk_depth_eq_ringKrullDim (x : Z) :
    (IsLocalRing.depth (ModuleCat.of ((Z).presheaf.stalk x) ((Z).presheaf.stalk x)) : WithBot ℕ∞) =
      ringKrullDim ((Z).presheaf.stalk x) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : Flat p := lengthThreeIsospectralToHilbert_flat K
  exact isospectralScheme_depth_eq_ringKrullDim_of_flat K h₃ x

private theorem lengthThreeIsospectral_dim_ge :
    (6 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  let e := isospectralDistinctIso K h₃
  have hd : topologicalKrullDim (orderedDistinctOpen K 3 : Scheme) = (6 : WithBot ℕ∞) :=
    orderedDistinctOpen_topologicalKrullDim K 3
  rw [← hd, ← e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq e.hom]
  exact (isospectralDistinctOpen K h₃).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

private theorem primeQuotient_dim_le_of_isInducing {X : Scheme.{u}} {A : CommRingCat.{u}}
    (c : Spec A ⟶ X) (hc : Topology.IsInducing c) (z : Spec A)
    (C : Set X) (hC : IsClosed C) (s : ℕ) (hCdim : topologicalKrullDim C ≤ s)
    (hzC : c z ∈ C) : ringKrullDim (A ⧸ z.asIdeal) ≤ s := by
  let I := z.asIdeal
  let q := Ideal.Quotient.mk I
  let j : Spec (CommRingCat.of (A ⧸ I)) ⟶ Spec A := Spec.map (CommRingCat.ofHom q)
  have hClosed : IsClosed (c ⁻¹' C) := hC.preimage c.continuous
  have hLocus : PrimeSpectrum.zeroLocus I ⊆ c ⁻¹' C := by
    rw [← PrimeSpectrum.closure_singleton]
    exact closure_minimal (Set.singleton_subset_iff.mpr hzC) hClosed
  have hj : ∀ t : Spec (CommRingCat.of (A ⧸ I)), c (j t) ∈ C := by
    intro t
    apply hLocus
    rw [PrimeSpectrum.mem_zeroLocus]
    intro a ha
    change q a ∈ t.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact t.asIdeal.zero_mem
  have he : Topology.IsInducing (fun t : Spec (CommRingCat.of (A ⧸ I)) ↦ c (j t)) :=
    hc.comp (show Topology.IsInducing j from by
      have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
      exact j.isClosedEmbedding.isInducing)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (he.codRestrict hj).topologicalKrullDim_le.trans hCdim

omit [Algebra ℚ K] in
private theorem ringKrullDim_stalk_ge_of_closed_dimension {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]
    (C : Set X) (hC : IsClosed C) (r s : ℕ)
    (hd : ((r + s : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (hCdim : topologicalKrullDim C ≤ s) (x : X) (hx : x ∈ C) :
    (r : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  let U := X.affineOpenCover
  obtain ⟨i, z, hz⟩ := U.openCover.exists_eq x
  change U.I₀ at i
  change Spec (U.X i) at z
  let A := U.X i
  let c : Spec A ⟶ X := U.f i
  have hz' : c z = x := hz
  let : IsOpenImmersion c := U.map_prop i
  let : Nonempty (Spec A) := ⟨z⟩
  let : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ‹Nonempty (Spec A)›
  let : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion c)
  let : Algebra K A := (Spec.preimage (c ≫ f)).hom.toAlgebra
  have hSpec : Spec.algebraMap K A = c ≫ f := Spec.map_preimage _
  have hf : LocallyOfFiniteType (c ≫ f) := inferInstance
  let : Algebra.FiniteType K A := by
    apply RingHom.finiteType_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    change LocallyOfFiniteType (Spec.algebraMap K A)
    exact hSpec.symm ▸ hf
  have hA : ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A := hd.trans_eq
    ((Punctual.topologicalKrullDim_spec_eq_of_isOpenImmersion K f c).symm.trans
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A))
  let I := z.asIdeal
  have hQ : ringKrullDim (A ⧸ I) ≤ s :=
    primeQuotient_dim_le_of_isInducing c c.isOpenEmbedding.isInducing z C hC s hCdim (hz'.symm ▸ hx)
  have hh := Punctual.nat_le_height_of_ringKrullDim_quotient_le K A I r s hA hQ
  have : IsIso (c.stalkMap z) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 z
  let e := ((asIso (c.stalkMap z)) ≪≫ Spec.stalkIso A z).commRingCatIsoToRingEquiv
  rw [← hz', ringKrullDim_eq_of_ringEquiv e,
    IsLocalization.AtPrime.ringKrullDim_eq_height I (Localization.AtPrime I)]
  exact_mod_cast hh

/-- The length-three isospectral target has depth at least three along
each closed subset of dimension at most three. -/
theorem lengthThreeIsospectral_stalk_depth_ge_three_of_closed_dimension
    (C : Set Z) (hC : IsClosed C) (hDim : topologicalKrullDim C ≤ 3) (x : Z) (hx : x ∈ C) :
    (3 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of ((Z).presheaf.stalk x) ((Z).presheaf.stalk x)) := by
  have hd := ringKrullDim_stalk_ge_of_closed_dimension K (isospectralToBase K h₃)
    C hC 3 3 (lengthThreeIsospectral_dim_ge K) hDim x hx
  rw [← lengthThreeIsospectral_stalk_depth_eq_ringKrullDim K x] at hd
  exact WithBot.coe_le_coe.mp hd

/-- Under finite flatness over the ordinary incidence, the ordered source
has depth at least three along every closed subset of dimension at most three. -/
theorem orderedNestedLengthThree_stalk_depth_ge_three_of_closed_dimension
    [Flat (orderedNestedFirstToNested K 1)]
    (C : Set (orderedNestedFirstScheme K 1)) (hC : IsClosed C) (hDim : topologicalKrullDim C ≤ 3)
    (x : orderedNestedFirstScheme K 1) (hx : x ∈ C) :
    (3 : ℕ∞) ≤ IsLocalRing.depth (ModuleCat.of
      ((orderedNestedFirstScheme K 1).presheaf.stalk x)
      ((orderedNestedFirstScheme K 1).presheaf.stalk x)) := by
  obtain ⟨D, E, hDE, z, rfl⟩ := exists_orderedNestedCompatibleChart_at K 1 x
  let A := orderedNestedCompatibleChartRing K 1 D E
  let c := orderedNestedCompatibleChartInclusion K 1 D E
  have : IsOpenImmersion c := orderedNestedCompatibleChartInclusion_isOpenImmersion K 1 D E
  obtain ⟨Q, hQ, hQz⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ z.asIdeal)
  have : Q.IsPrime := hQ.isPrime
  let B := A ⧸ Q
  let q := Ideal.Quotient.mk Q
  let j : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom q)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let e := Ideal.primeSpectrumQuotientOrderIsoZeroLocus Q
  let z' : PrimeSpectrum B := e.symm ⟨z, hQz⟩
  have hz' : PrimeSpectrum.comap q z' = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hQz⟩)
  have hj : (j ≫ c) z' ∈ C := by
    rw [Scheme.Hom.comp_apply]
    change c (PrimeSpectrum.comap q z') ∈ C
    rw [hz']
    exact hx
  have hc : Topology.IsInducing (j ≫ c) := c.isOpenEmbedding.isInducing.comp j.isClosedEmbedding.isInducing
  have hQdim : ((3 + 3 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim B :=
    (orderedNestedCompatibleChartRing_component_dim K 1 D E hDE Q hQ).ge
  have hquot : ringKrullDim (B ⧸ z'.asIdeal) ≤ 3 :=
    primeQuotient_dim_le_of_isInducing (j ≫ c) hc z' C hC 3 hDim hj
  have hHeight : (3 : ℕ∞) ≤ z'.asIdeal.height :=
    Punctual.nat_le_height_of_ringKrullDim_quotient_le K B z'.asIdeal 3 3 hQdim hquot
  have hCompare : z'.asIdeal.height ≤ z.asIdeal.height := by
    simpa only [PrimeSpectrum.height_eq_orderHeight, hz'] using
      Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap q)
        (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective) z'
  have : IsIso (c.stalkMap z) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 z
  let t := ((asIso (c.stalkMap z)) ≪≫ Spec.stalkIso (CommRingCat.of A) z).commRingCatIsoToRingEquiv
  have hLocal : ((3 : ℕ∞) : WithBot ℕ∞) ≤
      ringKrullDim ((orderedNestedFirstScheme K 1).presheaf.stalk (c z)) := by
    rw [ringKrullDim_eq_of_ringEquiv t,
      IsLocalization.AtPrime.ringKrullDim_eq_height z.asIdeal (Localization.AtPrime z.asIdeal)]
    exact WithBot.coe_le_coe.mpr (hHeight.trans hCompare)
  rw [← orderedNestedFirst_stalk_depth_eq_krullDim_of_flat K 1 (c z)] at hLocal
  exact WithBot.coe_le_coe.mp hLocal

end QtSelection.Geometry.MonomialChart.Atlas
