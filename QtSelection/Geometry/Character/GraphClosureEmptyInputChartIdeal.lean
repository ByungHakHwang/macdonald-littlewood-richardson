import QtSelection.Geometry.Character.GraphClosureEmptyInputAmbient
import QtSelection.Geometry.Character.GraphClosureGlobalSignChartQuotient
import QtSelection.Geometry.AffineFamily.ContainmentIdeal

/-!
# The diagonal ideal on a normalized empty-input graph chart

The two surviving families have the same rank. On every affine coefficient
quotient, containment of the input in the output therefore forces equality.
Testing the pullback of the Hilbert diagonal on these quotients identifies
its actual section kernel with the coefficient containment ideal.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Character

open AffineFamily MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

set_option backward.isDefEq.respectTransparency false

private theorem emptyInput_quotientSpec_factors_iff {R : Type u} [CommRing R] (I J : Ideal R) :
    (∃ a : Spec (CommRingCat.of (R ⧸ J)) ⟶ Spec (CommRingCat.of (R ⧸ I)),
      a ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) ↔ I ≤ J := by
  constructor
  · rintro ⟨a, ha⟩ r hr
    rw [← Spec.map_preimage a, ← Spec.map_comp] at ha
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ha)) r
    change (Spec.preimage a).hom (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r at h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← h, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
  · intro h
    refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h)), ?_⟩
    rw [← Spec.map_comp]
    rfl

section FamilyPair

set_option quotPrecheck false
set_option hygiene false
local notation "base" => ferrersToBase K hn
local notation "diag" => emptyInputGraphDiagonal K hn
local notation "c" => familyInputPair (S := K) hn hn F H
set_option hygiene true

variable {K R : Type u} [CommRing K] [CommRing R] [Algebra K R] {n : ℕ}
  (hn : 0 < n) (F H : AffineFamily PlaneVar R n)

private theorem emptyInputFamilyPair_factor_iff (I : Ideal R) :
    (∃ z : Spec (CommRingCat.of (R ⧸ I)) ⟶ ferrersScheme K hn,
      z ≫ diag = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ c) ↔
        F.containmentIdeal H ≤ I := by
  let T := R ⧸ I
  let q : R →ₐ[K] T := IsScalarTower.toAlgHom K R T
  let t := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let F' := F.baseChange q.toRingHom
  let H' := H.baseChange q.toRingHom
  have hF : (t ≫ c) ≫ pullback.fst base base = familyToFerrers (S := K) hn F' := by
    rw [Category.assoc, familyInputPair_fst]
    exact (familyToFerrers_natural (S := K) hn F q).symm
  have hH : (t ≫ c) ≫ pullback.snd base base = familyToFerrers (S := K) hn H' := by
    rw [Category.assoc, familyInputPair_snd]
    exact (familyToFerrers_natural (S := K) hn H q).symm
  rw [AffineFamily.containmentIdeal_le_iff_containsModulo]
  change (∃ z : Spec (CommRingCat.of T) ⟶ ferrersScheme K hn, z ≫ diag = t ≫ c) ↔
    H'.ideal ≤ F'.ideal
  constructor
  · rintro ⟨z, hz⟩
    have h₁ : z = familyToFerrers (S := K) hn F' := by
      rw [← hF, ← hz]
      simp [Category.assoc, emptyInputGraphDiagonal]
    have h₂ : z = familyToFerrers (S := K) hn H' := by
      rw [← hH, ← hz]
      simp [Category.assoc, emptyInputGraphDiagonal]
    have hEq : H' = F' := familyToFerrers_injective (S := K) hn (h₂.symm.trans h₁)
    exact (congrArg AffineFamily.ideal hEq).le
  · intro hLe
    have hEq := AffineFamily.eq_of_ideal_le H' F' hLe
    refine ⟨familyToFerrers (S := K) hn F', ?_⟩
    apply pullback.hom_ext
    · rw [hF]
      simp [Category.assoc, emptyInputGraphDiagonal]
    · rw [hH, hEq]
      simp [Category.assoc, emptyInputGraphDiagonal]

set_option maxHeartbeats 1000000 in
/-- For equal-rank families, the pullback of the Hilbert diagonal is the
spectrum of the quotient by their containment ideal. -/
theorem emptyInputFamilyPair_exists_specIso :
    ∃ e : pullback c diag ≅ Spec (CommRingCat.of (R ⧸ F.containmentIdeal H)),
      pullback.fst c diag =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (F.containmentIdeal H))) := by
  let _ : IsClosedImmersion diag := inferInstanceAs (IsClosedImmersion (pullback.diagonal base))
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp
    (inferInstance : IsClosedImmersion (pullback.fst c diag))
  have hFactor (J : Ideal R) : I ≤ J ↔
      ∃ z : Spec (CommRingCat.of (R ⧸ J)) ⟶ ferrersScheme K hn,
        z ≫ diag = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ c := by
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    constructor
    · intro hIJ
      obtain ⟨a, ha⟩ := (emptyInput_quotientSpec_factors_iff I J).mpr hIJ
      refine ⟨a ≫ e.inv ≫ pullback.snd c diag, ?_⟩
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc e.inv,
        he, Iso.inv_hom_id_assoc, ← Category.assoc a, ha]
    · rintro ⟨z, hz⟩
      let a := pullback.lift q z hz.symm
      apply (emptyInput_quotientSpec_factors_iff I J).mp
      refine ⟨a ≫ e.hom, ?_⟩
      rw [Category.assoc, ← he, pullback.lift_fst]
  have hLe (J : Ideal R) : I ≤ J ↔ F.containmentIdeal H ≤ J :=
    (hFactor J).trans (emptyInputFamilyPair_factor_iff hn F H J)
  have hEq : I = F.containmentIdeal H := le_antisymm
    ((hLe _).mpr le_rfl) ((hLe _).mp le_rfl)
  subst I
  exact ⟨e, he⟩

end FamilyPair

section Chart

variable (K : Type u) [Field K] {n : ℕ}
  (D L : FerrersIndex.{u} n) (R : Type u) [CommRing R] [Algebra K R]
  [Algebra (CoordinateRing K (ferrersWords D)) R]
  [Algebra (CoordinateRing K (ferrersWords L)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
  [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
  (hn : 0 < n)

local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "c" => hilbertChartInputPair K D L R hn hn
local notation "B" => emptyInputGraphAmbient K hn
local notation "diag" => emptyInputGraphDiagonal K hn
local notation "J" => AffineFamily.containmentIdeal F H

private theorem emptyInputHilbertChart_eq_familyPair :
    c = familyInputPair (S := K) hn hn F H := by
  apply pullback.hom_ext
  · rw [hilbertChartInputPair, pullback.lift_fst, familyInputPair_fst, chartAffineFamily_toFerrers]
    rfl
  · rw [hilbertChartInputPair, pullback.lift_snd, familyInputPair_snd, chartAffineFamily_toFerrers]
    rfl

set_option maxHeartbeats 1000000 in
/-- On an affine chart, the coefficient containment ideal of the surviving
families is the section kernel of the actual diagonal closed immersion. -/
theorem emptyInputGraphDiagonal_chart_containment_mem_iff_kernel (hc : IsOpenImmersion c)
    (r : letI := hc; Γ(B, (c).opensRange)) :
    letI := hc
    (graphAmbientChartSectionIso c).hom r ∈ J ↔
      r ∈ RingHom.ker ((diag).app (c).opensRange).hom := by
  let _ : IsOpenImmersion c := hc
  have hIso : ∃ e : pullback c diag ≅ Spec (CommRingCat.of (R ⧸ J)),
      pullback.fst c diag = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
    rw [emptyInputHilbertChart_eq_familyPair K D L R hn]
    exact emptyInputFamilyPair_exists_specIso hn F H
  obtain ⟨e, he⟩ := hIso
  let q := Spec.algebraMap R (R ⧸ J)
  let p := e.inv ≫ pullback.snd c diag
  have hq : e.inv ≫ pullback.fst c diag = q := by
    rw [he, Iso.inv_hom_id_assoc]
    rfl
  have hp : IsPullback q p c diag :=
    IsPullback.of_iso_pullback ⟨by
      calc
        q ≫ c = e.inv ≫ pullback.fst c diag ≫ c := by rw [← hq, Category.assoc]
        _ = e.inv ≫ pullback.snd c diag ≫ diag :=
          congrArg (e.inv ≫ ·) (pullback.condition (f := c) (g := diag))
        _ = p ≫ diag := (Category.assoc _ _ _).symm⟩ e.symm hq rfl
  have hBase := graphChartSectionIso_base c hp r
  change (graphAmbientChartSectionIso c).hom r ∈ J ↔ (diag).app (c).opensRange r = 0
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change algebraMap R (R ⧸ J) ((graphAmbientChartSectionIso c).hom r) = 0 ↔
    (diag).app (c).opensRange r = 0
  rw [← hBase]
  exact (graphChartSectionIso hp).commRingCatIsoToRingEquiv.map_eq_zero_iff

end Chart

end QtSelection.Geometry.Character
