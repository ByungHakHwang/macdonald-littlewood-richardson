import QtSelection.Geometry.Polygraph.ArrangementDegreeEvaluation
import QtSelection.Geometry.Polygraph.RankTwoCommonBasis
import QtSelection.Geometry.Polygraph.RankTwoDegree

/-!
# Haiman's common ideal basis for the rank-two polygraph
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph.RankTwo

universe u

variable (K : Type u) [Field K] {l : ℕ}

local notation "A" => CoordinateRing K (Fin 2) (Fin l)
local notation "V" => VerticalRing K (Fin 2)
local notation "F" => FractionRing V
local notation "N" => (Fin l → Fin 2) → MvPolynomial (Fin 2) F
local notation "ev" => evalHorizontalSections K (Fin 2) (Fin l)
local notation "proj" => sectionDegreeProjection K (Fin 2) (Fin l)
local notation "H" => horizontalComponent K (Fin 2) (Fin l)

variable (m r k : ℕ)

local notation "J" => prefixArrangementIdeal K 2 l m r k
local notation "D" d:max => SectionDegree K (Fin 2) (Fin l) d
local notation "L" d:max => LinearMap.ker (arrangementDegreeRestriction m (labelPrefix 2 r) (labelPrefix l k) d K)
local notation "E" d:max => SelectedBasisDegreeIndex l m r k d
local notation "U" => Submodule.span F ((fun i : BasisIndex l ↦ ev (canonicalBasis K l i)) ''
  arrangementSelected l m r k)

private def sectionDegreeInclusion (d : ℕ) : (D d) →ₗ[F] N :=
  (MvPolynomial.homogeneousSubmodule (Fin 2) F d).subtype.compLeft _

private theorem sectionDegreeInclusion_projection (d : ℕ) (a : A) :
    sectionDegreeInclusion K d (proj d a) = ev (H d a) := by
  funext f
  exact (evalHorizontalSections_component K (Fin 2) (Fin l) d a f).symm

private theorem projection_mem_arrangementDegreeKernel (d : ℕ) (a : A) (ha : a ∈ J) :
    proj d a ∈ L d := by
  apply (sectionDegreeProjection_mem_arrangementDegreeKernel_iff m (labelPrefix 2 r) (labelPrefix l k) d K a).mpr
  funext i
  rw [arrangementDegreeEvaluation_apply, Pi.zero_apply]
  exact (mem_arrangementIdeal_iff_horizontalCoeffs K (Fin 2) (Fin l) m (labelPrefix 2 r) (labelPrefix l k) a).mp
    ha i.val.1 i.val.2.val i.property

private def selectedDegreeGenerator (d : ℕ) (i : E d) : L d :=
  ⟨proj d (canonicalBasis K l i.val), projection_mem_arrangementDegreeKernel K m r k d _
    ((canonicalBasis_mem_arrangementIdeal_iff K m r k i.val).mpr i.property.2)⟩

private def arrangementDegreeInclusion (d : ℕ) : (L d) →ₗ[F] N :=
  (sectionDegreeInclusion K d).comp (L d).subtype

private theorem arrangementDegreeInclusion_generator (d : ℕ) (i : E d) :
    arrangementDegreeInclusion K m r k d (selectedDegreeGenerator K m r k d i) =
      ev (canonicalBasis K l i.val) := by
  change sectionDegreeInclusion K d (proj d (canonicalBasis K l i.val)) = _
  simp only [sectionDegreeInclusion_projection, canonicalBasis_apply]
  have h : basisHorizontalDegree i.val = d := i.property.1
  have hfix := basisFamily_horizontalComponent K i.val
  rw [h] at hfix
  exact congrArg ev hfix

private theorem span_eq_of_card {G W I : Type*} [Field G] [AddCommGroup W] [Module G W]
    (S : Submodule G W) {v : I → W} (hW : Module.Finite G W) (hI : Finite I)
    (hLi : LinearIndependent G v) (hIn : ∀ i, v i ∈ S)
    (hCard : Nat.card I = Module.finrank G S) : Submodule.span G (Set.range v) = S := by
  let := hW
  let := hI
  let : Fintype I := Fintype.ofFinite I
  have hSpan : Submodule.span G (Set.range v) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hIn)
  apply le_antisymm hSpan
  by_contra hNot
  have hStrict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hSpan hNot)
  rw [finrank_span_eq_card hLi, ← Nat.card_eq_fintype_card, hCard] at hStrict
  exact (Nat.lt_irrefl _) hStrict

private theorem degreeSpace_finite (d : ℕ) : Module.Finite F (SectionDegree K (Fin 2) (Fin l) d) := by
  classical
  let : Fintype {e : Fin 2 →₀ ℕ // e.degree = d} :=
    Fintype.ofEquiv _ (horizontalExponentEquiv (Fin 2) d).symm
  exact Module.Finite.of_basis
    (Pi.basis (fun _ : Fin l → Fin 2 ↦ horizontalHomogeneousMonomialBasis K (Fin 2) d))

private theorem selectedDegreeIndex_finite (d : ℕ) : Finite (E d) := by
  let sectionFinite : Finite (SelectedSectionDegreeIndex l m r k d) :=
    @Finite.of_injective _ (HorizontalDegreePair (Fin 2) (Fin l) d) (horizontalDegreePair_finite d)
      Subtype.val Subtype.val_injective
  exact @Finite.of_injective _ _ sectionFinite _ (selectedBasisDegreeIndexEquiv l m r k d).injective

private theorem selectedDegreeIndex_card (d : ℕ) : Nat.card (E d) = Module.finrank F (L d) := by
  rw [Nat.card_congr (selectedBasisDegreeIndexEquiv l m r k d), arrangementDegreeKernel_finrank]

private def selectedDegreeProjection (d : ℕ) (i : E d) : D d :=
  proj d (canonicalBasis K l i.val)

private theorem linearIndependent_selectedDegreeProjection (d : ℕ) :
    LinearIndependent F (selectedDegreeProjection (l := l) K m r k d) := by
  apply LinearIndependent.of_comp (sectionDegreeInclusion K d)
  change LinearIndependent F (fun i : E d ↦
    arrangementDegreeInclusion K m r k d (selectedDegreeGenerator K m r k d i))
  simp only [arrangementDegreeInclusion_generator]
  exact (linearIndependent_genericCanonicalBasis (l := l) K).comp _ Subtype.val_injective

private theorem selectedDegreeProjection_mem (d : ℕ) (i : E d) :
    selectedDegreeProjection K m r k d i ∈ L d :=
  (selectedDegreeGenerator K m r k d i).property

private theorem span_selectedDegreeProjection_eq (d : ℕ) :
    Submodule.span F (Set.range (selectedDegreeProjection (l := l) K m r k d)) = L d := by
  let W := SectionDegree K (Fin 2) (Fin l) d
  let wAdd : AddCommGroup W := inferInstanceAs (AddCommGroup (D d))
  let wMod : Module F W := inferInstanceAs (Module F (D d))
  let fieldF : Field F := inferInstance
  let v : (E d) → W := selectedDegreeProjection (l := l) K m r k d
  have hFin : Module.Finite F W := degreeSpace_finite (l := l) K d
  have hIndex : Finite (E d) := selectedDegreeIndex_finite (l := l) m r k d
  have hLi : LinearIndependent F v := linearIndependent_selectedDegreeProjection (l := l) K m r k d
  have hBound (S : Submodule F W) (hIn : ∀ i, v i ∈ S)
      (hCard : Nat.card (E d) = Module.finrank F S) :
      Submodule.span F (Set.range v) = S :=
    @span_eq_of_card F W (E d) fieldF wAdd wMod S v hFin hIndex hLi hIn hCard
  let S : Submodule F W := L d
  have hIn : ∀ i, v i ∈ S := selectedDegreeProjection_mem (l := l) K m r k d
  have hCard : Nat.card (E d) = Module.finrank F S := selectedDegreeIndex_card (l := l) K m r k d
  exact hBound S hIn hCard

private theorem genericSpan_of_mem_arrangement (a : A) (ha : a ∈ J) : ev a ∈ U := by
  obtain ⟨s, hs⟩ := exists_sum_coordinateRingHomogeneousComponent K (Fin 2) (Fin l)
    QtSelection.Geometry.Polygraph.horizontalDegreeWeight a
  change ∑ d ∈ s, H d a = a at hs
  rw [← hs, map_sum]
  apply Submodule.sum_mem
  intro d _
  have hMap : Submodule.span F (Set.range (selectedDegreeProjection (l := l) K m r k d)) ≤
      (U).comap (sectionDegreeInclusion K d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change arrangementDegreeInclusion K m r k d (selectedDegreeGenerator K m r k d i) ∈ U
    rw [arrangementDegreeInclusion_generator]
    exact Submodule.subset_span ⟨i.val, i.property.2, rfl⟩
  have hp : proj d a ∈ Submodule.span F (Set.range (selectedDegreeProjection (l := l) K m r k d)) := by
    rw [span_selectedDegreeProjection_eq]
    exact projection_mem_arrangementDegreeKernel K m r k d a ha
  have h := hMap hp
  change sectionDegreeInclusion K d (proj d a) ∈ U at h
  rwa [sectionDegreeInclusion_projection] at h

/-- The indexed portion defined by Haiman's equation (98) spans each ideal `I(m,r,k)` over the
original vertical polynomial ring, as in Haiman's Lemma 4.6.2. -/
theorem arrangementIdeal_eq_span_canonicalBasis :
    (J).restrictScalars V = Submodule.span V (canonicalBasis K l '' arrangementSelected l m r k) :=
  arrangementIdeal_eq_span_canonicalBasis_of_genericSpan K m r k (genericSpan_of_mem_arrangement K m r k)

/-- The common ambient basis, restricted to the indices in Haiman's equation (98), as a basis of
the actual arrangement ideal over the vertical coefficients. -/
def arrangementBasis :
    Module.Basis (arrangementSelected l m r k) V ↥((J).restrictScalars V) := by
  let b : arrangementSelected l m r k → A := fun i ↦ canonicalBasis K l i.val
  have hLi : LinearIndependent V b := (canonicalBasis K l).linearIndependent.comp _ Subtype.val_injective
  have hSpan : Submodule.span V (Set.range b) = (J).restrictScalars V := by
    rw [arrangementIdeal_eq_span_canonicalBasis]
    congr 1
    exact (Set.range_comp' _ _).trans (congrArg _ Subtype.range_coe)
  exact (Module.Basis.span hLi).map (LinearEquiv.ofEq _ _ hSpan)

@[simp]
theorem arrangementBasis_apply (i : arrangementSelected l m r k) :
    (arrangementBasis K m r k i : A) = canonicalBasis K l i.val := by
  simp only [arrangementBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

end QtSelection.Geometry.Polygraph.RankTwo
