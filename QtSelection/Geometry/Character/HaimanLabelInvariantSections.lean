import QtSelection.Geometry.Character.HaimanLabelInvariantSheaf

/-!
# Label stabilizer invariants on structure-ring sections

On every open of the Hilbert scheme, the invariant direct-image isomorphism
is the pullback of functions as rings. These ring comparisons respect
restriction.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace QtSelection.Geometry.Character

open Canonical MonomialChart.Atlas

universe u

set_option backward.isDefEq.respectTransparency false

variable (K : Type u) [Field K] [CharZero K] (k : ℕ)

local notation "n" => k + 1
local notation "hn" => Nat.succ_pos k
local notation "H" => hilbertScheme K n
local notation "a" => hilbertToBase K n
local notation "Z" => hilbertUniversalFamilyScheme K a (𝟙 (H))
local notation "π" => hilbertUniversalFamilyToBase K a (𝟙 (H))
local notation "X" => isospectralHilbertScheme K hn
local notation "p" => isospectralToHilbert K hn
local notation "P" => isospectralStructureDirectImage K hn
local notation "B" => hilbertTautologicalStructureDirectImage K k

local notation "ρ" i => isospectralLabelStabilizerAction K k i
local notation "χ" i => (fun _ : orderedChartLabelStabilizer i ↦ (1 : ℤ))

variable (i : OrderedLabel.{u} (k + 1)) (U : (hilbertScheme K (k + 1)).Opens)

section StructureSections

variable {A Y T : Scheme.{u}} {baseSource : Y ⟶ A} {baseTarget : T ⟶ A}
  (f : T ⟶ Y) (h : f ≫ baseSource = baseTarget) (W : A.Opens)

private def structureSectionRingHomOver : Γ(Y, baseSource ⁻¹ᵁ W) →+* Γ(T, baseTarget ⁻¹ᵁ W) :=
  (f.appLE (baseSource ⁻¹ᵁ W) (baseTarget ⁻¹ᵁ W) (by
    change baseTarget ⁻¹ᵁ W ≤ (f ≫ baseSource) ⁻¹ᵁ W
    rw [h])).hom

private theorem structureSectionRingHomOver_eq (x : Γ(Y, baseSource ⁻¹ᵁ W)) :
    structureSectionRingHomOver f h W x = (structurePushforwardMapOver f h).app W x :=
  (structurePushforwardMapOver_app f h W x).symm

private theorem structureSectionRingHomOver_base (r : Γ(A, W)) :
    structureSectionRingHomOver f h W (baseSource.app W r) = baseTarget.app W r := by
  subst baseTarget
  have hComp := Scheme.Hom.comp_appLE f baseSource W ((f ≫ baseSource) ⁻¹ᵁ W) le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hComp
  exact (congrArg (fun m : Γ(A, W) ⟶ Γ(T, (f ≫ baseSource) ⁻¹ᵁ W) ↦ m r) hComp).symm

end StructureSections

private def labelStabilizerSectionRingHom (σ : orderedChartLabelStabilizer i) :
    Γ(X, p ⁻¹ᵁ U) →+* Γ(X, p ⁻¹ᵁ U) :=
  structureSectionRingHomOver (isospectralRelabelIso K hn σ.val).hom
    (isospectralRelabelIso_hom_toHilbert K hn σ.val) U

private theorem labelStabilizerSectionRingHom_eq (σ : orderedChartLabelStabilizer i)
    (x : Γ(X, p ⁻¹ᵁ U)) :
    labelStabilizerSectionRingHom K k i U σ x = ((ρ i) σ).asHom.app U x :=
  structureSectionRingHomOver_eq (isospectralRelabelIso K hn σ.val).hom
    (isospectralRelabelIso_hom_toHilbert K hn σ.val) U x

/-- The invariant functions in the actual structure sections over an open. -/
def isospectralLabelInvariantSectionRing : Subring Γ(X, p ⁻¹ᵁ U) :=
  ⨅ σ : orderedChartLabelStabilizer i, (labelStabilizerSectionRingHom K k i U σ).eqLocus
    (RingHom.id _)

theorem mem_isospectralLabelInvariantSectionRing (x : Γ(X, p ⁻¹ᵁ U)) :
    x ∈ isospectralLabelInvariantSectionRing K k i U ↔
      (show Γ((P), U) from x) ∈ schemeModuleSectionSignSpace (ρ i) (χ i) U := by
  simp only [isospectralLabelInvariantSectionRing, Subring.mem_iInf, RingHom.mem_eqLocus,
    RingHom.id_apply, labelStabilizerSectionRingHom_eq, mem_schemeModuleSectionSignSpace, one_zsmul]

/-- Pull back structure functions to the chosen label, on any open. -/
def isospectralTautologicalLabelSectionRingHom : Γ(Z, π ⁻¹ᵁ U) →+* Γ(X, p ⁻¹ᵁ U) :=
  structureSectionRingHomOver (isospectralToTautologicalLabel K k i)
    (isospectralToTautologicalLabel_comp_base K k i) U

private theorem isospectralTautologicalLabelSectionRingHom_eq (x : Γ(Z, π ⁻¹ᵁ U)) :
    isospectralTautologicalLabelSectionRingHom K k i U x =
      (isospectralTautologicalLabelPullback K k i).app U x :=
  structureSectionRingHomOver_eq (isospectralToTautologicalLabel K k i)
    (isospectralToTautologicalLabel_comp_base K k i) U x

variable [IsAlgClosed K]

/-- The identification of the tautological sections with the label stabilizer invariants
preserves the actual structure-ring operations. -/
def hilbertTautologicalLabelInvariantSectionRingEquiv :
    Γ(Z, π ⁻¹ᵁ U) ≃+* isospectralLabelInvariantSectionRing K k i U := by
  let f := (hilbertTautologicalLabelInvariantIso K k i).hom
  let q := schemeModuleSignEigensheafSectionsEquiv (ρ i) (χ i) U
  let r := isospectralTautologicalLabelSectionRingHom K k i U
  have hf : Function.Bijective (f.app U) := ConcreteCategory.bijective_of_isIso _
  have hr (x : Γ(Z, π ⁻¹ᵁ U)) : (q (f.app U x) : Γ((P), U)) = r x :=
    (schemeModuleSignEigensheafSectionsEquiv_apply_coe (ρ i) (χ i) U (f.app U x)).trans
      ((congrArg (fun d : (B) ⟶ (P) ↦ d.app U x)
        (hilbertTautologicalLabelInvariantIso_hom_ι K k i)).trans
        (isospectralTautologicalLabelSectionRingHom_eq K k i U x).symm)
  let s := r.codRestrict (isospectralLabelInvariantSectionRing K k i U) (fun x ↦
    (mem_isospectralLabelInvariantSectionRing K k i U (r x)).mpr (hr x ▸ (q (f.app U x)).property))
  refine RingEquiv.ofBijective s ⟨?_, ?_⟩
  · intro x y h
    apply hf.1
    apply q.injective
    apply Subtype.ext
    exact (hr x).trans ((congrArg Subtype.val h).trans (hr y).symm)
  · intro y
    let t : schemeModuleSectionSignSpace (ρ i) (χ i) U :=
      ⟨y.val, (mem_isospectralLabelInvariantSectionRing K k i U y.val).mp y.property⟩
    obtain ⟨x, hx⟩ := hf.2 (q.symm t)
    refine ⟨x, Subtype.ext ?_⟩
    change r x = y.val
    rw [← hr, hx, LinearEquiv.apply_symm_apply]

@[simp]
theorem hilbertTautologicalLabelInvariantSectionRingEquiv_apply_coe (x : Γ(Z, π ⁻¹ᵁ U)) :
    (hilbertTautologicalLabelInvariantSectionRingEquiv K k i U x : Γ(X, p ⁻¹ᵁ U)) =
      isospectralTautologicalLabelSectionRingHom K k i U x := rfl

/-- The invariant ring isomorphism is over the functions on the Hilbert open. -/
theorem hilbertTautologicalLabelInvariantSectionRingEquiv_base (r : Γ(H, U)) :
    (hilbertTautologicalLabelInvariantSectionRingEquiv K k i U ((π).app U r) : Γ(X, p ⁻¹ᵁ U)) =
      (p).app U r :=
  structureSectionRingHomOver_base (isospectralToTautologicalLabel K k i)
    (isospectralToTautologicalLabel_comp_base K k i) U r

/-- The ring isomorphisms commute with restricting functions to a smaller open. -/
theorem hilbertTautologicalLabelInvariantSectionRingEquiv_restrict {V : (H).Opens} (h : V ≤ U)
    (x : Γ(Z, π ⁻¹ᵁ U)) :
    (hilbertTautologicalLabelInvariantSectionRingEquiv K k i V
      ((Z).presheaf.map (homOfLE ((Opens.map (π).base).monotone h)).op x) : Γ(X, p ⁻¹ᵁ V)) =
    (X).presheaf.map (homOfLE ((Opens.map (p).base).monotone h)).op
      (hilbertTautologicalLabelInvariantSectionRingEquiv K k i U x : Γ(X, p ⁻¹ᵁ U)) := by
  let y := (Z).presheaf.map (homOfLE ((Opens.map (π).base).monotone h)).op x
  have hV := (hilbertTautologicalLabelInvariantSectionRingEquiv_apply_coe K k i V y).trans
    (isospectralTautologicalLabelSectionRingHom_eq K k i V y)
  have hU := (hilbertTautologicalLabelInvariantSectionRingEquiv_apply_coe K k i U x).trans
    (isospectralTautologicalLabelSectionRingHom_eq K k i U x)
  rw [hV, hU]
  exact PresheafOfModules.naturality_apply (isospectralTautologicalLabelPullback K k i).val
    (homOfLE h).op x

end QtSelection.Geometry.Character
