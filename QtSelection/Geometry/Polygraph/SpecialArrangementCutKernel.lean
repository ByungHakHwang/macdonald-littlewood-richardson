import QtSelection.Geometry.Polygraph.SpecialArrangementCutEquiv
import QtSelection.Geometry.Polygraph.SpecialArrangementNestedBasis

/-!
# Nested special arrangements as actual nested cuts

The polynomial presentation intertwines the restriction maps. It therefore
identifies the special kernel and its extended ground ideals with the
corresponding ideals in the larger cut quotient.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι (Unit ⊕ κ)
local notation "D" => CoordinateRing K ι κ
local notation "B" => SpecialArrangementRing K ι κ
local notation "c" => Sum.inr (Sum.inl ())
local notation "J" o:max a:max =>
  assignmentFamilyCutIdeal K ι (Unit ⊕ κ) (specialArrangementFamily ι κ o a) c
local notation "ins" => addedRelabelHom K ι (Sum.inr : κ → Unit ⊕ κ)

variable (added : Finset κ)

/-- Enlarging the eligible original labels decreases the actual cut ideal. -/
theorem specialArrangementCutIdeal_antitone_original :
    Antitone (fun original : Finset ι ↦ J original added) := by
  intro small large h x hx
  rw [mem_assignmentFamilyCutIdeal_iff] at hx ⊢
  intro f
  have hf : f.val ∈ specialArrangementFamily ι κ large added :=
    ⟨h f.property.1, f.property.2⟩
  exact hx ⟨f.val, hf⟩

variable {small large : Finset ι} (h : small ⊆ large)

local notation "qL" => Ideal.Quotient.mk (J large added)
local notation "qS" => Ideal.Quotient.mk (J small added)
local notation "eL" => specialArrangementCutVerticalEquiv K ι κ large added
local notation "eS" => specialArrangementCutVerticalEquiv K ι κ small added
local notation "φ" => specialArrangementRestriction K ι κ h added
local notation "G" => Ideal.map qL (J small added)

/-- The restriction between the two actual assignment-family cut quotients. -/
def specialArrangementCutRestriction : (A ⧸ J large added) →ₐ[V] (A ⧸ J small added) :=
  Ideal.Quotient.factorₐ V (specialArrangementCutIdeal_antitone_original K ι κ added h)

local notation "ψ" => specialArrangementCutRestriction K ι κ added h

@[simp]
theorem specialArrangementCutRestriction_mk (a : A) : ψ (qL a) = qS a := rfl

/-- The polynomial and actual cut restrictions agree under the two
vertical-scalar comparisons. -/
theorem specialArrangementCutVerticalEquiv_restriction (x : A ⧸ J large added) :
    eS (ψ x) = φ (eL x) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (eL x)
  have hL : eL (qL (specialArrangementLift K ι κ p)) =
      Ideal.Quotient.mk (specialArrangementIdeal K ι κ large added) p :=
    specialArrangementCutEquiv_mk_lift K ι κ large added p
  have hx : qL (specialArrangementLift K ι κ p) = x := (eL).injective (hL.trans hp)
  rw [← hx, specialArrangementCutRestriction_mk, hL, specialArrangementRestriction_mk]
  exact specialArrangementCutEquiv_mk_lift K ι κ small added p

/-- The actual restriction kills exactly the image of the smaller cut ideal. -/
theorem specialArrangementCutRestriction_eq_zero_iff (x : A ⧸ J large added) :
    ψ x = 0 ↔ x ∈ G := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [specialArrangementCutRestriction_mk, Ideal.Quotient.eq_zero_iff_mem]
  change a ∈ J small added ↔ a ∈ (G).comap qL
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker,
    sup_eq_left.mpr (specialArrangementCutIdeal_antitone_original K ι κ added h)]

private theorem specialArrangementCutVerticalEquiv_mem_ker_iff (x : A ⧸ J large added) :
    eL x ∈ LinearMap.ker (φ).toLinearMap ↔ x ∈ G := by
  change φ (eL x) = 0 ↔ x ∈ G
  rw [← specialArrangementCutVerticalEquiv_restriction K ι κ added h]
  constructor
  · intro hx
    apply (specialArrangementCutRestriction_eq_zero_iff K ι κ added h x).mp
    exact (eS).injective (hx.trans (eS).map_zero.symm)
  · intro hx
    rw [(specialArrangementCutRestriction_eq_zero_iff K ι κ added h x).mpr hx, map_zero]

private theorem specialArrangementCutKernelEquiv_map :
    (LinearMap.ker (φ).toLinearMap).map (eL).symm.toLinearEquiv.toLinearMap = (G).restrictScalars V := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  exact specialArrangementCutVerticalEquiv_mem_ker_iff K ι κ added h x

/-- The polynomial restriction kernel is the image of the smaller assignment
cut inside the larger actual quotient. -/
def specialArrangementCutKernelEquiv :
    LinearMap.ker (φ).toLinearMap ≃ₗ[V] (G).restrictScalars V :=
  (eL).symm.toLinearEquiv.ofSubmodules _ _ (specialArrangementCutKernelEquiv_map K ι κ added h)

@[simp]
theorem specialArrangementCutKernelEquiv_apply (x : LinearMap.ker (φ).toLinearMap) :
    (specialArrangementCutKernelEquiv K ι κ added h x).val = (eL).symm x.val := rfl

@[simp]
theorem specialArrangementCutKernelEquiv_symm_apply (x : (G).restrictScalars V) :
    ((specialArrangementCutKernelEquiv K ι κ added h).symm x).val = eL x.val := rfl

/-- Extending a ground ideal and then taking the actual cut gives the same
ideal as extending it to the polynomial special arrangement. -/
theorem specialArrangementCutVerticalEquiv_map_groundIdeal (I : Ideal D) :
    ((I.map (ins).toRingHom).map qL).map (eL).toRingHom =
      I.map (algebraMap D (B large added)) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  exact specialArrangementCutEquiv_mk_ground K ι κ large added a

/-- Membership in the reduced intersection with the larger cut is tested by
a power in the extended polynomial ideal. -/
theorem specialArrangementCutKernelEquiv_mem_radicalSup_groundIdeal_iff (I : Ideal D)
    (x : LinearMap.ker (φ).toLinearMap) :
    (specialArrangementCutKernelEquiv K ι κ added h x).val ∈
        ((I.map (ins).toRingHom ⊔ J large added).radical).map qL ↔
      ∃ n : ℕ, x.val ^ n ∈ I.map (algebraMap D (B large added)) := by
  have hL : RingHom.ker qL ≤ I.map (ins).toRingHom ⊔ J large added := by
    rw [Ideal.mk_ker]
    exact le_sup_right
  rw [specialArrangementCutKernelEquiv_apply,
    Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective hL,
    Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.mem_radical_iff]
  apply exists_congr
  intro n
  rw [← map_pow, ← specialArrangementCutVerticalEquiv_map_groundIdeal K ι κ added]
  exact Ideal.symm_apply_mem_of_equiv_iff (f := (eL).toRingEquiv)

end QtSelection.Geometry.Polygraph
