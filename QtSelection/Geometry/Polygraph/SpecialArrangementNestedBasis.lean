import QtSelection.Geometry.Polygraph.CoordinateAxes
import QtSelection.Geometry.Polygraph.SpecialArrangement
import QtSelection.Geometry.Polygraph.PartialEliminationBasis
import QtSelection.Geometry.Polygraph.SplitBasisKernel

/-!
# Bases of the ideals of nested special arrangements

The partial elimination bases lift the same ground basis below two
cutoffs. The quotient map sends the shared monomials to the smaller basis.
Correcting the remaining monomials gives the kernel basis in Haiman's Lemma 4.9.8.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace QtSelection.Geometry.Polygraph

open Module

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]

local notation "V" => VerticalRing R ι
local notation "A" => CoordinateRing R ι κ

/-- Expanding the set of eligible original labels decreases the defining ideal. -/
theorem specialArrangementIdeal_antitone_original (added : Finset κ) :
    Antitone (fun original ↦ specialArrangementIdeal R ι κ original added) := by
  intro small large h p hp
  apply (mem_specialArrangementIdeal_iff R ι κ small added _).mpr
  intro s
  let t : SpecialArrangementSection ι κ large added := ⟨s.val, h s.property.1, s.property.2⟩
  exact (mem_specialArrangementIdeal_iff R ι κ large added _).mp hp t

/-- Restrict to the closed special arrangement with a smaller eligible set. -/
def specialArrangementRestriction {small large : Finset ι} (h : small ⊆ large) (added : Finset κ) :
    SpecialArrangementRing R ι κ large added →ₐ[V] SpecialArrangementRing R ι κ small added :=
  Ideal.Quotient.factorₐ V (specialArrangementIdeal_antitone_original R ι κ added h)

@[simp]
theorem specialArrangementRestriction_mk {small large : Finset ι} (h : small ⊆ large)
    (added : Finset κ) (p : Polynomial A) :
    specialArrangementRestriction R ι κ h added
        (Ideal.Quotient.mk (specialArrangementIdeal R ι κ large added) p) =
      Ideal.Quotient.mk (specialArrangementIdeal R ι κ small added) p := rfl

variable {β : Type*}

/-- Embed the indices corresponding to powers below the smaller cutoff. -/
def cutoffIndexEmbedding {small large : β → ℕ} (h : small ≤ large) :
    (Σ i : β, Fin (small i)) ↪ Σ i : β, Fin (large i) where
  toFun j := ⟨j.1, ⟨j.2.val, j.2.isLt.trans_le (h j.1)⟩⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have h₁ : i = j := congrArg Sigma.fst he
    subst j
    have hb : (a : ℕ) = b := congrArg (fun z : Σ i : β, Fin (large i) ↦ z.2.val) he
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hb))

theorem mem_range_cutoffIndexEmbedding_iff {small large : β → ℕ} (h : small ≤ large)
    (j : Σ i : β, Fin (large i)) : j ∈ Set.range (cutoffIndexEmbedding h) ↔ j.2.val < small j.1 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.2.isLt
  · intro hj
    exact ⟨⟨j.1, ⟨j.2.val, hj⟩⟩, Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩

section Bases

variable (groundBasis : Module.Basis β (VerticalRing R ι) (CoordinateRing R ι κ))
variable {small large : Finset ι} (h : small ⊆ large) (added : Finset κ)
variable (cSmall cLarge : β → ℕ) (hc : cSmall ≤ cLarge)

local notation "J" => specialArrangementIdeal R ι κ
local notation "D" => SpecialArrangementRing R ι κ large added
local notation "f" => AlgHom.toLinearMap (specialArrangementRestriction R ι κ h added)
local notation "i" => cutoffIndexEmbedding hc

/-- A scalar basis splits every elimination ideal according to one cutoff function. -/
def hasSpecialArrangementEliminationSpans (original : Finset ι) (bound : β → ℕ) : Prop :=
  ∀ d, (partialEliminationIdeal (J original added) (d + 1)).restrictScalars V =
    Submodule.span V (groundBasis '' {j | bound j ≤ d})

local notation "spans" => hasSpecialArrangementEliminationSpans R ι κ groundBasis added

local notation "bD" => partialEliminationBasis groundBasis cLarge (J large added)
local notation "bE" => partialEliminationBasis groundBasis cSmall (J small added)

@[simp]
theorem specialArrangementRestriction_partialEliminationBasis
    (hLarge : spans large cLarge) (hSmall : spans small cSmall) (j : Σ l : β, Fin (cSmall l)) :
    f ((bD hLarge) (i j)) = (bE hSmall) j := by
  rw [partialEliminationBasis_apply, partialEliminationBasis_apply]
  rfl

local notation "hf" => specialArrangementRestriction_partialEliminationBasis
  R ι κ groundBasis h added cSmall cLarge hc

/-- The indices for the kernel consist of the powers between the two cutoffs. -/
def specialArrangementKernelIndexEquiv :
    {j : Σ l : β, Fin (cLarge l) // j ∉ Set.range i} ≃
      {j : Σ l : β, Fin (cLarge l) // cSmall j.1 ≤ j.2.val} :=
  Equiv.subtypeEquivRight fun j ↦ by
    rw [mem_range_cutoffIndexEmbedding_iff, not_lt]

/-- The corrected basis of the ideal of the smaller special arrangement
inside the larger one. Its exponents lie between the two elimination cutoffs. -/
def specialArrangementKernelBasis (hLarge : spans large cLarge) (hSmall : spans small cSmall) :
    Basis {j : Σ l : β, Fin (cLarge l) // cSmall j.1 ≤ j.2.val} V (LinearMap.ker f) :=
  (splitBasisKernel (bD hLarge) (bE hSmall) i f (hf hLarge hSmall)).reindex (specialArrangementKernelIndexEquiv cSmall cLarge hc)

@[simp]
theorem specialArrangementKernelBasis_coe_apply
    (hLarge : spans large cLarge) (hSmall : spans small cSmall)
    (j : {j : Σ l : β, Fin (cLarge l) // cSmall j.1 ≤ j.2.val}) :
    (specialArrangementKernelBasis R ι κ groundBasis h added cSmall cLarge hc hLarge hSmall j : D) =
      (bD hLarge) j.val - splitBasisSection (bD hLarge) (bE hSmall) i (f ((bD hLarge) j.val)) := by
  rw [specialArrangementKernelBasis, Basis.reindex_apply, splitBasisKernel_apply,
    splitBasisKernelProjection_coe]
  rfl

end Bases

end QtSelection.Geometry.Polygraph
