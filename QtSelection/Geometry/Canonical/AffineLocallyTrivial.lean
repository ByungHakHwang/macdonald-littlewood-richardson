import QtSelection.Geometry.Canonical.TensorPairingGluing
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Affine modules underlying locally trivial lines

Local trivializations of a module sheaf give rank-one bases over the
section rings of a basic open cover. Localization then detects flatness
and the rank at each prime of the original module.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace PrimeSpectrum

namespace QtSelection.Geometry.Canonical

universe u

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

set_option backward.isDefEq.respectTransparency false in
/-- If the associated module sheaf is locally isomorphic to the structure
sheaf, its module is flat and has rank one at every prime. -/
theorem flat_and_rankAtStalk_one_of_tilde_locallyTrivial [Module.Finite R M]
    (h : ∀ p : (Spec R), ∃ U : (Spec R).Opens, p ∈ U ∧
      Nonempty ((tilde M).restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)) :
    Module.Flat R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 1 := by
  let s : Set R := {r | Nonempty (Γ(tilde M, basicOpen r) ≃ₗ[Γ(Spec R, basicOpen r)]
    Γ(Spec R, basicOpen r))}
  have hcover (p : PrimeSpectrum R) : ∃ r ∈ s, p ∈ basicOpen r := by
    obtain ⟨U, hp, ⟨e⟩⟩ := h p
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hpr, hr : basicOpen r ≤ U⟩ :=
      isBasis_basic_opens.exists_subset_of_mem_open hp U.isOpen
    exact ⟨r, ⟨moduleTrivializationOnOpen U e hr⟩, hpr⟩
  have hspan : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
    obtain ⟨r, hrs, hr⟩ := hcover ⟨P, hP.isPrime⟩
    exact ((mem_basicOpen r ⟨P, hP.isPrime⟩).mp hr) (hle (Ideal.subset_span hrs))
  let N (r : R) := Γ(tilde M, basicOpen r)
  let A (r : R) := Γ(Spec R, basicOpen r)
  let j (r : R) : M →ₗ[R] N r := (tilde.toOpen M (basicOpen r)).hom
  have hloc (r : R) : IsLocalizedModule.Away r (j r) := by
    change IsLocalizedModule.Away r (tilde.toOpen M (basicOpen r)).hom
    infer_instance
  let : ∀ r : s, IsLocalizedModule.Away r.1 (j r.1) := fun r ↦ hloc r.1
  have hflat : Module.Flat R M := by
    apply Module.flat_of_isLocalized_span R M s hspan (fun r ↦ N r.1) (fun r ↦ j r.1)
    intro r
    obtain ⟨e⟩ := r.2
    let : Module.Flat R (A r.1) := IsLocalization.flat (A r.1) (.powers r.1)
    exact Module.Flat.of_linearEquiv (e.restrictScalars R)
  let : Module.Flat R M := hflat
  refine ⟨hflat, fun p ↦ ?_⟩
  obtain ⟨r, hrs, hp⟩ := hcover p
  obtain ⟨e⟩ := hrs
  have hp' : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A r))) := by
    rw [localization_away_comap_range (A r) r]
    exact hp
  obtain ⟨q, rfl⟩ := hp'
  let := hloc r
  let ibc := IsLocalizedModule.isBaseChange (.powers r) (A r) (j r)
  let : Nontrivial (A r) := q.nontrivial
  calc
    Module.rankAtStalk M (q.comap (algebraMap R (A r))) = Module.rankAtStalk (N r) q :=
      (Module.rankAtStalk_isBaseChange ibc q).symm
    _ = Module.rankAtStalk (A r) q := congrFun (Module.rankAtStalk_eq_of_equiv e) q
    _ = 1 := congrFun Module.rankAtStalk_self q

end QtSelection.Geometry.Canonical
