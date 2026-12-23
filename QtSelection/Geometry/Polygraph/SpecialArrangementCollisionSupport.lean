import QtSelection.Geometry.Polygraph.SpecialArrangementUniqueSectionOpen
import QtSelection.Geometry.Polygraph.Finite

/-!
# A separator at a partially separated polygraph prime
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

set_option quotPrecheck false
set_option hygiene false
local notation "A" => CoordinateRing R ι κ
set_option hygiene true

variable (R : Type*) [CommRing R] (ι κ γ : Type*) [Finite ι] [Finite κ]
variable (group : ι → γ)

/-- At a prime separating distinct groups, one element outside the prime
vanishes on every assignment outside the chosen grouped family. -/
theorem exists_supported_on_group_atPrime (P : Ideal A) [P.IsPrime]
    (hSep : ∀ ⦃i j : ι⦄, group i ≠ group j →
      originalCoordinates R ι κ (X (i, true) - X (j, true)) ∉ P)
    (f : κ → ι) (hf : RingHom.ker (restrict R ι κ f).toRingHom ≤ P) :
    ∃ z : A, z ∉ P ∧ ∀ g : κ → ι, group ∘ g ≠ group ∘ f → restrict R ι κ g z = 0 := by
  classical
  let G := {g : κ → ι // group ∘ g ≠ group ∘ f}
  let : Fintype G := Fintype.ofFinite _
  have hWitness (g : G) : ∃ a : A, a ∉ P ∧ restrict R ι κ g.val a = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp g.property
    let u := additionalCoordinate R ι κ (j, true)
    let v (i : ι) := originalCoordinates R ι κ (X (i, true))
    have hre (a : κ → ι) : restrict R ι κ a (u - v (a j)) = 0 := by
      rw [map_sub, restrict_additionalCoordinate]
      have hp : restrict R ι κ a (v (a j)) = X (a j, true) :=
        DFunLike.congr_fun (restrict_originalCoordinates R ι κ a) _
      rw [hp, sub_self]
    refine ⟨u - v (g.val j), ?_, hre g.val⟩
    intro hm
    have hf₀ : u - v (f j) ∈ P := hf (hre f)
    have hEq : originalCoordinates R ι κ (X (g.val j, true) - X (f j, true)) =
        (u - v (f j)) - (u - v (g.val j)) := by
      rw [map_sub]
      change v (g.val j) - v (f j) = _
      abel
    exact hSep hj (hEq.symm ▸ P.sub_mem hf₀ hm)
  choose w hwP hw0 using hWitness
  refine ⟨∏ g : G, w g, Submonoid.prod_mem P.primeCompl (fun g _ ↦ hwP g), ?_⟩
  intro g hg
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨g, hg⟩ : G)) (hw0 ⟨g, hg⟩)

end QtSelection.Geometry.Polygraph
