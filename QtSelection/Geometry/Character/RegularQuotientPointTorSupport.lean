import QtSelection.Geometry.Character.KoszulFiniteSupport
import QtSelection.Geometry.Character.KoszulPointTor

/-!
# Truncation of native point Tor for a regular quotient
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits RingTheory.Sequence

namespace QtSelection.Geometry.Koszul

universe u

variable (K R : Type u) [Field K] [CommRing R] [Algebra R K]

/-- A module with a regular cyclic presentation of length `n` has no
derived point fibre in degrees above `n`. -/
theorem isZero_pointTor_of_regularFrame_of_lt {n : ℕ} (a : Fin n → R)
    (ha : IsWeaklyRegular R (List.ofFn a)) (hz : ∀ j, algebraMap R K (a j) = 0)
    {M : ModuleCat.{u} R}
    (i : M ≅ ModuleCat.of R (R ⧸ Ideal.span (Set.range (finEquations a))))
    {p : ℕ} (hp : n < p) :
    IsZero (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R K)).obj M) := by
  let F := (Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R K)
  let j := F.mapIso i ≪≫ torPointIsoExterior K a ha hz p
  have hCard : Fintype.card (KoszulFin.{u} n) < p := by simpa [KoszulFin] using hp
  let E := (gradeExteriorEquiv K (KoszulFin.{u} n) p).symm
  let : Subsingleton (grade K (KoszulFin.{u} n) p) := subsingleton_grade_of_card_lt K hCard
  let : Subsingleton (⋀[K]^p (KoszulFin.{u} n → K)) :=
    ⟨fun x y ↦ E.injective (Subsingleton.elim _ _)⟩
  exact (ModuleCat.isZero_of_subsingleton _).of_iso j

end QtSelection.Geometry.Koszul
