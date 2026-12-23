import QtSelection.Geometry.Canonical.ProjectiveClosedImmersionIdeal
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

/-!
# Recovery of a projective closed immersion from its homogeneous ideal

The actual closed subscheme of projective space is recovered by taking Proj
of the homogeneous ideal determined by vanishing on its affine charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial HomogeneousLocalization
open AlgebraicCurves.Cohomology.Cech.Proofs.OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace.ClosedImmCech
open ProjSpaceCech

namespace QtSelection.Geometry.Canonical

universe u

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid

variable {R : Type u} [CommRing R] {n : ℕ}

local notation "P" => MvPolynomial (Fin (n + 1)) R
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
local notation "F" => GradedModule.free R n

variable {Y : Scheme.{u}} (i : Y ⟶ projectiveSpace R n) [IsClosedImmersion i]

private def singletonFraction (j : Fin (n + 1)) (m : ℕ) (a : P) (ha : a ∈ 𝒜 m) :
    GradedModule.Frac F {j} where
  denExp k := if k = j then m else 0
  hden k hk := ite_eq_right (fun e => hk (Finset.mem_singleton.mpr e))
  num := a
  hnum := by
    change a ∈ GradedModule.freeGrade R n _
    have hsum : (∑ k : Fin (n + 1), (if k = j then (m : ℤ) else 0)) = m := by simp
    simp only [Nat.cast_ite, Nat.cast_zero, hsum]
    rw [GradedModule.freeGrade_of_nonneg _ _ (Int.natCast_nonneg m), Int.toNat_natCast]
    exact ha

omit [IsClosedImmersion i] in
private theorem singletonFraction_secAux (j : Fin (n + 1)) (m : ℕ) (a : P) (ha : a ∈ 𝒜 m) :
    secAux i {j} (singletonFraction j m a ha) =
      testAtI i {j} m (show a ∈ 𝒜 (m * ({j} : Finset (Fin (n + 1))).card) from by simpa using ha) := by
  let x := singletonFraction j m a ha
  have hsum : ∑ k, x.denExp k = m := by simp [x, singletonFraction]
  have hpad : pad {j} x.denExp = 0 := by
    funext k
    simp only [pad, x, singletonFraction, Finset.mem_singleton, Pi.zero_apply]
    split_ifs <;> simp
  unfold secAux
  apply testAtI_congr i {j} hsum
  change GradedModule.monMul F (pad {j} x.denExp) a = a
  rw [hpad, GradedModule.monMul_zero]
  rfl

/-- A homogeneous fraction vanishes on the pullback of one coordinate
chart exactly when its denominator clears into the global homogeneous ideal. -/
theorem testAtI_singleton_zero_iff (j : Fin (n + 1)) (m : ℕ) {a : P}
    (ha : a ∈ 𝒜 (m * ({j} : Finset (Fin (n + 1))).card)) :
    testAtI i {j} m ha = 0 ↔
      ∃ k : ℕ, (∏ x ∈ ({j} : Finset (Fin (n + 1))), (X x : P)) ^ k * a ∈
        closedImmersionHomogeneousIdeal i := by
  let T : Finset (Fin (n + 1)) := {j}
  have hT : T.Nonempty := Finset.singleton_nonempty j
  let : Module R Γ(Y, i ⁻¹ᵁ Proj.basicOpen 𝒜 (∏ j ∈ T, (X j : P))) :=
    moduleΓ (i ≫ projectiveSpaceToSpec R n) _
  constructor
  · intro hz
    let x := singletonFraction j m a (show a ∈ 𝒜 m from by simpa using ha)
    let y := GradedModule.sec.mk F T x
    have hz' : y ∈ LinearMap.ker (freeSec i T hT) := by
      apply LinearMap.mem_ker.mpr
      change secAux i T x = 0
      exact (singletonFraction_secAux i j m a _).trans hz
    have hk := LinearMap.mem_ker.mp (freeSec_ker_le i T hT hz')
    obtain ⟨c, hc, he⟩ := (GradedModule.sec_mk_eq (Dι i) T).mp hk
    simp only [add_zero, map_zero] at he
    have hm : GradedModule.monMul F c a ∈ J i := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      exact ((GradedModule.Hom.map_monMul (mkQHom i) c a).trans he)
    refine ⟨c j, ?_⟩
    have hv : c = fun k => if k ∈ T then c j else 0 := by
      funext k
      by_cases hkj : k = j
      · subst k
        simp [T]
      · have hnot : k ∉ T := fun h => hkj (Finset.mem_singleton.mp h)
        simp only [hnot, ite_false, hc k hnot]
    change (∏ x ∈ T, (X x : P)) ^ c j * a ∈ J i
    rw [prodXpow_eq_monMul, ← hv]
    exact hm
  · rintro ⟨k, hk⟩
    let hka := prodXpow_mul_mem T k ha
    exact (testAtI_prodXpow i T m k ha hka).symm.trans
      (testAtI_eq_zero_of_mem_J i T hT hka hk)

end QtSelection.Geometry.Canonical
