/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in ../../Upstream/NYLL/LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/- Adapted to the positive cocycle presentation on the pinned Lean 4.35.0 toolchain. -/

import QtSelection.Geometry.Canonical.ProjectiveNegativeCech
import QtSelection.Geometry.Canonical.ProjectivePositiveSections
import QtSelection.Geometry.Canonical.ProjectiveSpaceScheme

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ProjSpace

namespace QtSelection.Geometry.Canonical.ProjectiveSpace

open AlgebraicCurves.Cohomology.Cech.Proofs
open OModulePresheaf_cechFinite_unit_of_isClosedImmersion_proj.AlgebraicGeometry.ProjSpace
open ProjSpaceCech Scheme.Modules

attribute [local instance] GradedModule.acg GradedModule.modR GradedModule.Frac.setoid
  GradedModule.sec.instAddCommGroup GradedModule.sec.instModule
attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)


/-- The actual positive twisting sheaf with its original structural base action,
as an input to the existing Čech complex. -/
abbrev positiveTwistingSectionPresheaf (d : ℕ) : OModulePresheaf ((𝟙 (projectiveSpace R n)) ≫ projectiveSpaceToSpec R n) :=
  toOModulePresheaf ((𝟙 (projectiveSpace R n)) ≫ projectiveSpaceToSpec R n) (positiveTwistingSheaf R n d)

/-- The coordinate section equivalences, with the original cover-index
and intersection identifications, give an actual cochain equivalence. -/
def positiveTwistingCochainEquiv (d q : ℕ) :
    GradedModule.cochain (GradedModule.FD R n ((d : ℤ))) q ≃ₗ[R]
      (positiveTwistingSectionPresheaf R n d).cochain (stdCoverPullback (𝟙 (projectiveSpace R n))) q :=
  (LinearEquiv.piCongrLeft' R
    (fun s : Idx n q => GradedModule.sec (GradedModule.FD R n ((d : ℤ))) (Idx.img n s))
    (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) q).symm).trans
    (LinearEquiv.piCongrRight (fun s =>
      (positiveTwistingSectionEquiv R n d
        (Idx.img n (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) q s))
        (ClosedImmCech.altImg_nonempty _)).trans
        (negativeRestrictionAlongEquality (positiveTwistingSectionPresheaf R n d)
          (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) q s).symm)))

theorem positiveTwistingCochainEquiv_apply (d q : ℕ)
    (c : GradedModule.cochain (GradedModule.FD R n ((d : ℤ))) q)
    (s : (stdCoverPullback (𝟙 (projectiveSpace R n))).Idx q) :
    positiveTwistingCochainEquiv R n d q c s =
      (positiveTwistingSectionPresheaf R n d).res (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) q s).le
        (positiveTwistingSectionEquiv R n d
          (Idx.img n (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) q s))
          (ClosedImmCech.altImg_nonempty _)
          (c (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) q s))) := rfl

private theorem positiveTwistingCochainEquiv_face (d q : ℕ)
    (s : (stdCoverPullback (𝟙 (projectiveSpace R n))).Idx (q + 1)) (j : Fin (q + 2))
    (z : GradedModule.sec (GradedModule.FD R n ((d : ℤ)))
      (Idx.img n (Idx.face n (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) (q + 1) s) j))) :
    (positiveTwistingSectionPresheaf R n d).res
        (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) (q + 1) s).le
        (positiveTwistingSectionEquiv R n d
          (Idx.img n (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) (q + 1) s))
          (ClosedImmCech.altImg_nonempty _)
          (GradedModule.secIncl _ (Idx.img_face_subset n _ j) z)) =
      (positiveTwistingSectionPresheaf R n d).res
        ((stdCoverPullback (𝟙 (projectiveSpace R n))).inter_le_inter_face s j)
        ((positiveTwistingSectionPresheaf R n d).res
          (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) q
            ((stdCoverPullback (𝟙 (projectiveSpace R n))).face s j)).le
          (positiveTwistingSectionEquiv R n d
            (Idx.img n (Idx.face n (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) (q + 1) s) j))
            (ClosedImmCech.altImg_nonempty _) z)) := by
  let F := positiveTwistingSectionPresheaf R n d
  let a : Idx n (q + 1) := ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) (q + 1) s
  let v := positiveTwistingSectionEquiv R n d (Idx.img n (Idx.face n a j))
    (ClosedImmCech.altImg_nonempty _) z
  have hloc : F.res (negativeCoordinateIntersection_mono R n (Idx.img_face_subset n a j)) v =
      positiveTwistingSectionEquiv R n d (Idx.img n a)
        (ClosedImmCech.altImg_nonempty _)
        (GradedModule.secIncl _ (Idx.img_face_subset n a j) z) :=
    positiveTwistingSectionEquiv_restrict R n d (Idx.img_face_subset n a j)
      (ClosedImmCech.altImg_nonempty _) z
  calc
    _ = F.res (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) (q + 1) s).le
        (F.res (negativeCoordinateIntersection_mono R n (Idx.img_face_subset n a j)) v) :=
      congrArg (F.res (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) (q + 1) s).le) hloc.symm
    _ = F.res
        ((ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) (q + 1) s).le.trans
          (negativeCoordinateIntersection_mono R n (Idx.img_face_subset n a j))) v := F.res_res _ _ v
    _ = _ := (F.res_res
      ((stdCoverPullback (𝟙 (projectiveSpace R n))).inter_le_inter_face s j)
      (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) q
        ((stdCoverPullback (𝟙 (projectiveSpace R n))).face s j)).le v).symm

/-- The actual section comparison commutes with the two original
Čech differentials, rather than merely comparing their cochain modules. -/
theorem positiveTwistingCochainEquiv_d (d q : ℕ)
    (c : GradedModule.cochain (GradedModule.FD R n ((d : ℤ))) q) :
    positiveTwistingCochainEquiv R n d (q + 1) (GradedModule.d (GradedModule.FD R n ((d : ℤ))) q c) =
      (positiveTwistingSectionPresheaf R n d).d (stdCoverPullback (𝟙 (projectiveSpace R n))) q
        (positiveTwistingCochainEquiv R n d q c) := by
  funext s
  let F := positiveTwistingSectionPresheaf R n d
  let a : Idx n (q + 1) := ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) (q + 1) s
  let e : GradedModule.sec (GradedModule.FD R n ((d : ℤ))) (Idx.img n a) →ₗ[R]
      F.obj ((stdCoverPullback (𝟙 (projectiveSpace R n))).inter s) :=
    (F.res (ClosedImmCech.altOpen_eq (𝟙 (projectiveSpace R n)) (q + 1) s).le).comp
      (positiveTwistingSectionEquiv R n d (Idx.img n a)
        (ClosedImmCech.altImg_nonempty _)).toLinearMap
  simp only [positiveTwistingCochainEquiv_apply, OModulePresheaf.d_apply]
  change e (GradedModule.d (GradedModule.FD R n ((d : ℤ))) q c a) = _
  rw [GradedModule.d_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [e.map_smul]
  rw [show (-1 : R) ^ (j : ℕ) = (((-1 : ℤ) ^ (j : ℕ) : ℤ) : R) by
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one], Int.cast_smul_eq_zsmul]
  exact congrArg (fun v => ((-1 : ℤ) ^ (j : ℕ)) • v)
    (positiveTwistingCochainEquiv_face R n d q s j
      (c (Idx.face n (ClosedImmCech.idxEquiv (𝟙 (projectiveSpace R n)) (q + 1) s) j)))

end QtSelection.Geometry.Canonical.ProjectiveSpace
