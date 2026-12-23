import QtSelection.Geometry.Character.PointTorNativeActionComparison
import Mathlib.LinearAlgebra.Trace

/-!
# Comparing ordinary and coefficient-linear point-Tor traces
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Koszul

universe u


variable {R A : Type u} [CommRing R] [CommRing A]
variable (k : R →+* A) (s : A →+* R) (hs : k.comp s = RingHom.id A)

private def splitPointScalarsIso :
    ModuleCat.restrictScalars.{u} k ⋙ ModuleCat.restrictScalars s ≅ 𝟭 (ModuleCat.{u} A) :=
  (ModuleCat.restrictScalarsComp' s k (RingHom.id A) hs.symm).symm ≪≫ ModuleCat.restrictScalarsId A

/-- The ordinary point Tor, with scalars restricted to a section of the
point evaluation, identifies with its intrinsic coefficient module. -/
def pointTorSplitScalarIso (M : ModuleCat.{u} R) (d : ℕ) :
    let : Algebra R A := k.toAlgebra
    (ModuleCat.restrictScalars s).obj
        (((Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R A)).obj M) ≅
      (pointTorOver k d).obj M :=
  (ModuleCat.restrictScalars s).mapIso ((torPointRestrictIso k d).app M) ≪≫
    (splitPointScalarsIso k s hs).app ((pointTorOver k d).obj M)

variable (σ : R ≃+* R) (hk : ∀ r, k (σ r) = k r)

/-- The split scalar identification preserves the semilinear action on the
actual point Tor. -/
@[reassoc]
theorem pointTorSplitScalarIso_semilinear {M : ModuleCat.{u} R}
    (v : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M) (d : ℕ) :
    let : Algebra R A := k.toAlgebra
    (ModuleCat.restrictScalars s).map (pointTorSemilinearAction A σ hk v d) ≫ (pointTorSplitScalarIso k s hs M d).hom =
      (pointTorSplitScalarIso k s hs M d).hom ≫ pointTorOverSemilinearAction k σ hk v d := by
  let : Algebra R A := k.toAlgebra
  dsimp only
  let res := ModuleCat.restrictScalars.{u} s
  let F := ModuleCat.restrictScalars.{u} k
  let a := pointTorSemilinearAction A σ hk v d
  let b := pointTorOverSemilinearAction k σ hk v d
  let e := (torPointRestrictIso k d).hom.app M
  let q := (splitPointScalarsIso k s hs).hom.app ((pointTorOver k d).obj M)
  have h₁ : res.map a ≫ res.map e = res.map e ≫ res.map (F.map b) := by
    rw [← res.map_comp, ← res.map_comp]
    exact congrArg res.map (torPointRestrictIso_semilinear k σ hk v d)
  have h₂ : res.map (F.map b) ≫ q = q ≫ b := (splitPointScalarsIso k s hs).hom.naturality b
  change res.map a ≫ (res.map e ≫ q) = (res.map e ≫ q) ≫ b
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

include hs in
/-- Restriction to a section of the point evaluation computes the same trace
as the intrinsic coefficient-linear point-Tor action. -/
theorem trace_pointTorSplitScalar_eq_over {M : ModuleCat.{u} R}
    (v : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M) (d : ℕ) :
    let : Algebra R A := k.toAlgebra
    let V := (((Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R A)).obj M)
    LinearMap.trace A ((ModuleCat.restrictScalars s).obj V)
        ((ModuleCat.restrictScalars s).map (pointTorSemilinearAction A σ hk v d)).hom =
      LinearMap.trace A ((pointTorOver k d).obj M) (pointTorOverSemilinearAction k σ hk v d).hom := by
  let : Algebra R A := k.toAlgebra
  dsimp only
  let e := (pointTorSplitScalarIso k s hs M d).toLinearEquiv
  let l := ((ModuleCat.restrictScalars s).map (pointTorSemilinearAction A σ hk v d)).hom
  let r := (pointTorOverSemilinearAction k σ hk v d).hom
  have hi : e.toLinearMap.comp l = r.comp e.toLinearMap :=
    ModuleCat.hom_ext_iff.mp (pointTorSplitScalarIso_semilinear k s hs σ hk v d)
  have hConj : e.conj l = r := by
    apply LinearMap.ext
    intro x
    change e (l (e.symm x)) = r x
    exact (DFunLike.congr_fun hi (e.symm x)).trans (congrArg r (e.apply_symm_apply x))
  change LinearMap.trace A _ l = LinearMap.trace A _ r
  rw [← hConj, LinearMap.trace_conj']

section Intertwining

variable [Algebra R A]

/-- An equivariant module isomorphism transports the ordinary point-Tor
trace after restricting scalars to the point coefficient ring. -/
theorem trace_pointTorSemilinearAction_eq_of_intertwining
    (hPoint : ∀ r, algebraMap R A (σ r) = algebraMap R A r)
    {M N : ModuleCat.{u} R} (i : M ≅ N)
    (v : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
    (w : N ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj N)
    (hi : v ≫ (ModuleCat.restrictScalars σ.toRingHom).map i.hom = i.hom ≫ w) (d : ℕ) :
    let F := (Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R A)
    let V := ModuleCat.restrictScalars.{u} s
    LinearMap.trace A (V.obj (F.obj M)) (V.map (pointTorSemilinearAction A σ hPoint v d)).hom =
      LinearMap.trace A (V.obj (F.obj N)) (V.map (pointTorSemilinearAction A σ hPoint w d)).hom := by
  let F := (Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R A)
  let V := ModuleCat.restrictScalars.{u} s
  let e := (V.mapIso (F.mapIso i)).toLinearEquiv
  let l := (V.map (pointTorSemilinearAction A σ hPoint v d)).hom
  let r := (V.map (pointTorSemilinearAction A σ hPoint w d)).hom
  have hMap : e.toLinearMap.comp l = r.comp e.toLinearMap := by
    apply ModuleCat.hom_ext_iff.mp
    change V.map (pointTorSemilinearAction A σ hPoint v d) ≫ V.map (F.map i.hom) =
      V.map (F.map i.hom) ≫ V.map (pointTorSemilinearAction A σ hPoint w d)
    rw [← V.map_comp, ← V.map_comp]
    exact congrArg V.map (pointTorSemilinearAction_naturality A σ hPoint v w i.hom hi.symm d).symm
  have hConj : e.conj l = r := by
    apply LinearMap.ext
    intro x
    change e (l (e.symm x)) = r x
    exact (DFunLike.congr_fun hMap (e.symm x)).trans (congrArg r (e.apply_symm_apply x))
  change LinearMap.trace A _ l = LinearMap.trace A _ r
  rw [← hConj, LinearMap.trace_conj']

end Intertwining

end QtSelection.Geometry.Koszul
