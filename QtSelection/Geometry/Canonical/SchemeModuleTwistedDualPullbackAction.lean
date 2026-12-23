import QtSelection.Geometry.Canonical.SchemeModuleTwistedDualPullbackPreimmersion
import QtSelection.Geometry.Canonical.SchemeModuleInternalDualPullbackNaturality

/-!
# Endomorphism action under the pullback comparison for a twisted internal dual
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u

local notation "O[" Z "]" => SheafOfModules.unit (Z).ringCatSheaf

variable {X : Scheme.{u}} {M : X.Modules} (W : X.Modules)

/-- An endomorphism acts on the twisted dual by precomposition in the
internal dual and the identity in the twist. -/
def schemeModuleTwistedDualPrecomp (a : M ⟶ M) :
    schemeModuleTensor (schemeModuleInternalHom M (O[X])) W ⟶
      schemeModuleTensor (schemeModuleInternalHom M (O[X])) W :=
  schemeModuleTensorMap (schemeModuleInternalHomPrecomp (N := O[X]) a) (𝟙 W)

/-- An isomorphism of the original modules that intertwines endomorphisms
also intertwines their precomposition actions on the twisted duals. -/
theorem schemeModuleTwistedDualCongrIso_precomp {N V : X.Modules}
    (c : M ≅ N) (d : W ≅ V) (a : M ⟶ M) (b : N ⟶ N)
    (h : a ≫ c.hom = c.hom ≫ b) :
    schemeModuleTwistedDualPrecomp W a ≫
        (schemeModuleTensorCongrIso
          ((schemeModuleInternalHomFunctor (O[X])).mapIso c.symm.op) d).hom =
      (schemeModuleTensorCongrIso
        ((schemeModuleInternalHomFunctor (O[X])).mapIso c.symm.op) d).hom ≫
        schemeModuleTwistedDualPrecomp V b := by
  have h' : c.inv ≫ a = b ≫ c.inv := by
    rw [← cancel_epi c.hom, Iso.hom_inv_id_assoc, ← Category.assoc, ← h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [schemeModuleTwistedDualPrecomp, schemeModuleTensorCongrIso_hom,
    ← schemeModuleTensorMap_comp, Category.id_comp, Category.comp_id]
  change schemeModuleTensorMap
      (schemeModuleInternalHomPrecomp (N := O[X]) a ≫ schemeModuleInternalHomPrecomp c.inv) d.hom =
    schemeModuleTensorMap
      (schemeModuleInternalHomPrecomp (N := O[X]) c.inv ≫ schemeModuleInternalHomPrecomp b) d.hom
  rw [← schemeModuleInternalHomPrecomp_comp, ← schemeModuleInternalHomPrecomp_comp, h']

set_option hygiene false
local notation "L" => Scheme.Modules.pullback f
local notation "D" => schemeModuleInternalHom M (O[X])
set_option hygiene true

variable {Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] [IsPreimmersion f]
  (M : X.Modules) [M.IsQuasicoherent] [W.IsQuasicoherent]

variable (hproj : ∀ U : X.affineOpens,
  Module.Finite Γ(X, U.1) Γ(M, U.1) ∧ Module.Projective Γ(X, U.1) Γ(M, U.1))

/-- The native twisted dual pullback isomorphism intertwines precomposition
by a source endomorphism with precomposition by its actual pullback. -/
theorem schemeModuleTwistedDualPullbackPreimmersionIso_precomp (a : M ⟶ M) :
    (L).map (schemeModuleTwistedDualPrecomp W a) ≫
        (schemeModuleTwistedDualPullbackPreimmersionIso f M W hproj).hom =
      (schemeModuleTwistedDualPullbackPreimmersionIso f M W hproj).hom ≫
        schemeModuleTwistedDualPrecomp ((L).obj W) ((L).map a) := by
  let h := schemeModuleTwistedDualPullbackPreimmersionComparison f M W hproj
  let _ : IsIso (schemeModuleTensorPullbackMap f (D) M) := h.tensorEvaluation
  let _ : ((L).obj M).IsQuasicoherent := h.pullbackQuasicoherent
  let B : X.affineOpens → X.Opens := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [show Set.range B = X.affineOpens from Subtype.range_coe]
    exact X.isBasis_affineOpens
  let α := schemeModuleInternalHomPrecomp (N := O[X]) a
  let α' := schemeModuleInternalHomPrecomp (N := O[Y]) ((L).map a)
  let t := schemeModuleTensorPullbackMap f (D) W
  let d := schemeModuleInternalDualPullbackMap f M
  have hn : (L).map α ≫ d = d ≫ α' :=
    schemeModuleInternalDualPullbackMap_naturality_of_basis f a B hB
      (fun U ↦ U.2.preimage f) h.sectionsBaseChange
  change (L).map (schemeModuleTensorMap α (𝟙 W)) ≫
      (t ≫ schemeModuleTensorMap d (𝟙 ((L).obj W))) =
    (t ≫ schemeModuleTensorMap d (𝟙 ((L).obj W))) ≫
      schemeModuleTensorMap α' (𝟙 ((L).obj W))
  rw [← Category.assoc, schemeModuleTensorPullbackMap_naturality, Category.assoc,
    Category.assoc, ← schemeModuleTensorMap_comp, ← schemeModuleTensorMap_comp,
    CategoryTheory.Functor.map_id, hn]

end QtSelection.Geometry.Canonical
