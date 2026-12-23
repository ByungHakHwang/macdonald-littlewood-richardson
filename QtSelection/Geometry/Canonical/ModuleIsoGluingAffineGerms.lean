import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenPoint
import QtSelection.Geometry.Canonical.SchemeModuleAffineOpenSectionsIso
import QtSelection.Geometry.Canonical.SchemeModuleIsoStalkGluing
import QtSelection.Geometry.Cohomology.AffineSectionsDetectExact

/-!
# Gluing affine section isomorphisms from their ambient germs
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u v

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} {M N : X.Modules}

local instance affineGermRestrictionRingInvPair (U : X.Opens) (y : U) :
    RingHomInvPair (schemeOpenImmersionStalkRingEquiv U.ι y).symm.toRingHom
      (schemeOpenImmersionStalkRingEquiv U.ι y).toRingHom :=
  RingHomInvPair.of_ringEquiv (schemeOpenImmersionStalkRingEquiv U.ι y).symm

local instance affineGermRestrictionRingInvPairSymm (U : X.Opens) (y : U) :
    RingHomInvPair (schemeOpenImmersionStalkRingEquiv U.ι y).toRingHom
      (schemeOpenImmersionStalkRingEquiv U.ι y).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (schemeOpenImmersionStalkRingEquiv U.ι y)

/-- An open-subscheme morphism induces a linear map of the ambient stalks. -/
def moduleMorphismOnStalkLinear (U : X.Opens) (φ : M.restrict U.ι ⟶ N.restrict U.ι)
    (x : X) (hx : x ∈ U) : schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x := by
  let y : U := ⟨x, hx⟩
  let e := schemeOpenImmersionStalkRingEquiv U.ι y
  let m := schemeModuleRestrictStalkEquiv U.ι M y
  let n := schemeModuleRestrictStalkEquiv U.ι N y
  let f := schemeModuleStalkMap y φ
  refine { toFun := moduleMorphismOnStalk U φ hx, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    change n (f (m.symm (a + b))) = n (f (m.symm a)) + n (f (m.symm b))
    simp only [map_add]
  · intro r a
    change n (f (m.symm (r • a))) = r • n (f (m.symm a))
    rw [map_smulₛₗ, map_smul, map_smulₛₗ]
    exact congrArg (fun s ↦ s • n (f (m.symm a))) (e.symm_apply_apply r)

/-- Linear maps from a native stalk are determined by the germs from any
single affine neighborhood when the source sheaf is quasicoherent. -/
theorem schemeModuleStalkLinearMap_ext_of_affine_germs [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (g h : schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x)
    (he : ∀ m : Γ(M, U), g (schemeModuleStalkGerm M x U hx m) =
      h (schemeModuleStalkGerm M x U hx m)) : g = h := by
  let _ : Fact (x ∈ U) := ⟨hx⟩
  let S := X.presheaf.stalk x
  let R := Γ(X, U)
  let _ : Algebra R S := schemeModuleOpenPointStalkAlgebra x hx
  let _ : Module R (schemeModuleStalk N x) := Module.compHom _ (algebraMap R S)
  let _ : IsScalarTower R S (schemeModuleStalk N x) := IsScalarTower.of_compHom _ _ _
  let e := schemeModuleAffineOpenPointStalkIso x M hU
  suffices hg : g.comp e.hom.hom = h.comp e.hom.hom by
    apply LinearMap.ext
    intro p
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective p
    exact LinearMap.congr_fun hg a
  apply TensorProduct.AlgebraTensorModule.ext (R := R) (A := S) (M := S) (N := Γ(M, U))
    (P := schemeModuleStalk N x)
  intro r m
  change g (e.hom (r ⊗ₜ[R] m)) = h (e.hom (r ⊗ₜ[R] m))
  have hr := schemeModuleAffineOpenPointStalkIso_hom_tmul x M hU r m
  exact (congrArg g hr).trans ((map_smul g r _).trans
    ((congrArg (r • ·) (he m)).trans ((map_smul h r _).symm.trans (congrArg h hr).symm)))

variable [M.IsQuasicoherent] [N.IsQuasicoherent]
  {ι : Type v} (U : ι → X.Opens) (hAff : ∀ i, IsAffineOpen (U i)) (hCover : (⨆ i, U i) = ⊤)
  (e : ∀ i, ModuleCat.of Γ(X, U i) Γ(M, U i) ≅ ModuleCat.of Γ(X, U i) Γ(N, U i))
  (t : ∀ x : X, schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x)
  (ht : ∀ i (x : X) (hx : x ∈ U i) (m : Γ(M, U i)),
    t x (schemeModuleStalkGerm M x (U i) hx m) = schemeModuleStalkGerm N x (U i) hx ((e i).hom m))

include ht in
private theorem moduleMorphismOnStalk_of_sectionIso (i : ι) (x : X) (hx : x ∈ U i) :
    moduleMorphismOnStalkLinear (U i) (schemeModuleAffineOpenSectionsIso (hAff i) M N (e i)).hom x hx =
      t x := by
  let φ := (schemeModuleAffineOpenSectionsIso (hAff i) M N (e i)).hom
  apply schemeModuleStalkLinearMap_ext_of_affine_germs (hAff i) x hx
  intro m
  change moduleMorphismOnStalk (U i) φ hx (schemeModuleStalkGerm M x (U i) hx m) = _
  rw [ht i x hx m]
  have hφ := moduleMorphismOnStalk_germ (U i) φ (le_refl _) x hx m
  exact hφ.trans (congrArg (schemeModuleStalkGerm N x (U i) hx)
    (congrArg (fun v : ModuleCat.of Γ(X, U i) Γ(M, U i) ⟶ ModuleCat.of Γ(X, U i) Γ(N, U i) ↦ v m)
      (schemeModuleAffineOpenSectionsIso_hom_onOpen (hAff i) M N (e i))))

/-- An affine cover's section isomorphisms glue when their germs agree
with a single map on each ambient stalk. -/
def moduleIsoGluingOfAffineGerms : M ≅ N := by
  let φ (i : ι) := schemeModuleAffineOpenSectionsIso (hAff i) M N (e i)
  refine moduleIsoGluingOfStalks U hCover φ ?_
  intro i j x hi hj z
  have hi' := congrArg (fun a : schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x ↦ a z)
    (moduleMorphismOnStalk_of_sectionIso U hAff e t ht i x hi)
  have hj' := congrArg (fun a : schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x ↦ a z)
    (moduleMorphismOnStalk_of_sectionIso U hAff e t ht j x hj)
  exact hi'.trans hj'.symm

end QtSelection.Geometry.Canonical
