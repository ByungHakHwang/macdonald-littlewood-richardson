import QtSelection.Geometry.Character.DerivedInvariants
import QtSelection.Geometry.Character.SignAverage
import QtSelection.Geometry.Character.PointTorWeightedAction

/-!
# The invariant summand of a derived point fibre

A linear additive functor sends the image of the character projector to
the image of the induced character projector. In particular, the sign
space of Tor is Tor of the original sign module.
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace QtSelection.Geometry.Character

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
variable {G : Type u} [Group G]

section Invariants

variable [Fintype G] [Invertible (Fintype.card G : R)]
variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R]
variable (ρ : Representation R G M)

local notation "W" => Representation.invariants ρ
local notation "U" => Representation.invariants (moduleFunctorRepresentation F ρ)

/-- Applying a linear additive module functor to the invariant submodule
identifies it with the invariant submodule of the transported action. -/
def moduleFunctorInvariantsEquiv :
    F.obj (ModuleCat.of R W) ≃ₗ[R] U := by
  let τ' := moduleFunctorRepresentation F ρ
  let j : ModuleCat.of R W ⟶ ModuleCat.of R M := ModuleCat.ofHom (Submodule.subtype W)
  let p : ModuleCat.of R M ⟶ ModuleCat.of R W :=
    ModuleCat.ofHom (ρ.averageMap.codRestrict W ρ.averageMap_invariant)
  have hJP : j ≫ p = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ρ.averageMap_id (x : M) x.property)
  have hPJ : p ≫ j = ModuleCat.ofHom ρ.averageMap := rfl
  have hSplit : F.map j ≫ F.map p = 𝟙 _ := by rw [← Functor.map_comp, hJP, CategoryTheory.Functor.map_id]
  have hProjector : (F.map p ≫ F.map j).hom = τ'.averageMap := by
    rw [← Functor.map_comp, hPJ, moduleFunctor_map_averageMap]
  have hLand (x : F.obj (ModuleCat.of R W)) : (F.map j).hom x ∈ U := by
    have hf : τ'.averageMap ((F.map j).hom x) = (F.map j).hom x := by
      rw [← hProjector]
      have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hSplit) x
      change (F.map p).hom ((F.map j).hom x) = x at h
      change (F.map j).hom ((F.map p).hom ((F.map j).hom x)) = _
      rw [h]
    rw [← hf]
    exact τ'.averageMap_invariant _
  apply LinearEquiv.ofBijective ((F.map j).hom.codRestrict U hLand)
  constructor
  · intro x y hxy
    have hxy' := congrArg Subtype.val hxy
    have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hSplit)
    have hx : (F.map p).hom ((F.map j).hom x) = x := h x
    have hy : (F.map p).hom ((F.map j).hom y) = y := h y
    change (F.map j).hom x = (F.map j).hom y at hxy'
    rw [← hx, ← hy, hxy']
  · intro y
    refine ⟨(F.map p).hom y, Subtype.ext ?_⟩
    change (F.map p ≫ F.map j).hom y = y
    rw [hProjector]
    exact τ'.averageMap_id (y : F.obj (ModuleCat.of R M)) y.property

/-- The comparison is the map induced by inclusion of the original
invariant summand. -/
@[simp] theorem moduleFunctorInvariantsEquiv_val (x : F.obj (ModuleCat.of R W)) :
    (moduleFunctorInvariantsEquiv F ρ x).val =
      (F.map (ModuleCat.ofHom (Submodule.subtype W))).hom x :=
  rfl

omit [F.Additive] [F.Linear R] in
/-- Taking the invariant summand commutes with every degree of point Tor. -/
def torInvariantsEquiv (A : ModuleCat.{u} R) (d : ℕ) :
    ((Tor (ModuleCat.{u} R) d).obj A).obj (ModuleCat.of R W) ≃ₗ[R]
      Representation.invariants (torRepresentation A d ρ) := by
  let T := (Tor (ModuleCat.{u} R) d).obj A
  let F' := tensorLeft A
  let : T.Additive := leftDerived_additive F' d
  let : T.Linear R := leftDerived_linear R F' d
  exact moduleFunctorInvariantsEquiv T ρ

omit [F.Additive] [F.Linear R] in
@[simp] theorem torInvariantsEquiv_val (A : ModuleCat.{u} R) (d : ℕ)
    (x : ((Tor (ModuleCat.{u} R) d).obj A).obj (ModuleCat.of R W)) :
    (torInvariantsEquiv ρ A d x).val =
      (((Tor (ModuleCat.{u} R) d).obj A).map (ModuleCat.ofHom (Submodule.subtype W))).hom x :=
  rfl

variable (A : Type u) [CommRing A] [Algebra R A]
variable (σ : R ≃+* R) (hσ : ∀ r, algebraMap R A (σ r) = algebraMap R A r)


end Invariants

end QtSelection.Geometry.Character
