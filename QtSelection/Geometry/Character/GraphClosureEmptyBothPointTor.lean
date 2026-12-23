import QtSelection.Geometry.Character.GraphClosureEmptyInputUnitTensorIso
import QtSelection.Geometry.Canonical.SchemeModuleInternalHomStalkTransport
import QtSelection.Geometry.Character.GraphClosureEmptyOriginalAmbientSignTensorIso
import QtSelection.Geometry.Character.GraphClosureGlobalSignTensorIso
import QtSelection.Geometry.Character.PointTorFlatBaseChange

/-!
# The derived sign fibre with two empty inputs
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Canonical Koszul MonomialChart.Atlas

universe u

set_option quotPrecheck false

/-- The `d`th derived fibre at a field-valued point, using the actual
ambient stalk and its residue map to the coefficient field. -/
def schemeModulePointTor {K : Type u} [Field K] {X : Scheme.{u}}
    (p : Spec (CommRingCat.of K) ⟶ X) (M : X.Modules) (d : ℕ) : ModuleCat.{u} K :=
  (pointTorOver (Scheme.stalkClosedPointTo p).hom d).obj (schemeModuleStalk M (p (IsLocalRing.closedPoint K)))

variable (K : Type u) [Field K]

local notation "B" => hilbertTriple K 0 0 0
local notation "M" => emptyBothMatchingSignSheaf K
local notation "i" => (hilbertUnionGraphMap K 0 0).imageι

private def emptyBothMatchingSignStalkIso (x : B) :
    schemeModuleStalk (M) x ≅ ModuleCat.of ((B).presheaf.stalk x) ((B).presheaf.stalk x) := by
  let j := (emptyBothHilbertAmbientIso K).inv
  let e : (M).restrict j ≅ tilde (ModuleCat.of (CommRingCat.of K) (CommRingCat.of K)) :=
    (Scheme.Modules.restrictFunctor j).mapIso (emptyBothMatchingSignSheafUnitIso K) ≪≫
      Scheme.Modules.restrictUnitIso j ≪≫ tildeSelf.symm
  let y : Spec (CommRingCat.of K) := (emptyBothHilbertAmbientIso K).hom x
  have hy : j y = x := by
    change (((emptyBothHilbertAmbientIso K).hom ≫ (emptyBothHilbertAmbientIso K).inv) x) = x
    rw [Iso.hom_inv_id]
    rfl
  exact hy ▸ (schemeModuleStalkLineEquiv_of_affineTrivial j e y).toModuleIso

variable (p : Spec (CommRingCat.of K) ⟶ hilbertTriple K 0 0 0)

local notation "x" => p (IsLocalRing.closedPoint K)
local notation "R" => (B).presheaf.stalk (x)
local notation "k" => (Scheme.stalkClosedPointTo p).hom
local notation "D[" d "]" => schemeModulePointTor p (M) d

/-- The actual degree-zero point Tor of the empty matching sign sheaf is
the one-dimensional unit over the coefficient field. -/
def emptyBothMatchingSignPointTorZeroIso : (D[0]) ≅ ModuleCat.of K K := by
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} K := ModuleCat.extendScalars (k)
  let : PreservesBinaryBiproducts (F) := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F)
  let : (F).Additive := Functor.additive_of_preservesBinaryBiproducts (F)
  let : Algebra R K := (k).toAlgebra
  exact ((F).leftDerived 0).mapIso (emptyBothMatchingSignStalkIso K (x)) ≪≫
    (F).leftDerivedZeroIsoSelf.app (ModuleCat.of R R) ≪≫
    (TensorProduct.AlgebraTensorModule.rid R K K).toModuleIso

/-- The actual higher point Tor groups of the empty matching sign sheaf vanish. -/
theorem emptyBothMatchingSignPointTor_isZero_of_pos {d : ℕ} (hd : 0 < d) :
    IsZero (D[d]) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let F : ModuleCat.{u} R ⥤ ModuleCat.{u} K := ModuleCat.extendScalars (k)
  let : PreservesBinaryBiproducts (F) := preservesBinaryBiproducts_of_preservesBinaryCoproducts (F)
  let : (F).Additive := Functor.additive_of_preservesBinaryBiproducts (F)
  let : Projective (ModuleCat.of R R) := ModuleCat.projective_of_free (Module.Free.chooseBasis R R)
  exact ((F).isZero_leftDerived_obj_projective_succ n (ModuleCat.of R R)).of_iso
    (((F).leftDerived (n + 1)).mapIso (emptyBothMatchingSignStalkIso K (x)))

/-- The graph structure module tensored with the input sign sheaf gives
the same actual point Tor as the empty ordered matching sign sheaf. -/
def emptyBothGraphSignPointTorIso (d : ℕ) :
    schemeModulePointTor p
      (schemeModuleTensor (schemeClosedStructureModule (i)) (emptyBothOrderedInputSignSheaf K)) d ≅
      D[d] :=
  ((schemeModuleStalkFunctor (B) (x)) ⋙ pointTorOver (k) d).mapIso
    (exists_emptyBothOrderedMatchingSignSheafIso K).choose

/-- With trivial weight action, the actual derived empty matching sign fibre
has Euler character one. This holds for every truncation above degree zero. -/
theorem emptyBothMatchingSignPointTorEuler_eq_one (r : ℕ) :
    (∑ d ∈ Finset.range (r + 1), (-1 : K) ^ d *
      LinearMap.trace K (D[d]) LinearMap.id) = 1 := by
  have h0 : LinearMap.trace K (D[0]) LinearMap.id = 1 := by
    let e := (emptyBothMatchingSignPointTorZeroIso K p).toLinearEquiv
    let : Module.Finite K (D[0]) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
    have hdim : Module.finrank K (D[0]) = 1 := e.finrank_eq.trans (Module.finrank_self K)
    rw [LinearMap.trace_id K (D[0]), hdim, Nat.cast_one]
  rw [Finset.sum_eq_single 0]
  · simpa only [pow_zero, one_mul] using h0
  · intro d _ hd
    let : Subsingleton (D[d]) := ModuleCat.subsingleton_of_isZero
      (emptyBothMatchingSignPointTor_isZero_of_pos K p (Nat.pos_of_ne_zero hd))
    have hz : (LinearMap.id : (D[d]) →ₗ[K] (D[d])) = 0 := Subsingleton.elim _ _
    rw [hz, map_zero, mul_zero]
  · simp

/-- The derived fibre of the empty union graph with its input sign line has
Euler character one on the original ambient. -/
theorem emptyBothGraphSignPointTorEuler_eq_one (r : ℕ) :
    let A := schemeModuleTensor (schemeClosedStructureModule (i)) (emptyBothOrderedInputSignSheaf K)
    (∑ d ∈ Finset.range (r + 1), (-1 : K) ^ d *
      LinearMap.trace K (schemeModulePointTor p A d) LinearMap.id) = 1 := by
  intro A
  have hEuler := emptyBothMatchingSignPointTorEuler_eq_one K p r
  refine Eq.trans ?_ hEuler
  refine Finset.sum_congr rfl fun d _ ↦ congrArg (((-1 : K) ^ d) * ·) ?_
  let e := (emptyBothGraphSignPointTorIso K p d).toLinearEquiv
  change LinearMap.trace K (schemeModulePointTor p A d) LinearMap.id = LinearMap.trace K (D[d]) LinearMap.id
  have h : e.conj LinearMap.id = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp
  rw [← h, LinearMap.trace_conj']

end QtSelection.Geometry.Character
