import QtSelection.Geometry.Character.DerivedCharacterSpace
import QtSelection.Geometry.Character.EulerPoincare

/-!
# Averaging traces on derived point fibres
-/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QtSelection.Geometry.Character

universe u

set_option quotPrecheck false

set_option hygiene false
local notation "res" => ModuleCat.restrictScalars (algebraMap K R)
local notation "point" => ModuleCat.of R K
local notation "V" => ModuleCat.of R M
local notation "W" => ρ.invariants
local notation "U" => ModuleCat.of R W
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "j" => ModuleCat.ofHom (Submodule.subtype W)
set_option hygiene true

variable (K R : Type u) [Field K] [CommRing R] [Algebra K R] [Algebra R K]

variable {M G : Type u} [AddCommGroup M] [Module R M] [Group G] [Fintype G]

variable [Invertible (Fintype.card G : R)]
variable (ρ : Representation R G M)

variable (σ : R ≃+* R) (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)

private abbrev pointInvariantModuleCategory (R : Type u) [CommRing R] := ModuleCat.{u} R
local notation "F[" d "]" => (Tor (pointInvariantModuleCategory R) d).obj point

/-- The action on Tor of the invariant submodule is the averaged action on
Tor of the original representation. A character twist is included in `ρ`. -/
theorem trace_pointTorInvariants_eq_average (d : ℕ)
    [FiniteDimensional K ((res).obj ((F[d]).obj V))]
    (gV : V ⟶ (twist).obj V) (gU : U ⟶ (twist).obj U)
    (hg : j ≫ gV = gU ≫ (twist).map j) :
    LinearMap.trace K ((res).obj ((F[d]).obj U))
      ((res).map (Koszul.pointTorSemilinearAction K σ hσ gU d)).hom =
    LinearMap.trace K ((res).obj ((F[d]).obj V))
      ((res).map ((F[d]).map (ModuleCat.ofHom ρ.averageMap) ≫
        Koszul.pointTorSemilinearAction K σ hσ gV d)).hom := by
  let F := (F[d])
  let p : V ⟶ U := ModuleCat.ofHom (ρ.averageMap.codRestrict W ρ.averageMap_invariant)
  have hj : j ≫ p = 𝟙 U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (ρ.averageMap_id (x : M) x.property)
  have hp : p ≫ j = ModuleCat.ofHom ρ.averageMap := rfl
  let J := ((res).map (F.map j)).hom
  let P := ((res).map (F.map p)).hom
  let tU := ((res).map (Koszul.pointTorSemilinearAction K σ hσ gU d)).hom
  let tV := ((res).map (Koszul.pointTorSemilinearAction K σ hσ gV d)).hom
  have hId : P.comp J = LinearMap.id := by
    apply ModuleCat.hom_ext_iff.mp
    change (res).map (F.map j) ≫ (res).map (F.map p) = 𝟙 _
    rw [← Functor.map_comp, ← Functor.map_comp, hj, F.map_id, (res).map_id]
  have hAct : J.comp tU = tV.comp J := by
    apply ModuleCat.hom_ext_iff.mp
    change (res).map (Koszul.pointTorSemilinearAction K σ hσ gU d) ≫ (res).map (F.map j) =
      (res).map (F.map j) ≫ (res).map (Koszul.pointTorSemilinearAction K σ hσ gV d)
    rw [← Functor.map_comp, ← Functor.map_comp,
      Koszul.pointTorSemilinearAction_naturality K σ hσ gU gV j hg d]
  have hProj : J.comp P = ((res).map (F.map (ModuleCat.ofHom ρ.averageMap))).hom := by
    apply ModuleCat.hom_ext_iff.mp
    change (res).map (F.map p) ≫ (res).map (F.map j) = _
    rw [← Functor.map_comp, ← Functor.map_comp, hp]
  let : FiniteDimensional K ((res).obj (F.obj U)) :=
    Module.Finite.of_injective J (Function.LeftInverse.injective (DFunLike.congr_fun hId))
  change LinearMap.trace K ((res).obj (F.obj U)) tU = _
  simp only [Functor.map_comp, ModuleCat.hom_comp]
  rw [← hProj, ← LinearMap.comp_assoc, ← hAct, LinearMap.trace_comp_comm',
    ← LinearMap.comp_assoc, hId, LinearMap.id_comp]

omit [Algebra R K] in
private theorem restrictScalars_map_hom_algebraMap_smul {X Y : ModuleCat.{u} R}
    (c : K) (f : X ⟶ Y) :
    ((res).map (algebraMap K R c • f)).hom = c • ((res).map f).hom := rfl

/-- An inverse character twist produces a weighted group average of
the joint torus and group traces on the full derived point fibre. -/
theorem trace_pointTorInvariants_eq_weightedAverage (d : ℕ)
    [FiniteDimensional K ((res).obj ((F[d]).obj V))]
    (gV : V ⟶ (twist).obj V) (gU : U ⟶ (twist).obj U)
    (hg : j ≫ gV = gU ≫ (twist).map j)
    (η : Representation R G M) (w : G → K)
    (hρ : ∀ g, ρ g = algebraMap K R (w g) • η g)
    (hCard : (Fintype.card G : K) ≠ 0) :
    LinearMap.trace K ((res).obj ((F[d]).obj U))
      ((res).map (Koszul.pointTorSemilinearAction K σ hσ gU d)).hom =
    (Fintype.card G : K)⁻¹ * ∑ g, w g * LinearMap.trace K ((res).obj ((F[d]).obj V))
      ((res).map ((F[d]).map (ModuleCat.ofHom (η g)) ≫
        Koszul.pointTorSemilinearAction K σ hσ gV d)).hom := by
  let F := (F[d])
  let : F.Additive := leftDerived_additive (tensorLeft point) d
  let : F.Linear R := leftDerived_linear R (tensorLeft point) d
  have hInv : ⅟(Fintype.card G : R) = algebraMap K R ((Fintype.card G : K)⁻¹) := by
    apply invOf_eq_right_inv
    rw [← map_natCast (algebraMap K R), ← map_mul, mul_inv_cancel₀ hCard, map_one]
  have hAverage : ModuleCat.ofHom ρ.averageMap =
      ∑ g, algebraMap K R ((Fintype.card G : K)⁻¹ * w g) • ModuleCat.ofHom (η g) := by
    apply ModuleCat.hom_ext
    ext x
    simp only [averageMap_apply_sum, hρ, hInv, Finset.smul_sum, map_mul, mul_smul,
      ModuleCat.hom_ofHom, ModuleCat.hom_smul, ModuleCat.hom_sum, LinearMap.smul_apply,
      LinearMap.sum_apply]
  rw [trace_pointTorInvariants_eq_average K R ρ σ hσ d gV gU hg, hAverage, Functor.map_sum,
    Preadditive.sum_comp, Functor.map_sum, ModuleCat.hom_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Functor.map_smul, Linear.smul_comp, restrictScalars_map_hom_algebraMap_smul K R,
    map_smul, smul_eq_mul, mul_assoc]

end QtSelection.Geometry.Character
