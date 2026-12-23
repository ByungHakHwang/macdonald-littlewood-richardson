import QtSelection.Geometry.Character.PointTorWeightedAction
import QtSelection.Geometry.Character.KoszulPointTorTrace

/-!
# The native Tor character of a scalar twist of the point quotient
-/

noncomputable section

open CategoryTheory RingTheory.Sequence

universe u

namespace QtSelection.Geometry.Koszul

set_option quotPrecheck false
set_option hygiene false
local notation "res" => ModuleCat.restrictScalars (algebraMap K R)
local notation "I(" a ")" => Ideal.span (Set.range (finEquations a))
local notation "N" => ModuleCat.of R (R ⧸ I(a))
local notation "twist" => ModuleCat.restrictScalars σ.toRingHom
local notation "qAct" => equationQuotientAutomorphism σ a hI
local notation "wAct[" r "]" => (r • 𝟙 N) ≫ qAct
set_option hygiene true

variable (K : Type u) [Field K] {R : Type u} [CommRing R] [Algebra K R]
  [Algebra R K] [IsScalarTower K R K]
variable {n : ℕ} (a : Fin n → R) (ha : IsWeaklyRegular R (List.ofFn a))
  (hz : ∀ i, algebraMap R K (a i) = 0)

private abbrev WeightedModuleCategory (R : Type u) [CommRing R] := ModuleCat.{u} R
local notation "U(" d ")" => Functor.obj (Tor (WeightedModuleCategory R) d) (ModuleCat.of R K)

include ha hz in
private theorem quotientTor_smul_factors (r : R) (d : ℕ) (x : (U(d)).obj N) :
    r • x = (algebraMap K R (algebraMap R K r)) • x := by
  let E := (torPointIsoExterior K a ha hz d).toLinearEquiv
  apply E.injective
  rw [map_smul, map_smul]
  change algebraMap R K r • E x =
    algebraMap R K (algebraMap K R (algebraMap R K r)) • E x
  rw [← IsScalarTower.algebraMap_apply K R K, Algebra.algebraMap_self_apply]

variable (σ : R ≃+* R)
variable (hσ : ∀ r, algebraMap R K (σ r) = algebraMap R K r)
variable (hI : I(σ ∘ a) ≤ I(a))

/-- A weighted equivariance comparison with a cyclic quotient can be
verified on the class of one, the generator of that quotient. -/
theorem weightedEquiv_of_equationQuotient_generator
    {M : ModuleCat.{u} R} (g : M ⟶ (twist).obj M) (i : M ≅ N) (r : R)
    (hOne : (i.inv ≫ g ≫ (twist).map i.hom) (1 : R ⧸ I(a)) =
      Ideal.Quotient.mk I(a) (σ r)) :
    i.hom ≫ wAct[r] = g ≫ (twist).map i.hom := by
  let u : N := (1 : R ⧸ I(a))
  let k : N ⟶ (twist).obj N := i.inv ≫ g ≫ (twist).map i.hom
  have h₁ : (wAct[r]) u = k u := by
    change qAct (r • (1 : R ⧸ I(a))) = k u
    rw [Algebra.smul_def, mul_one]
    change qAct (Ideal.Quotient.mk I(a) r) = k u
    rw [equationQuotientAutomorphism_apply_mk]
    exact hOne.symm
  have hk : wAct[r] = k := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (x : R ⧸ I(a))
    have hx : x = v • u := by
      change x = v • (1 : R ⧸ I(a))
      rw [Algebra.smul_def, mul_one]
      exact hv.symm
    rw [hx, map_smul, map_smul]
    exact congrArg (v • ·) h₁
  rw [hk]
  change i.hom ≫ i.inv ≫ g ≫ (twist).map i.hom = _
  rw [← Category.assoc i.hom i.inv, i.hom_inv_id, Category.id_comp]

/-- A generator check for the actual ideal is also a check for any
regular equations generating that ideal. -/
theorem exists_weightedEquiv_of_ideal_generator
    {M : ModuleCat.{u} R} (g : M ⟶ (twist).obj M)
    {J : Ideal R} (hJ : J = I(a)) (i : M ≅ ModuleCat.of R (R ⧸ J)) (r : R)
    (hOne : (i.inv ≫ g ≫ (twist).map i.hom) (1 : R ⧸ J) =
      Ideal.Quotient.mk J (σ r)) :
    ∃ i' : M ≅ N, i'.hom ≫ wAct[r] = g ≫ (twist).map i'.hom := by
  subst J
  exact ⟨i, weightedEquiv_of_equationQuotient_generator a σ hI g i r hOne⟩

include ha hz in
/-- Any module identified equivariantly with the graph quotient, up to
a scalar in a local trivialization, has the predicted native point Tor
trace. This comparison applies degree by degree. -/
theorem trace_pointTorSemilinearAction_weightedEquiv
    {M : ModuleCat.{u} R} (g : M ⟶ (twist).obj M) (i : M ≅ N) (r : R)
    (hi : i.hom ≫ wAct[r] = g ≫ (twist).map i.hom) (d : ℕ) :
    LinearMap.trace K ((res).obj ((U(d)).obj M))
      ((res).map (pointTorSemilinearAction K σ hσ g d)).hom =
      algebraMap R K r *
        LinearMap.trace K (groundFieldPointTor K a d) (groundFieldPointTorAction K σ hσ a hI d) := by
  let E := ((res).mapIso ((U(d)).mapIso i)).toLinearEquiv
  let gK := ((res).map (pointTorSemilinearAction K σ hσ g d)).hom
  let wK := ((res).map (pointTorSemilinearAction K σ hσ (wAct[r]) d)).hom
  have hNaturality := pointTorSemilinearAction_naturality K σ hσ g (wAct[r]) i.hom hi d
  have hEq (x : (res).obj ((U(d)).obj M)) : E (gK x) = wK (E x) :=
    (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hNaturality) x).symm
  have hConj : E.conj gK = wK := by
    apply LinearMap.ext
    intro x
    change E (gK (E.symm x)) = wK x
    rw [hEq, E.apply_symm_apply]
  have hScalar : wK = algebraMap R K r • groundFieldPointTorAction K σ hσ a hI d := by
    apply LinearMap.ext
    intro x
    dsimp only [wK]
    rw [pointTorSemilinearAction_smul]
    change r • torPointAutomorphism K σ hσ a hI d x =
      (algebraMap K R (algebraMap R K r)) • torPointAutomorphism K σ hσ a hI d x
    exact quotientTor_smul_factors K a ha hz r d _
  rw [← LinearMap.trace_conj' gK E, hConj, hScalar, map_smul, smul_eq_mul]

include ha hz in
/-- In a local trivialization, a rank-one character twist contributes its
scalar at the point to the Euler trace of the actual ordered module. -/
theorem eulerTrace_pointTorSemilinearAction_weightedEquiv
    {M : ModuleCat.{u} R} (g : M ⟶ (twist).obj M) (i : M ≅ N) (r : R)
    (hi : i.hom ≫ wAct[r] = g ≫ (twist).map i.hom) :
    (∑ d ∈ Finset.range (n + 1), (-1 : K) ^ d *
      LinearMap.trace K ((res).obj ((U(d)).obj M))
        ((res).map (pointTorSemilinearAction K σ hσ g d)).hom) =
      algebraMap R K r * groundFieldPointTorEulerTrace K σ hσ a hI := by
  rw [groundFieldPointTorEulerTrace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [trace_pointTorSemilinearAction_weightedEquiv K a ha hz σ hσ hI g i r hi d]
  ring

end QtSelection.Geometry.Koszul
