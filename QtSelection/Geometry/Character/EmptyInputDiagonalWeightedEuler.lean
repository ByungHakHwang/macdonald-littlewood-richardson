import QtSelection.Geometry.Character.DiagonalHookEulerNormalization
import QtSelection.Geometry.Character.DiagonalMonomialConormal
import QtSelection.Geometry.Character.FramedPointTorEulerBaseChange
import QtSelection.Geometry.Character.PointConormalLocalizingAutomorphism
import QtSelection.Geometry.Character.WeightedPointTorConormal

/-!
# The weighted diagonal Euler character on a monomial Hilbert chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open Koszul Replication MonomialChart.Atlas MonomialChart.Representable _root_.QtSelection.Macdonald

set_option quotPrecheck false
set_option maxHeartbeats 1800000

/-! The next lemmas use variable modules and rings, so their proofs do not unfold the chart. -/

private theorem basis_map_eigen {k ι V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (C : V ≃ₗ[k] W) (s : V ≃ₗ[k] V) (s' : W ≃ₗ[k] W)
    (hC : C.toLinearMap.comp s.toLinearMap = s'.toLinearMap.comp C.toLinearMap)
    (c : Module.Basis ι k V) (w : ι → k) (hs : ∀ j, s (c j) = w j • c j) (j : ι) :
    s' (c.map C j) = w j • c.map C j := by
  rw [Module.Basis.map_apply]
  exact (DFunLike.congr_fun hC (c j)).symm.trans ((congrArg C (hs j)).trans (C.map_smul _ _))

private theorem quotientWeightedSemilinear_one {B : Type} [CommRing B] (I : Ideal B)
    (α : B ≃+* B) (hI : I.map α.toRingHom ≤ I) (c : B) :
    (quotientWeightedSemilinear I α hI c (1 : B ⧸ I) : B ⧸ I) = Ideal.Quotient.mk I c := by
  change (quotientWeightedSemilinear I α hI c (Ideal.Quotient.mk I 1) : B ⧸ I) = _
  rw [quotientWeightedSemilinear_mk, map_one, mul_one]

private theorem quotientWeightedSemilinear_one_smul {B : Type} [CommRing B] (I : Ideal B)
    (α : B ≃+* B) (hI : I.map α.toRingHom ≤ I) (c : B) :
    (quotientWeightedSemilinear I α hI c (1 : B ⧸ I) : B ⧸ I) = c • (1 : B ⧸ I) :=
  (quotientWeightedSemilinear_one I α hI c).trans
    (by rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq])

variable (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (D : YoungDiagram)

local notation "A" => CoordinateRing K (ferrersWords (diagramFerrersIndex.{0} D))
local notation "R" => A ⊗[K] A
local instance emptyInputDiagonalTensorRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K A A inferInstance inferInstance inferInstance inferInstance inferInstance
local notation "v" => (monomialChartPoint.{0} (K := K) K D : A →ₐ[K] K)
local notation "μ" => (Algebra.TensorProduct.lmul' K : R →ₐ[K] A)

/-- The prime of the surviving monomial point in the common Ferrers chart. -/
abbrev emptyInputDiagonalChartPrime : Ideal A := RingHom.ker (v).toRingHom

local notation "q" => emptyInputDiagonalChartPrime K D

instance emptyInputDiagonalChartPrime_isPrime : (q).IsPrime := RingHom.ker_isPrime (v).toRingHom

local notation "p" => (Ideal.comap (AlgHom.toRingHom (μ)) (q) : Ideal R)
local notation "S" => Localization.AtPrime p
local notation "U" => Localization.AtPrime q

private def emptyInputDiagonalLocalMap : (S) →ₐ[K] (U) :=
  Geometry.closedImmersionLocalAlgHom (K := K) («A» := R) (B := A) (μ) (q)

omit [CharZero K] [IsAlgClosed K] in
private theorem emptyInputDiagonalChartPrime_eq : (q) = RingHom.ker (v).toRingHom := rfl

private def emptyInputDiagonalLocalPoint : (U) →ₐ[K] K :=
  rationalPointAtPrime (K := K) (B := A) (q) (v) (emptyInputDiagonalChartPrime_eq K D)

local notation "f" => emptyInputDiagonalLocalMap K D
local notation "e" => emptyInputDiagonalLocalPoint K D
local notation "J" => RingHom.ker (f).toRingHom

local instance : Algebra.FormallySmooth K R := Algebra.FormallySmooth.comp K A R
local instance : Algebra.FiniteType K R :=
  (inferInstance : Algebra.FiniteType K A).trans (Algebra.FiniteType.baseChange («A» := A) A)

variable (ev : QTField →+* K)

local notation "a" => Units.map ev.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero)
local notation "b" => (Units.map ev.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero))⁻¹
local notation "τ" => chartScaleEquiv (w := ferrersWords (diagramFerrersIndex.{0} D)) (a) (b)
local notation "σ" => Algebra.TensorProduct.congr (τ) (τ)
local notation "w" => ev (qParameter ^ (∑ c ∈ D.cells, c.2) * (tParameter⁻¹) ^ diagramNStatistic D)

omit [CharZero K] [IsAlgClosed K] in
private theorem emptyInputDiagonalChart_multiplication_surjective : Function.Surjective (μ) := by
  intro x
  exact ⟨x ⊗ₜ[K] 1, by simp⟩

omit [IsAlgClosed K] in
private theorem emptyInputDiagonalChart_eval_product :
    (∏ i : ↥D.cells ⊕ ↥D.cells, (1 - diagonalMonomialConormalWeight K D (a) (b) i)) =
      ev (∏ c ∈ D.cells, hookUpper (hook D c) *
        (1 - (qParameter⁻¹) ^ arm D c * (tParameter⁻¹) ^ (leg D c + 1))) := by
  rw [diagonalMonomialConormalWeight_eulerProduct, map_prod]
  apply Finset.prod_congr rfl
  intro c _
  simp [hookUpper_eq, hook, Units.val_inv_eq_inv_val]

/-- A semilinear frame of the diagonal sign module computes the point Tor
character on the prime localization of the literal Hilbert chart. -/
theorem exists_emptyInputDiagonalChartPointEuler_eq_monomialPolynomialTor
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn))
    (σ' : (S) ≃ₐ[K] (S)) (hPoint' : ((e).comp (f)).comp σ'.toAlgHom = (e).comp (f))
    (hIdeal' : ∀ x, (f) (σ' x) = 0 ↔ (f) x = 0)
    (hScale : ∀ x : R, algebraMap R (S) ((σ) x) = σ' (algebraMap R (S) x))
    {M : ModuleCat (S)} (g : M ⟶ (ModuleCat.restrictScalars σ'.toRingHom).obj M)
    (i : M ≅ ModuleCat.of (S) ((S) ⧸ J))
    (hOne : (i.inv ≫ g ≫ (ModuleCat.restrictScalars σ'.toRingHom).map i.hom)
      (1 : (S) ⧸ J) = Ideal.Quotient.mk _ (algebraMap K (S) (w))) :
    ∃ r, ∀ N, r ≤ N →
      let : Algebra (S) K := ((e).comp (f)).toRingHom.toAlgebra
      let value := pointTorSemilinearEulerTrace K (S) σ'.toRingEquiv (AlgHom.congr_fun hPoint') g N
      value = monomialPolynomialTorEulerTraceAllLengths K ⊥ D D
        (n := 0) (m := D.card) rfl rfl (Nat.zero_add D.card).symm (a) (b) ∧
      value = monomialPolynomialTorEulerTraceAllLengths K D ⊥ D
        (n := D.card) (m := 0) rfl rfl rfl (a) (b) := by
  have hf := emptyInputDiagonalChart_multiplication_surjective K D
  have hP : ((e).comp (f)).comp (IsScalarTower.toAlgHom K R (S)) = (v).comp (μ) := by
    apply AlgHom.ext
    intro x
    exact (congrArg (e) (Geometry.closedImmersionLocalAlgHom_algebraMap (μ) (q) x)).trans
      (rationalPointAtPrime_algebraMap (q) (v) rfl ((μ) x))
  have hM : (Ideal.primeCompl p).map (μ).toRingHom = Ideal.primeCompl q :=
    Submonoid.map_comap_eq_of_surjective («f» := (μ).toRingHom) hf (Ideal.primeCompl q)
  have hComm : (f).toRingHom.comp (algebraMap R (S)) = (algebraMap A (U)).comp (μ).toRingHom :=
    RingHom.ext (Geometry.closedImmersionLocalAlgHom_algebraMap (μ) (q))
  have hFiber := exists_pointConormalFiberEquiv_of_equivariant_localizing_maps
    (K := K) («A» := R) (B := A) (A' := (S)) (B' := (U)) (μ) (f) (v) (e) hComm
    (Ideal.primeCompl p) (Ideal.primeCompl q) hM
  obtain ⟨C, hC⟩ := hFiber
    hP (σ) σ' (diagonalPointTensorEquiv_fixesPoint (v) (τ) (monomialChartScaleEquiv_fixesPoint K D (a) (b)))
    hPoint' (diagonalPointTensorEquiv_preservesKernel (τ)) hIdeal' hScale
  let c := diagonalMonomialConormalBasis K D
  obtain ⟨r, hr⟩ := exists_pointTorSemilinearEuler_of_smoothClosedImmersion
    (μ) (q) (v) rfl hf σ' hPoint' hIdeal' g i (w) hOne (c.map C)
    (diagonalMonomialConormalWeight K D (a) (b))
    (basis_map_eigen C _ _ hC c _ (diagonalMonomialConormalBasis_scale K D (a) (b)))
  refine ⟨r, fun N hN ↦ ?_⟩
  have hCompute := hr N hN
  rw [emptyInputDiagonalChart_eval_product K D ev, ← map_mul] at hCompute
  have hPolynomial := emptyInputDiagonalHookEuler_eq_monomialPolynomialTor D ev hFlat
  exact ⟨hCompute.trans hPolynomial.1.symm, hCompute.trans hPolynomial.2.symm⟩

/-- The local Euler calculation is invariant under the coefficient
isomorphism to the actual ambient stalk and a normalized frame of its
actual sign module. -/
theorem exists_emptyInputDiagonalPointEuler_of_stalkFrame
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn))
    (σ' : (S) ≃ₐ[K] (S)) (hPoint' : ((e).comp (f)).comp σ'.toAlgHom = (e).comp (f))
    (hIdeal' : ∀ x, (f) (σ' x) = 0 ↔ (f) x = 0)
    (hScale : ∀ x : R, algebraMap R (S) ((σ) x) = σ' (algebraMap R (S) x))
    {B : Type} [CommRing B] [Algebra K B] (j : (S) ≃ₐ[K] B) (β : B ≃ₐ[K] B)
    (eB : B →ₐ[K] K) (hB : eB.comp β.toAlgHom = eB)
    (hEval : eB.comp j.toAlgHom = (e).comp (f)) (hTorus : ∀ x, j (σ' x) = β (j x))
    {M : ModuleCat B} (g : M ⟶ (ModuleCat.restrictScalars β.toRingHom).obj M)
    (I : Ideal B) (hI : I = (J).map j.toRingHom) (i : M ≅ ModuleCat.of B (B ⧸ I))
    (hOne : (g (i.inv (1 : B ⧸ I)) : M) = algebraMap K B (w) • i.inv (1 : B ⧸ I)) :
    ∃ r, ∀ N, r ≤ N →
      let : Algebra B K := eB.toRingHom.toAlgebra
      let value := pointTorSemilinearEulerTrace K B β.toRingEquiv (AlgHom.congr_fun hB) g N
      value = monomialPolynomialTorEulerTraceAllLengths K ⊥ D D
        (n := 0) (m := D.card) rfl rfl (Nat.zero_add D.card).symm (a) (b) ∧
      value = monomialPolynomialTorEulerTraceAllLengths K D ⊥ D
        (n := D.card) (m := 0) rfl rfl rfl (a) (b) := by
  let Q := ModuleCat.of (S) ((S) ⧸ J)
  let scalar := algebraMap K (S) (w)
  have hStable : (J).map σ'.toRingHom ≤ J := by
    refine Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ RingHom.mem_ker.mpr ?_)
    exact (hIdeal' x).mpr (RingHom.mem_ker.mp hx)
  let v₀ := quotientWeightedSemilinear (J) σ'.toRingEquiv hStable scalar
  have hV := quotientWeightedSemilinear_one (J) σ'.toRingEquiv hStable scalar
  have hC : IsUnit scalar := by
    apply IsUnit.map
    apply IsUnit.map
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ qParameter_ne_zero)).mul
      (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero tParameter_ne_zero)))
  have hV' := quotientWeightedSemilinear_one_smul (J) σ'.toRingEquiv hStable scalar
  have hW : (g (i.inv (1 : B ⧸ I)) : M) = j scalar • i.inv (1 : B ⧸ I) := by
    rw [show j scalar = algebraMap K B (w) from j.commutes _]
    exact hOne
  obtain ⟨r, hr⟩ := exists_emptyInputDiagonalChartPointEuler_eq_monomialPolynomialTor K D ev hFlat
    σ' hPoint' hIdeal' hScale v₀ (Iso.refl Q) (by
      change (v₀ (1 : (S) ⧸ J) : (S) ⧸ J) = Ideal.Quotient.mk (J) scalar
      exact hV)
  refine ⟨r, fun N hN ↦ ?_⟩
  have hCompare (θ : (S) →+* K) (heq : θ = eB.toRingHom.comp j.toRingHom)
      (hFix : ∀ x, θ (σ' x) = θ x) :
      let : Algebra (S) K := θ.toAlgebra
      let : Algebra B K := eB.toRingHom.toAlgebra
      pointTorSemilinearEulerTrace K (S) σ'.toRingEquiv hFix v₀ N =
        pointTorSemilinearEulerTrace K B β.toRingEquiv (AlgHom.congr_fun hB) g N := by
    subst θ
    have hsB : eB.toRingHom.comp (algebraMap K B) = RingHom.id K :=
      RingHom.ext (fun x ↦ (eB.commutes x).trans (Algebra.algebraMap_self_apply x))
    have hsR : (eB.toRingHom.comp j.toRingHom).comp (algebraMap K (S)) = RingHom.id K := by
      apply RingHom.ext
      intro x
      change eB (j (algebraMap K (S) x)) = x
      rw [j.commutes]
      exact (eB.commutes x).trans (Algebra.algebraMap_self_apply x)
    exact pointTorEuler_eq_of_cyclicFrames_flatBaseChange j.toRingHom eB.toRingHom
      (RingHom.Flat.of_bijective j.bijective) hsR hsB σ'.toRingEquiv β.toRingEquiv hTorus hFix
      (AlgHom.congr_fun hB) v₀ g (J) I hI (Iso.refl Q) i scalar hC hV' hW N
  have h := hCompare ((e).comp (f)).toRingHom
    (congrArg AlgHom.toRingHom hEval.symm) (AlgHom.congr_fun hPoint')
  exact ⟨h.symm.trans (hr N hN).1, h.symm.trans (hr N hN).2⟩

/-- The rational evaluation in the native ambient stalk transported from
the monomial point of the affine chart. -/
def emptyInputDiagonalStalkEvaluation {B : Type} [CommRing B] (j : (S) ≃+* B) : B →+* K :=
  ((e).comp (f)).toRingHom.comp j.symm.toRingHom

omit [CharZero K] [IsAlgClosed K] in
/-- Compatibility with chart scaling makes the native torus fix the
rational evaluation of the monomial point. -/
theorem emptyInputDiagonalStalkEvaluation_fixesPoint {B : Type} [CommRing B]
    (j : (S) ≃+* B) (β : B ≃+* B) (σ' : (S) ≃ₐ[K] (S))
    (hPoint' : ((e).comp (f)).comp σ'.toAlgHom = (e).comp (f))
    (hTorus : ∀ x, j (σ' x) = β (j x)) (x : B) :
    emptyInputDiagonalStalkEvaluation K D j (β x) = emptyInputDiagonalStalkEvaluation K D j x := by
  obtain ⟨y, rfl⟩ := j.surjective x
  change ((e).comp (f)) (j.symm (β (j y))) = ((e).comp (f)) (j.symm (j y))
  rw [← hTorus, j.symm_apply_apply, j.symm_apply_apply]
  exact AlgHom.congr_fun hPoint' y

/-- The formula on a native matching sign stalk can be applied using its
ring isomorphism from the chart, with the coefficient action transported
along that very isomorphism. -/
theorem exists_emptyInputDiagonalPointEuler_of_stalkRingFrame
    (hFlat : ∀ (n : ℕ) (hn : 0 < n), Flat (isospectralToHilbert K hn))
    (σ' : (S) ≃ₐ[K] (S)) (hPoint' : ((e).comp (f)).comp σ'.toAlgHom = (e).comp (f))
    (hIdeal' : ∀ x, (f) (σ' x) = 0 ↔ (f) x = 0)
    (hScale : ∀ x : R, algebraMap R (S) ((σ) x) = σ' (algebraMap R (S) x))
    {B : Type} [CommRing B] (j : (S) ≃+* B) (β : B ≃+* B) (hTorus : ∀ x, j (σ' x) = β (j x))
    {M : ModuleCat B} (g : M ⟶ (ModuleCat.restrictScalars β.toRingHom).obj M)
    (I : Ideal B) (hI : I = (J).map j.toRingHom) (i : M ≅ ModuleCat.of B (B ⧸ I))
    (hOne : (g (i.inv (1 : B ⧸ I)) : M) = j (algebraMap K (S) (w)) • i.inv (1 : B ⧸ I)) :
    ∃ r, ∀ N, r ≤ N →
      let : Algebra K B := (j.toRingHom.comp (algebraMap K (S))).toAlgebra
      let : Algebra B K := (emptyInputDiagonalStalkEvaluation K D j).toAlgebra
      let value := pointTorSemilinearEulerTrace K B β
        (emptyInputDiagonalStalkEvaluation_fixesPoint K D j β σ' hPoint' hTorus) g N
      value = monomialPolynomialTorEulerTraceAllLengths K ⊥ D D
        (n := 0) (m := D.card) rfl rfl (Nat.zero_add D.card).symm (a) (b) ∧
      value = monomialPolynomialTorEulerTraceAllLengths K D ⊥ D
        (n := D.card) (m := 0) rfl rfl rfl (a) (b) := by
  let : Algebra K B := (j.toRingHom.comp (algebraMap K (S))).toAlgebra
  let jK : (S) ≃ₐ[K] B := { toRingEquiv := j, commutes' := fun _ ↦ rfl }
  let βK : B ≃ₐ[K] B :=
    { toRingEquiv := β
      commutes' := fun x ↦ by
        change β (j (algebraMap K (S) x)) = j (algebraMap K (S) x)
        rw [← hTorus, σ'.commutes] }
  let eB := ((e).comp (f)).comp jK.symm.toAlgHom
  have hB : eB.comp βK.toAlgHom = eB :=
    AlgHom.ext (emptyInputDiagonalStalkEvaluation_fixesPoint K D j β σ' hPoint' hTorus)
  have hEval : eB.comp jK.toAlgHom = (e).comp (f) :=
    AlgHom.ext fun x ↦ congrArg ((e).comp (f)) (jK.symm_apply_apply x)
  exact exists_emptyInputDiagonalPointEuler_of_stalkFrame K D ev hFlat σ' hPoint' hIdeal' hScale
    jK βK eB hB hEval hTorus g I hI i hOne

end QtSelection.Geometry.Character
