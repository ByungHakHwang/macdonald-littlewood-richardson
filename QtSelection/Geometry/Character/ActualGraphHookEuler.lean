import QtSelection.Geometry.Replication.ActualNormalTangentHookBasis
import QtSelection.Geometry.Character.KoszulPointKernelTrace

/-!
# The hook Euler character from the actual normal tangent comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent Character Koszul QtSelection.Macdonald
open RingTheory.Sequence


variable (K : Type u) [Field K] [IsAlgClosed K] [Infinite K]
variable {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "T" => DiagramTangentFamily K D
local notation "H" => ambientHooks D
local notation "mHook" => fun p : Hook =>
  hookMultiplicity (D Role.left) (Prod.fst p) (Prod.snd p) +
    hookMultiplicity (D Role.right) (Prod.fst p) (Prod.snd p) +
    hookMultiplicity (D Role.output) (Prod.fst p) (Prod.snd p)
local notation "dHook[" W "]" => fun p : Hook => lowerHookSectorRank K D W (Prod.fst p) (Prod.snd p)

/-- For the actual smooth monomial graph point, any native conormal
comparison respecting its torus action computes the ground-field Euler
trace as the mapped hook product. The coefficient field may be an
algebraically closed extension of the rational-function field. -/
theorem groundFieldPointTorEulerTrace_eq_actualGraphHookEuler
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus)
    (l : QTField →+* K)
    {R B : Type u} [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
    {f : R →ₐ[K] B} {e : B →ₐ[K] K} {r : ℕ}
    (eqs : Fin r → R) (hReg : IsWeaklyRegular R (List.ofFn eqs))
    (σ : R ≃ₐ[K] R)
    (hSpan : Ideal.span (Set.range (finEquations eqs)) = RingHom.ker f.toRingHom)
    (hp : (e.comp f).comp σ.toAlgHom = e.comp f) (hi : ∀ x, f (σ x) = 0 ↔ f x = 0)
    (V : Submodule K T) (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ)
    (F : PointConormalFiber f e ≃ₗ[K] Module.Dual K (T ⧸ V))
    (hF :
      let aq := (Units.map l.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero))⁻¹
      let t₀ := Units.map l.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)
      F.toLinearMap.comp (pointConormalAutomorphism σ hp hi).toLinearMap =
        (actualNormalTorus K D hn hm h aq t₀ V hV).dualMap.comp F.toLinearMap) :
    let : Algebra R K := (e.comp f).toRingHom.toAlgebra
    let hσ : ∀ x, algebraMap R K (σ.toRingEquiv x) = algebraMap R K x := AlgHom.congr_fun hp
    let hI := equationIdeal_le_of_kernel_preserved eqs σ hSpan hi
    groundFieldPointTorEulerTrace K σ.toRingEquiv hσ eqs hI =
      l (conormalEulerProduct H mHook (dHook[V])) := by
  obtain ⟨V₀, hP, hV₀, basis, hWeights⟩ :=
    exists_actualNormalTangentDualHookBasis K D hn hm h z hz hSmooth
  have hEq : V₀ = V := by
    ext φ
    exact (hV₀ φ).trans (hV φ).symm
  subst V₀
  let aq := (Units.map l.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero))⁻¹
  let t₀ := Units.map l.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)
  let w := fun i : ConormalWeightIndex H mHook (dHook[V]) ↦ l (conormalWeight H mHook (dHook[V]) i)
  let b := basis.map F.symm
  have hb (i : ConormalWeightIndex H mHook (dHook[V])) :
      pointConormalAutomorphism σ hp hi (b i) = w i • b i := by
    apply F.injective
    change F (pointConormalAutomorphism σ hp hi (F.symm (basis i))) =
      F (w i • F.symm (basis i))
    have hact := DFunLike.congr_fun hF (F.symm (basis i))
    change F (pointConormalAutomorphism σ hp hi (F.symm (basis i))) =
      (actualNormalTorus K D hn hm h aq t₀ V hV).dualMap (F (F.symm (basis i))) at hact
    rw [hact, map_smul, F.apply_symm_apply, ← normalTangentDualScale_eq_actualNormalTorus K D hn hm h V hP hV,
      hWeights]
    have hw : (↑(aq ^ (conormalOccurrenceDegree K D V i).1 *
        t₀ ^ (conormalOccurrenceDegree K D V i).2) : K) = w i :=
      conormalOccurrenceScalar_map_qt K D V l i
    rw [hw]
  exact (groundFieldPointTorEulerTrace_eq_idealKernelConormalProd eqs hReg σ hSpan hp hi b w hb).trans
    (prod_one_sub_conormalWeight_map l H mHook (dHook[V]))

end QtSelection.Geometry.Replication
