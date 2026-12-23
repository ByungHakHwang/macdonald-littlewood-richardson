import QtSelection.Geometry.Character.ActualGraphStalkAlgebra
import QtSelection.Geometry.Character.ActualGraphHookEuler

/-!
# The hook trace on the native local Tor of the monomial graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent Character Koszul QtSelection.Macdonald
open RingTheory.Sequence


variable (K : Type u) [Field K] {n m : ℕ}
  (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "j" => Scheme.Hom.imageι (G)
local notation "X" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "T" => DiagramTangentFamily K D
local notation "H" => ambientHooks D
local notation "mHook" => fun p : Hook =>
  hookMultiplicity (D Role.left) (Prod.fst p) (Prod.snd p) +
    hookMultiplicity (D Role.right) (Prod.fst p) (Prod.snd p) +
    hookMultiplicity (D Role.output) (Prod.fst p) (Prod.snd p)
local notation "dHook[" V "]" => fun p : Hook => lowerHookSectorRank K D V (Prod.fst p) (Prod.snd p)
local notation "cp" => IsLocalRing.closedPoint K
local notation "S[" w "]" => ambientStalkAtGraphPoint K hn hm hsum w
local notation "J[" w "]" => RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.stalkMap (j) (w cp)))

private def qUnitMapped (l : QTField →+* K) : Kˣ :=
  (Units.map l.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero))⁻¹

private def tUnitMapped (l : QTField →+* K) : Kˣ :=
  Units.map l.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)

/-- The native local Tor Euler trace, taken at the pair of formal torus
parameters mapped into the geometric coefficient field. -/
def actualGraphStalkHookEulerTrace (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) (l : QTField →+* K)
    {r : ℕ} (eqs : Fin r → S[z]) (hSpan : Ideal.span (Set.range (finEquations eqs)) = J[z]) : K := by
  letI := actualAmbientStalkAlgebra K hn hm z
  letI := actualGraphStalkAlgebra K hn hm z
  let f := actualAmbientToGraphStalk K hn hm z
  let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
  let aq := qUnitMapped K l
  let t₀ := tUnitMapped K l
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z aq t₀ hz
  let hp : (e.comp f).comp σ.toAlgHom = e.comp f :=
    actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z aq t₀ hz
  let hi : ∀ x, f (σ x) = 0 ↔ f x = 0 :=
    actualAmbientStalkTorusAlgEquiv_ker_iff K D hn hm h z aq t₀ hz
  let : Algebra S[z] K := (e.comp f).toRingHom.toAlgebra
  let : IsScalarTower K S[z] K := IsScalarTower.of_algebraMap_eq fun k ↦ ((e.comp f).commutes k).symm
  exact groundFieldPointTorEulerTrace K σ.toRingEquiv (AlgHom.congr_fun hp) eqs
    (equationIdeal_le_of_kernel_preserved eqs σ hSpan hi)

variable [Algebra ℚ K] [IsAlgClosed K] [Infinite K]

/-- The local regular equations of the actual graph compute the hook Euler
product when its conormal pairing is supplied in the literal stalk algebras. -/
theorem exists_actualGraphStalkHookEuler_of_conormal
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus)
    (l : QTField →+* K) (V : Submodule K T)
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ)
    (hConormal :
      letI := actualAmbientStalkAlgebra K hn hm z
      letI := actualGraphStalkAlgebra K hn hm z
      let f := actualAmbientToGraphStalk K hn hm z
      let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
      let aq := qUnitMapped K l
      let t₀ := tUnitMapped K l
      let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z aq t₀ hz
      let hp := actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z aq t₀ hz
      let hi := actualAmbientStalkTorusAlgEquiv_ker_iff K D hn hm h z aq t₀ hz
      ∃ F : PointConormalFiber f e ≃ₗ[K] Module.Dual K (T ⧸ V),
        F.toLinearMap.comp (pointConormalAutomorphism σ hp hi).toLinearMap =
          (actualNormalTorus K D hn hm h aq t₀ V hV).dualMap.comp F.toLinearMap) :
    ∃ (r : ℕ) (eqs : Fin r → S[z]) (hSpan : Ideal.span (Set.range (finEquations eqs)) = J[z]),
      IsRegular S[z] (List.ofFn eqs) ∧
        actualGraphStalkHookEulerTrace K D hn hm h z hz l eqs hSpan =
          l (conormalEulerProduct H mHook (dHook[V])) := by
  have hx : z cp ∈ (π).smoothLocus :=
    (show (default : PrimeSpectrum K) = cp from Subsingleton.elim _ _) ▸ hSmooth
  obtain ⟨r, eqs, hSpan, hReg⟩ := exists_actualGraphStalkRegularEquations K hn hm hsum z hx
  obtain ⟨F, hF⟩ := hConormal
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let f := actualAmbientToGraphStalk K hn hm z
  let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
  let aq := qUnitMapped K l
  let t₀ := tUnitMapped K l
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z aq t₀ hz
  let hp : (e.comp f).comp σ.toAlgHom = e.comp f :=
    actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z aq t₀ hz
  let hi : ∀ x, f (σ x) = 0 ↔ f x = 0 :=
    actualAmbientStalkTorusAlgEquiv_ker_iff K D hn hm h z aq t₀ hz
  refine ⟨r, eqs, hSpan, hReg, ?_⟩
  exact groundFieldPointTorEulerTrace_eq_actualGraphHookEuler K D hn hm h
    z hz hSmooth l eqs hReg.1 σ hSpan hp hi V hV F hF

end QtSelection.Geometry.Replication
