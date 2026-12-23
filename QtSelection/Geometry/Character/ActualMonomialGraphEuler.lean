import QtSelection.Geometry.Character.ActualGraphStalkHookEuler
import QtSelection.Geometry.Character.ActualMonomialStalkConormalTorus

/-!
# The native hook Euler product at a smooth monomial graph point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent Character Koszul QtSelection.Macdonald
open RingTheory.Sequence


variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] [Infinite K]
variable {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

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

/-- The genuine smooth monomial graph point has the native local Tor
Euler trace specified by its tangent hook multiplicities. The trace uses
the actual geometric torus and the field map on the formal parameters. -/
theorem exists_actualGraphStalkHookEuler
    (z : Spec (CommRingCat.of K) ⟶ X)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus)
    (l : QTField →+* K) :
    ∃ (V : Submodule K T),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      ∃ (r : ℕ) (eqs : Fin r → S[z]) (hSpan : Ideal.span (Set.range (finEquations eqs)) = J[z]),
        IsRegular S[z] (List.ofFn eqs) ∧
          actualGraphStalkHookEulerTrace K D hn hm h z hz l eqs hSpan =
            l (conormalEulerProduct H mHook (dHook[V])) := by
  obtain ⟨V, hV, c, hc⟩ :=
    exists_actualMonomialStalkConormalTorusEquiv K D hn hm h z hz hSmooth
  let aq := (Units.map l.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero))⁻¹
  let t₀ := Units.map l.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)
  exact ⟨V, hV, exists_actualGraphStalkHookEuler_of_conormal K D hn hm h z hz hSmooth l V hV
    ⟨c, hc aq t₀⟩⟩

end QtSelection.Geometry.Replication
