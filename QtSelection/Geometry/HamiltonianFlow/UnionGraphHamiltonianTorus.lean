import QtSelection.Geometry.HamiltonianFlow.RegularHamiltonianEquivariance
import QtSelection.Geometry.HamiltonianFlow.UnionGraphHamiltonian

/-!
# Equivariant regular Hamiltonians of actual union-graph equations
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas Character

universe u

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4

variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (F : FerrersIndex.{u} (n + m))
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "𝒜" => TripleChartRing K D E F
local notation "Y" => globalUnionGraphClosure K hn hm h
local notation "base" => globalUnionGraphClosureToBase K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "ambient" => chartTripleInclusion K D E F hn hm h
local notation "signs" => tripleWedgeSign (K := K) D E F
local notation "formX" => tripleWedgeX (K := K) D E F
local notation "formY" => tripleWedgeY (K := K) D E F

/-- A graph equation of the same weight as the signed trace form under
vertical scaling gives an ideal-preserving derivation commuting with
vertical scaling. The exact Hamiltonian identity also holds. -/
theorem exists_regularHamiltonian_preserving_unionGraphChart_commute_yScale
    (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y) [IsOpenImmersion b]
    (hb : b ≫ base = Spec.algebraMap K (𝒜 ⧸ I))
    (hi : b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient)
    (f : 𝒜) (hf : f ∈ I) (hWeight : ∀ t : Kˣ, tripleChartScale K D E F 1 t f = (t : K) • f) :
    ∃ V : Derivation K 𝒜 𝒜,
      regularContraction (K := K) signs formX formY V.liftKaehlerDifferential =
        KaehlerDifferential.D K 𝒜 f ∧
      (∀ z ∈ I, V z ∈ I) ∧
      ∀ t : Kˣ, Function.Commute V (tripleChartScale K D E F 1 t) := by
  let : Algebra.Smooth K 𝒜 := tripleChart_algebraSmooth D E F hn hm h
  let : IsReduced 𝒜 := isReduced_of_smooth K 𝒜
  obtain ⟨V, hV, hStable⟩ := exists_regularHamiltonian_preserving_unionGraphChart
    D E F hn hm h I b hb hi f hf
  refine ⟨V, hV, hStable, fun t ↦ ?_⟩
  apply regularHamiltonian_commute_of_same_weight signs formX formY V f hV
    (tripleChartScale K D E F 1 t) (t : K) (hWeight t) ?_ (tripleWedge_nondegenerate D E F)
  intro e v w
  simpa only [Units.val_one, one_mul] using tripleWedgeForm_scale D E F 1 t e v w

end QtSelection.Geometry.HamiltonianFlow
