import QtSelection.Geometry.Character.ActualMonomialGraphEuler
import QtSelection.Geometry.Character.PointTorWeightedTrace
import QtSelection.Geometry.Character.RegularQuotientPointTorSupport

/-!
# Character twists of the native smooth graph Euler trace
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent Character Koszul QtSelection.Macdonald
open RingTheory.Sequence


/-- The alternating trace of a specified semilinear map on the point Tor groups. -/
def pointTorSemilinearEulerTrace (k R : Type u) [Field k] [CommRing R]
    [Algebra k R] [Algebra R k] (σ : R ≃+* R)
    (hσ : ∀ s, algebraMap R k (σ s) = algebraMap R k s)
    {M : ModuleCat.{u} R} (g : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
    (r : ℕ) : k :=
  let res := ModuleCat.restrictScalars (algebraMap k R)
  ∑ d ∈ Finset.range (r + 1), (-1 : k) ^ d *
    LinearMap.trace k
      (res.obj (((Tor (ModuleCat.{u} R) d).obj (ModuleCat.of R k)).obj M))
      (res.map (pointTorSemilinearAction k σ hσ g d)).hom

/-- Enlarging the truncation of a native point Euler trace beyond its Tor
support leaves the trace unchanged. -/
theorem pointTorSemilinearEulerTrace_eq_of_vanishingAbove (k R : Type u) [Field k] [CommRing R]
    [Algebra k R] [Algebra R k] (σ : R ≃+* R)
    (hσ : ∀ s, algebraMap R k (σ s) = algebraMap R k s)
    {M : ModuleCat.{u} R} (g : M ⟶ (ModuleCat.restrictScalars σ.toRingHom).obj M)
    {r N : ℕ} (hr : r ≤ N)
    (hZero : ∀ p, r < p → CategoryTheory.Limits.IsZero
      (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R k)).obj M)) :
    pointTorSemilinearEulerTrace k R σ hσ g N = pointTorSemilinearEulerTrace k R σ hσ g r := by
  unfold pointTorSemilinearEulerTrace
  simp only
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))
  intro p _ hp
  have hp' : r < p := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hp
  have hz : pointTorSemilinearAction k σ hσ g p = 0 := (hZero p hp').eq_of_src _ _
  rw [hz, Functor.map_zero, ModuleCat.hom_zero, map_zero, mul_zero]

variable (K : Type u) [Field K] [Algebra ℚ K] [IsAlgClosed K] [Infinite K]
variable {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "cp" => IsLocalRing.closedPoint K
local notation "T" => DiagramTangentFamily K D
local notation "H" => ambientHooks D
local notation "mHook" => fun p : Hook =>
  hookMultiplicity (D Role.left) (Prod.fst p) (Prod.snd p) +
    hookMultiplicity (D Role.right) (Prod.fst p) (Prod.snd p) +
    hookMultiplicity (D Role.output) (Prod.fst p) (Prod.snd p)
local notation "dHook[" V "]" => fun p : Hook => lowerHookSectorRank K D V (Prod.fst p) (Prod.snd p)
local notation "S[" w "]" => ambientStalkAtGraphPoint K hn hm hsum w
local notation "J[" w "]" => RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.stalkMap (j) (w cp)))

private def qUnitMap (l : QTField →+* K) : Kˣ :=
  (Units.map l.toMonoidHom (Units.mk0 qParameter qParameter_ne_zero))⁻¹

private def tUnitMap (l : QTField →+* K) : Kˣ :=
  Units.map l.toMonoidHom (Units.mk0 tParameter tParameter_ne_zero)

variable (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
  (l : QTField →+* K)

private abbrev mappedStalkScale
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) : S[z] ≃+* S[z] :=
  actualAmbientStalkTorus K D hn hm h z (qUnitMap K l) (tUnitMap K l) hz

local notation "σ[" hZ "]" => mappedStalkScale K D hn hm h z l hZ

/-- The alternating trace on actual point Tor for a module with a geometric
stalk torus action. -/
def actualGraphWeightedPointEulerTrace
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    {M : ModuleCat.{u} S[z]}
    (g : M ⟶ (ModuleCat.restrictScalars (σ[hz]).toRingHom).obj M) (r : ℕ) : K := by
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let f := actualAmbientToGraphStalk K hn hm z
  let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z (qUnitMap K l) (tUnitMap K l) hz
  let hp : (e.comp f).comp σ.toAlgHom = e.comp f :=
    actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z (qUnitMap K l) (tUnitMap K l) hz
  let : Algebra S[z] K := (e.comp f).toRingHom.toAlgebra
  exact pointTorSemilinearEulerTrace K S[z] σ.toRingEquiv (AlgHom.congr_fun hp) g r

set_option maxHeartbeats 1800000 in
/-- For a cyclic local module over the actual graph quotient, an eigenvalue
on its generator multiplies the conormal hook product. The trace here is
the actual semilinear operator on Tor of the cyclic module. -/
theorem exists_actualGraphWeightedHookEuler_stable_of_generator
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus)
    (M : ModuleCat.{u} S[z]) (g : M ⟶ (ModuleCat.restrictScalars (σ[hz]).toRingHom).obj M)
    (i : M ≅ ModuleCat.of S[z] (S[z] ⧸ J[z])) (weight : K)
    (hOne :
      let := actualAmbientStalkAlgebra K hn hm z
      (i.inv ≫ g ≫ (ModuleCat.restrictScalars (σ[hz]).toRingHom).map i.hom)
        (1 : S[z] ⧸ J[z]) = Ideal.Quotient.mk (J[z]) (algebraMap K S[z] weight)) :
    ∃ (V : Submodule K T) (r : ℕ),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      ∀ N, r ≤ N → actualGraphWeightedPointEulerTrace K D hn hm h z l hz g N =
        weight * l (conormalEulerProduct H mHook (dHook[V])) := by
  obtain ⟨V, hV, r, a, hSpan, hReg, hEuler⟩ :=
    exists_actualGraphStalkHookEuler K D hn hm h z hz hSmooth l
  let := actualAmbientStalkAlgebra K hn hm z
  let := actualGraphStalkAlgebra K hn hm z
  let f := actualAmbientToGraphStalk K hn hm z
  let e := actualGraphStalkPointAlgebraHom K D hn hm h z hz
  let : Algebra S[z] K := (e.comp f).toRingHom.toAlgebra
  let : IsScalarTower K S[z] K := IsScalarTower.of_algebraMap_eq fun c ↦ ((e.comp f).commutes c).symm
  let σ := actualAmbientStalkTorusAlgEquiv K D hn hm h z (qUnitMap K l) (tUnitMap K l) hz
  let hp : (e.comp f).comp σ.toAlgHom = e.comp f :=
    actualAmbientStalkTorusAlgEquiv_fixed_point K D hn hm h z (qUnitMap K l) (tUnitMap K l) hz
  let hi := actualAmbientStalkTorusAlgEquiv_ker_iff K D hn hm h z (qUnitMap K l) (tUnitMap K l) hz
  let hσ : ∀ r, algebraMap S[z] K (σ.toRingEquiv r) = algebraMap S[z] K r := AlgHom.congr_fun hp
  let hI := equationIdeal_le_of_kernel_preserved a σ hSpan hi
  let t := algebraMap K S[z] weight
  have hOne' : (i.inv ≫ g ≫ (ModuleCat.restrictScalars (σ[hz]).toRingHom).map i.hom)
      (1 : S[z] ⧸ J[z]) = Ideal.Quotient.mk (J[z]) (σ t) := by
    change _ = Ideal.Quotient.mk (J[z]) (σ (algebraMap K S[z] weight))
    rw [σ.commutes]
    exact hOne
  obtain ⟨i', hTorus⟩ := exists_weightedEquiv_of_ideal_generator a σ.toRingEquiv hI g
    hSpan.symm i t hOne'
  have hZero (k : Fin r) : algebraMap S[z] K (a k) = 0 := by
    have hk : a k ∈ J[z] := hSpan ▸ Ideal.subset_span ⟨ULift.up k, rfl⟩
    have hfa : f (a k) = 0 := RingHom.mem_ker.mp hk
    change e (f (a k)) = 0
    rw [hfa, map_zero]
  refine ⟨V, r, hV, fun N hN ↦ ?_⟩
  have ht : algebraMap S[z] K t = weight := by
    change (e.comp f) (algebraMap K S[z] weight) = weight
    exact ((e.comp f).commutes weight).trans (Algebra.algebraMap_self_apply weight)
  have hTrace := eulerTrace_pointTorSemilinearAction_weightedEquiv K a hReg.1 hZero
    σ.toRingEquiv hσ hI g i' t hTorus
  change groundFieldPointTorEulerTrace K σ.toRingEquiv hσ a hI =
    l (conormalEulerProduct H mHook (dHook[V])) at hEuler
  rw [ht, hEuler] at hTrace
  change pointTorSemilinearEulerTrace K S[z] σ.toRingEquiv hσ g N = _
  exact (pointTorSemilinearEulerTrace_eq_of_vanishingAbove K S[z] σ.toRingEquiv hσ g hN
    (fun _ hp ↦ isZero_pointTor_of_regularFrame_of_lt K S[z] a hReg.1 hZero i' hp)).trans hTrace

/-- The regular length gives a truncation computing the weighted conormal trace. -/
theorem exists_actualGraphWeightedHookEuler_of_generator
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus)
    (M : ModuleCat.{u} S[z]) (g : M ⟶ (ModuleCat.restrictScalars (σ[hz]).toRingHom).obj M)
    (i : M ≅ ModuleCat.of S[z] (S[z] ⧸ J[z])) (weight : K)
    (hOne :
      let := actualAmbientStalkAlgebra K hn hm z
      (i.inv ≫ g ≫ (ModuleCat.restrictScalars (σ[hz]).toRingHom).map i.hom)
        (1 : S[z] ⧸ J[z]) = Ideal.Quotient.mk (J[z]) (algebraMap K S[z] weight)) :
    ∃ (V : Submodule K T) (r : ℕ),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      actualGraphWeightedPointEulerTrace K D hn hm h z l hz g r =
        weight * l (conormalEulerProduct H mHook (dHook[V])) := by
  obtain ⟨V, r, hV, hh⟩ := exists_actualGraphWeightedHookEuler_stable_of_generator
    K D hn hm h z l hz hSmooth M g i weight hOne
  exact ⟨V, r, hV, hh r le_rfl⟩

end QtSelection.Geometry.Replication
