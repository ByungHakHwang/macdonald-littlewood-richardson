import QtSelection.Geometry.Punctual.ProjectiveMatchingGraphClosure

/-!
# The ordered output map over the graph closure
-/

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable Character QuadraticChart AffineFamily

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "I" => orderedChartMatchingIdeal K D E L R
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "U" => A ⊗[R] B
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable [Flat (isospectralToHilbert K hn)] [Flat (isospectralToHilbert K hm)]

local instance projectiveGraphSurjectionInputRing : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- Flatness of the two input ordered projections and the punctual socle
condition make the ordered output map onto the input product over the
actual graph closure. -/
theorem graphClosureChart_exists_surjective_orderedMap_of_projective_of_socle
    (cOpen : IsOpenImmersion c) (hSocle : punctualOrderedFiberSocleOne K) :
    let T := R ⧸ JΓ
    ∃ f : orderedChartFiberRing K L T →ₐ[T]
        orderedChartFiberRing K D T ⊗[T] orderedChartFiberRing K E T,
      Function.Surjective f ∧
        f.comp (orderedChartFiberEval K L T) = orderedChartInputEval K D E T := by
  dsimp only
  let J := JΓ
  let T := R ⧸ J
  obtain ⟨a, b, ha, hb, hp, _⟩ :=
    orderedChartMatching_exists_projectiveNormalizedSignFrame K D E L R hn hm hSocle
  let p := SignIdeal.tensorProjection (Module.Dual.baseChange R a) (Module.Dual.baseChange R b)
  let P := SignIdeal.projectedIdeal (R := R) («A» := U) p I
  have hLocal := orderedChartProjectedMatchingIdeal_disjointBasic_graphKernel_of_tensorAlternates K D E L R hn hm h
    cOpen hSocle ha hb
  have hP : P ≤ J := by
    intro r hr
    exact (graphClosure_chart_ideal_mem_iff_disjointLocalizations K D E L R hn hm h cOpen P hLocal r).mpr
      fun s _ ↦ Ideal.mem_map_of_mem (algebraMap R (Localization.Away s)) hr
  let : Module.Finite R A := orderedChartFiberRing_finite K D R hn
  let : Module.Finite R B := orderedChartFiberRing_finite K E R hm
  let : Module.Projective R A := orderedChartFiberRing_projective_of_flat_of_socle K D R hn
  let : Module.Projective R B := orderedChartFiberRing_projective_of_flat_of_socle K E R hm
  have hI := (SignIdeal.projectedIdeal_le_iff_le_map_of_finiteProjective hp I J).mp hP
  have hMap : Ideal.map (Ideal.Quotient.mk (J.map (algebraMap R U))) I = ⊥ := by
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  let e := orderedInputQuotientEquiv K D E R J
  have hKer : RingHom.ker e.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective
  have hQuot : orderedChartMatchingIdeal K D E L T = ⊥ := by
    rw [orderedChartMatchingIdeal_map_quotient K D E L R J] at hMap
    rwa [Ideal.map_eq_bot_iff_le_ker, ← show e.toRingHom = _ from rfl, hKer, le_bot_iff] at hMap
  obtain ⟨f, hf, _⟩ := (orderedChartMatchingIdeal_eq_bot_iff K D E L T).mp hQuot
  refine ⟨f, ?_, hf⟩
  intro t
  obtain ⟨r, hr⟩ := orderedChartInputEval_surjective K D E T t
  exact ⟨orderedChartFiberEval K L T r, (DFunLike.congr_fun hf r).trans hr⟩

end QtSelection.Geometry.MonomialChart.Atlas
