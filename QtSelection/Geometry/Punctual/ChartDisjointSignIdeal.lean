import QtSelection.Geometry.Punctual.ChartMatchingQuotient
import QtSelection.Geometry.Punctual.DisjointMatchingCriteria
import QtSelection.Geometry.Punctual.DisjointSignIdeal
import QtSelection.Geometry.Punctual.OrderedChartScalarRetraction

/-!
# The framed sign ideal on the actual disjoint ordered matching chart
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable

universe u v

set_option quotPrecheck false
set_option hygiene false
local notation "D₀" => CoordinateRing K (ferrersWords D)
local notation "E₀" => CoordinateRing K (ferrersWords E)
local notation "L₀" => CoordinateRing K (ferrersWords L)
local notation "A" => orderedChartFiberRing K D R
local notation "B" => orderedChartFiberRing K E R
local notation "F" => (chartAffineFamily (IsScalarTower.toAlgHom K D₀ R) (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily (IsScalarTower.toAlgHom K E₀ R) (by simp) : AffineFamily PlaneVar R m)
local notation "H" => (chartAffineFamily (IsScalarTower.toAlgHom K L₀ R) (by simp) : AffineFamily PlaneVar R (n + m))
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

local instance : CommRing (A ⊗[R] B) :=
  @Algebra.TensorProduct.instCommRing R A B inferInstance inferInstance inferInstance
    inferInstance inferInstance

/-- Vanishing of the ordered matching ideal over a coefficient quotient
detects equality of the output chart family with the disjoint union. -/
theorem orderedChartMatchingIdeal_map_quotient_eq_bot_iff_disjointUnion
    (hn : 0 < n) (hm : 0 < m) (hc : IsCoprime (F).ideal (G).ideal) (I : Ideal R) :
    (orderedChartMatchingIdeal K D E L R).map
        (Ideal.Quotient.mk (I.map (algebraMap R (A ⊗[R] B)))) = ⊥ ↔
      (H).baseChange (Ideal.Quotient.mk I) = ((F).disjointUnion G hc).baseChange (Ideal.Quotient.mk I) := by
  let T := R ⧸ I
  let q := Ideal.Quotient.mk I
  let e := orderedInputQuotientEquiv K D E R I
  have hKer : RingHom.ker e.toRingHom = ⊥ := (RingHom.injective_iff_ker_eq_bot e.toRingHom).mp e.injective
  rw [orderedChartMatchingIdeal_map_quotient K D E L R I, Ideal.map_eq_bot_iff_le_ker, hKer,
    le_bot_iff]
  let F' : AffineFamily PlaneVar T n := chartAffineFamily (IsScalarTower.toAlgHom K D₀ T) (by simp)
  let G' : AffineFamily PlaneVar T m := chartAffineFamily (IsScalarTower.toAlgHom K E₀ T) (by simp)
  let H' : AffineFamily PlaneVar T (n + m) := chartAffineFamily (IsScalarTower.toAlgHom K L₀ T) (by simp)
  have hf : F' = (F).baseChange q := chartAffineFamily_coefficientQuotient K D R hn I
  have hg : G' = (G).baseChange q := chartAffineFamily_coefficientQuotient K E R hm I
  have hh : H' = (H).baseChange q := chartAffineFamily_coefficientQuotient K L R (Nat.add_pos_left hn m) I
  have hc' : IsCoprime F'.ideal G'.ideal := hf ▸ hg ▸ AffineFamily.baseChange_coprime q hc
  have hUnion : F'.disjointUnion G' hc' = ((F).disjointUnion G hc).baseChange q := by
    apply AffineFamily.ext
    rw [AffineFamily.disjointUnion_ideal, AffineFamily.baseChange_disjointUnion,
      AffineFamily.disjointUnion_ideal, hf, hg]
  have hMatch : orderedChartMatchingIdeal K D E L T = ⊥ ↔ H' = F'.disjointUnion G' hc' :=
    orderedChartMatchingIdeal_eq_bot_iff_disjointUnion K D E L T hn hm
      (orderedChartFiber_includeLeft_injective K D T E hm)
      (orderedChartFiber_includeRight_injective K D T E hn) hc'
  exact hMatch.trans (Iff.of_eq (congrArg₂ (fun x y : AffineFamily PlaneVar T (n + m) ↦ x = y) hh hUnion))

/-- A perfect projection on the finite projective ordered input chart cuts
out the disjoint union graph ideal. -/
theorem orderedChartProjectedMatchingIdeal_eq_disjointGraphIdeal_of_finiteProjective
    (hn : 0 < n) (hm : 0 < m) [Module.Finite R (A ⊗[R] B)] [Module.Projective R (A ⊗[R] B)]
    {p : A ⊗[R] B →ₗ[R] R} (hp : SignIdeal.IsPerfect (R := R) («A» := A ⊗[R] B) p)
    (hc : IsCoprime (F).ideal (G).ideal) :
    SignIdeal.projectedIdeal (R := R) («A» := A ⊗[R] B) p (orderedChartMatchingIdeal K D E L R) =
      (F).containmentIdeal H ⊔ (G).containmentIdeal H :=
  SignIdeal.projectedIdeal_eq_disjointUnionIdeal_of_finiteProjective («A» := A ⊗[R] B) F G H hc hp _
    (orderedChartMatchingIdeal_map_quotient_eq_bot_iff_disjointUnion K D E L R hn hm hc)

end QtSelection.Geometry.MonomialChart.Atlas
