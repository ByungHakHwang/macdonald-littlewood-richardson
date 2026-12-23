import QtSelection.Geometry.Character.MonomialTripleChartBaseChange

/-!
# Point and torus data on the three actual monomial Hilbert charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable Replication

set_option synthInstance.maxHeartbeats 100000

universe u

variable (K : Type u) [Field K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))

local notation "CL" => CoordinateRing K (ferrersWords D)
local notation "CM" => CoordinateRing K (ferrersWords E)
local notation "CN" => CoordinateRing K (ferrersWords L)
local notation "R" => TripleChartRing K D E L

local instance monomialMatchingPointInputRing : CommRing (CL ⊗[K] CM) :=
  @Algebra.TensorProduct.instCommRing K CL CM inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialMatchingPointInputAlgebra : Algebra K (CL ⊗[K] CM) :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL) («B» := CM)
local instance monomialMatchingPointChartRing : CommRing R :=
  @Algebra.TensorProduct.instCommRing K (CL ⊗[K] CM) CN
    inferInstance inferInstance inferInstance inferInstance inferInstance
local instance monomialMatchingPointChartAlgebra : Algebra K R :=
  Algebra.TensorProduct.leftAlgebra («R» := K) (S := K) («A» := CL ⊗[K] CM) («B» := CN)

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

/-- The actual triple Ferrers chart is Noetherian over the field. -/
theorem tripleChartRing_isNoetherian : IsNoetherianRing R := by
  let : Algebra.FiniteType K (CL ⊗[K] CM) :=
    (inferInstance : Algebra.FiniteType K CL).trans (Algebra.FiniteType.baseChange (A := CM) CL)
  let : Algebra.FiniteType K R :=
    (inferInstance : Algebra.FiniteType K (CL ⊗[K] CM)).trans
      (Algebra.FiniteType.baseChange (A := CN) (CL ⊗[K] CM))
  exact Algebra.FiniteType.isNoetherianRing K R

variable (a b : Kˣ)

theorem tripleChartScale_algebraMap_left :
    (tripleChartScale K D E L a b).toRingHom.comp (algebraMap CL R) =
      (algebraMap CL R).comp (chartScale K (ferrersWords D) a b).toRingHom :=
  congrArg AlgHom.toRingHom (tripleChartScale_comp_leftFactor K D E L a b)

theorem tripleChartScale_algebraMap_middle :
    (tripleChartScale K D E L a b).toRingHom.comp (algebraMap CM R) =
      (algebraMap CM R).comp (chartScale K (ferrersWords E) a b).toRingHom :=
  congrArg AlgHom.toRingHom (tripleChartScale_comp_middleFactor K D E L a b)

theorem tripleChartScale_algebraMap_output :
    (tripleChartScale K D E L a b).toRingHom.comp (algebraMap CN R) =
      (algebraMap CN R).comp (chartScale K (ferrersWords L) a b).toRingHom :=
  congrArg AlgHom.toRingHom (tripleChartScale_comp_outputFactor K D E L a b)

section Named

variable (A B C : YoungDiagram) (hA : A.card = n) (hB : B.card = m) (hC : C.card = n + m)

local notation "X" => monomialFerrersIndexOfCard A hA
local notation "Y" => monomialFerrersIndexOfCard B hB
local notation "Z" => monomialFerrersIndexOfCard C hC
local notation "T" => TripleChartRing K X Y Z
local notation "family" => (fun r : Role => match r with
  | .left => A
  | .right => B
  | .output => C)
local notation "sizes" => (And.intro hA (And.intro hB hC))
local notation "monomialPt" => monomialTripleChartPoint K (family) (sizes)

theorem monomialTripleChartRing_nontrivial : Nontrivial T :=
  (monomialPt).toRingHom.domain_nontrivial

theorem monomialTripleChartPoint_isScalarTower :
    let : Algebra T K := (monomialPt).toRingHom.toAlgebra
    IsScalarTower K T K := by
  let : Algebra T K := (monomialPt).toRingHom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro k
  change algebraMap K K k = (monomialPt) (algebraMap K T k)
  exact ((monomialPt).commutes k).symm

theorem monomialTripleChartPoint_eval_scale (r : T) :
    (monomialPt) (tripleChartScale K X Y Z a b r) = (monomialPt) r :=
  DFunLike.congr_fun (monomialTripleChartPoint_comp_tripleChartScale K (family) sizes a b) r

end Named

end QtSelection.Geometry.Character
