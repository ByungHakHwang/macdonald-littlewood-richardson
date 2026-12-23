import QtSelection.Geometry.Replication.NamedChartTrace
import QtSelection.Geometry.MonomialTangent.TracePairingFamily
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothLagrangian

/-!
# Signed trace pairing in monomial coordinates at graph chart points

The chart derivation tangent carries the same signed trace pairing as
the tangent family of the three diagram ideals. At a smooth chart of
the graph closure, the transported tangent directions have zero pairing.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent RowPolynomials TraceBridge
open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] (D : Role → YoungDiagram)

private abbrev roleTangent (i : Role) :=
  diagramIdeal K (D i) →ₗ[Plane K] Plane K ⧸ diagramIdeal K (D i)

private def roleProductEquiv {L R O : Type*} [AddCommMonoid L] [Module K L]
    [AddCommMonoid R] [Module K R] [AddCommMonoid O] [Module K O]
    {V : Role → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
    (tL : L ≃ₗ[K] V .left) (tR : R ≃ₗ[K] V .right) (tO : O ≃ₗ[K] V .output) :
    ((L × R) × O) ≃ₗ[K] (∀ i, V i) where
  toFun x
    | .left => tL x.1.1
    | .right => tR x.1.2
    | .output => tO x.2
  invFun φ := ((tL.symm (φ .left), tR.symm (φ .right)), tO.symm (φ .output))
  left_inv x := by
    obtain ⟨⟨l, r⟩, o⟩ := x
    change ((tL.symm (tL l), tR.symm (tR r)), tO.symm (tO o)) = ((l, r), o)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv φ := by
    funext i
    cases i
    · exact tL.apply_symm_apply _
    · exact tR.apply_symm_apply _
    · exact tO.apply_symm_apply _
  map_add' x y := by
    funext i
    cases i
    · exact tL.map_add _ _
    · exact tR.map_add _ _
    · exact tO.map_add _ _
  map_smul' c x := by
    funext i
    cases i
    · exact tL.map_smul _ _
    · exact tR.map_smul _ _
    · exact tO.map_smul _ _

private theorem sumSignedRole (b : Role → K) :
    ∑ i, roleTraceSign K i * b i = b .left + b .right - b .output := by
  change ∑ i ∈ Role.all, _ = _
  rw [Role.all, Finset.sum_insert (by decide : Role.left ∉ {Role.right, Role.output}),
    Finset.sum_insert (by decide : Role.right ∉ ({Role.output} : Finset Role)), Finset.sum_singleton]
  simp only [roleTraceSign, one_mul, neg_one_mul, sub_eq_add_neg, add_assoc]

private theorem familyTraceForm_apply_roles (x y : DiagramTangentFamily K D) :
    type_of% ((familyTraceForm_apply K D (roleTraceSign K) x y).trans
      (sumSignedRole K (fun i ↦ monomialTraceForm K (D i) (x i) (y i)))) :=
  (familyTraceForm_apply K D (roleTraceSign K) x y).trans
    (sumSignedRole K (fun i ↦ monomialTraceForm K (D i) (x i) (y i)))

private theorem eq_of_signed_components (l r o l' r' o' lhs rhs : K)
    (h₁ : lhs = l + r - o) (h₂ : rhs = l' + r' - o')
    (hL : l = l') (hR : r = r') (hO : o = o') : lhs = rhs := by
  rw [h₁, h₂, hL, hR, hO]

section PointTriple

variable {ιL ιR ιO : Type u} [Fintype ιL] [DecidableEq ιL]
  [Fintype ιR] [DecidableEq ιR] [Fintype ιO] [DecidableEq ιO]
  {wL : ιL → ℕ × ℕ} {wR : ιR → ℕ × ℕ} {wO : ιO → ℕ × ℕ}
variable (eL : CoordinateRing K wL →ₐ[K] K) (eR : CoordinateRing K wR →ₐ[K] K)
  (eO : CoordinateRing K wO →ₐ[K] K)

local notation "pointTripleTangents" =>
  ((PointDerivation eL × PointDerivation eR) × PointDerivation eO)
local notation "pointTriplePairing" =>
  signedTriplePairing (pointedChartTraceForm eL) (pointedChartTraceForm eR) (pointedChartTraceForm eO)

private theorem pointTriplePairing_apply (x y : pointTripleTangents) :
    pointTriplePairing x y =
      pointedChartTraceForm eL x.1.1 y.1.1 +
        pointedChartTraceForm eR x.1.2 y.1.2 - pointedChartTraceForm eO x.2 y.2 := rfl

def pointTripleTangentEquiv
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom) :
    pointTripleTangents ≃ₗ[K] DiagramTangentFamily K D :=
  roleProductEquiv K (V := roleTangent K D)
    (namedDiagramChartDerivationEquiv (D .left) eL hIL)
    (namedDiagramChartDerivationEquiv (D .right) eR hIR)
    (namedDiagramChartDerivationEquiv (D .output) eO hIO)

private theorem pointTripleTangentEquiv_left
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x : pointTripleTangents) :
    pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .left =
      namedDiagramChartDerivationEquiv (D .left) eL hIL x.1.1 := rfl

private theorem pointTripleTrace_left
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x y : pointTripleTangents) :
    type_of% ((congrArg₂ (fun p q ↦ monomialTraceForm K (D .left) p q)
      (pointTripleTangentEquiv_left K D eL eR eO hIL hIR hIO x)
      (pointTripleTangentEquiv_left K D eL eR eO hIL hIR hIO y)).trans
      (monomialTraceForm_namedDiagramChartDerivationEquiv (D .left) eL hIL x.1.1 y.1.1)) :=
  (congrArg₂ (fun p q ↦ monomialTraceForm K (D .left) p q)
    (pointTripleTangentEquiv_left K D eL eR eO hIL hIR hIO x)
    (pointTripleTangentEquiv_left K D eL eR eO hIL hIR hIO y)).trans
    (monomialTraceForm_namedDiagramChartDerivationEquiv (D .left) eL hIL x.1.1 y.1.1)

private theorem pointTripleTangentEquiv_right
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x : pointTripleTangents) :
    pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .right =
      namedDiagramChartDerivationEquiv (D .right) eR hIR x.1.2 := rfl

private theorem pointTripleTrace_right
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x y : pointTripleTangents) :
    type_of% ((congrArg₂ (fun p q ↦ monomialTraceForm K (D .right) p q)
      (pointTripleTangentEquiv_right K D eL eR eO hIL hIR hIO x)
      (pointTripleTangentEquiv_right K D eL eR eO hIL hIR hIO y)).trans
      (monomialTraceForm_namedDiagramChartDerivationEquiv (D .right) eR hIR x.1.2 y.1.2)) :=
  (congrArg₂ (fun p q ↦ monomialTraceForm K (D .right) p q)
    (pointTripleTangentEquiv_right K D eL eR eO hIL hIR hIO x)
    (pointTripleTangentEquiv_right K D eL eR eO hIL hIR hIO y)).trans
    (monomialTraceForm_namedDiagramChartDerivationEquiv (D .right) eR hIR x.1.2 y.1.2)

private theorem pointTripleTangentEquiv_output
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x : pointTripleTangents) :
    pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .output =
      namedDiagramChartDerivationEquiv (D .output) eO hIO x.2 := rfl

private theorem pointTripleTrace_output
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x y : pointTripleTangents) :
    type_of% ((congrArg₂ (fun p q ↦ monomialTraceForm K (D .output) p q)
      (pointTripleTangentEquiv_output K D eL eR eO hIL hIR hIO x)
      (pointTripleTangentEquiv_output K D eL eR eO hIL hIR hIO y)).trans
      (monomialTraceForm_namedDiagramChartDerivationEquiv (D .output) eO hIO x.2 y.2)) :=
  (congrArg₂ (fun p q ↦ monomialTraceForm K (D .output) p q)
    (pointTripleTangentEquiv_output K D eL eR eO hIL hIR hIO x)
    (pointTripleTangentEquiv_output K D eL eR eO hIL hIR hIO y)).trans
    (monomialTraceForm_namedDiagramChartDerivationEquiv (D .output) eO hIO x.2 y.2)

theorem pointTripleTangentEquiv_preservesPairing
    (hIL : (pointOfHom eL).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom eR).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom eO).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x y : pointTripleTangents) :
    type_of% (eq_of_signed_components K
      (monomialTraceForm K (D .left) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .left) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y .left))
      (monomialTraceForm K (D .right) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .right) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y .right))
      (monomialTraceForm K (D .output) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .output) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y .output))
      (pointedChartTraceForm eL x.1.1 y.1.1) (pointedChartTraceForm eR x.1.2 y.1.2)
      (pointedChartTraceForm eO x.2 y.2)
      (familyTraceForm K D (roleTraceSign K) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y))
      (pointTriplePairing x y)
      (familyTraceForm_apply_roles K D (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y))
      (pointTriplePairing_apply K eL eR eO x y)
      (pointTripleTrace_left K D eL eR eO hIL hIR hIO x y)
      (pointTripleTrace_right K D eL eR eO hIL hIR hIO x y)
      (pointTripleTrace_output K D eL eR eO hIL hIR hIO x y)) :=
  eq_of_signed_components K
      (monomialTraceForm K (D .left) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .left) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y .left))
      (monomialTraceForm K (D .right) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .right) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y .right))
      (monomialTraceForm K (D .output) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x .output) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y .output))
      (pointedChartTraceForm eL x.1.1 y.1.1) (pointedChartTraceForm eR x.1.2 y.1.2)
      (pointedChartTraceForm eO x.2 y.2)
      (familyTraceForm K D (roleTraceSign K) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y))
      (pointTriplePairing x y)
      (familyTraceForm_apply_roles K D (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO x) (pointTripleTangentEquiv K D eL eR eO hIL hIR hIO y))
      (pointTriplePairing_apply K eL eR eO x y)
      (pointTripleTrace_left K D eL eR eO hIL hIR hIO x y)
      (pointTripleTrace_right K D eL eR eO hIL hIR hIO x y)
      (pointTripleTrace_output K D eL eR eO hIL hIR hIO x y)

end PointTriple

private theorem pairing_range_eq_zero {X Y : Type*}
    [AddCommMonoid X] [Module K X] [AddCommMonoid Y] [Module K Y]
    (L : X →ₗ[K] Y) (B : LinearMap.BilinForm K Y)
    (hL : LinearMap.range L ≤ B.orthogonal (LinearMap.range L)) (x y : X) :
    B (L x) (L y) = 0 :=
  (B.mem_orthogonal_iff.mp (hL ⟨y, rfl⟩)) (L x) ⟨x, rfl⟩

section Chart

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
variable {R : Type u} [CommRing R] [Algebra K R]
variable {L : FerrersIndex.{u} n} {M : FerrersIndex.{u} m} {N : FerrersIndex.{u} (n + m)}
variable (f : CoordinateRing K (ferrersWords L) →ₐ[K] R)
variable (g : CoordinateRing K (ferrersWords M) →ₐ[K] R)
variable (k : CoordinateRing K (ferrersWords N) →ₐ[K] R)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum

theorem ferrersIndex_card (j : ℕ) : Fintype.card (ULift.{u} (Fin j)) = j :=
  (Fintype.card_ulift (Fin j)).trans (Fintype.card_fin j)

private theorem pointTriplePairing_at_chart (e : R →ₐ[K] K)
    (x y : unionGraphChartAmbientTangent f g k e) :
    signedTriplePairing (pointedChartTraceForm (e.comp f)) (pointedChartTraceForm (e.comp g))
      (pointedChartTraceForm (e.comp k)) x y = unionGraphChartSignedPairing f g k e x y := rfl

private theorem pointTripleTangentEquiv_preservesPairing_at_chart
    (e : R →ₐ[K] K)
    (hIL : (pointOfHom (e.comp f)).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom (e.comp g)).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom (e.comp k)).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (x y : unionGraphChartAmbientTangent f g k e) :
    type_of% ((pointTripleTangentEquiv_preservesPairing K D (e.comp f) (e.comp g) (e.comp k)
      hIL hIR hIO x y).trans (pointTriplePairing_at_chart K f g k e x y)) :=
  (pointTripleTangentEquiv_preservesPairing K D (e.comp f) (e.comp g) (e.comp k)
    hIL hIR hIO x y).trans (pointTriplePairing_at_chart K f g k e x y)

private theorem chartPairing_onDirections_eq_zero
    [IsAlgClosed K] [Algebra.IsStandardSmooth K R]
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
    [IsOpenImmersion a]
    (ha : a ≫ (G).imageι =
      familyTriplePoint (S := K) hn hm hsum (chartAffineFamily f (ferrersIndex_card n))
        (chartAffineFamily g (ferrersIndex_card m)) (chartAffineFamily k (ferrersIndex_card (n + m))))
    (e : R →ₐ[K] K)
    [IsReduced R] (d d' : PointDerivation e) :
    type_of% (pairing_range_eq_zero K (unionGraphChartTangentMap f g k e)
      (unionGraphChartSignedPairing f g k e)
      (unionGraphChartTangentMap_range_le_orthogonal hn hm hsum f g k e a ha) d d') :=
  pairing_range_eq_zero K (unionGraphChartTangentMap f g k e)
      (unionGraphChartSignedPairing f g k e)
      (unionGraphChartTangentMap_range_le_orthogonal hn hm hsum f g k e a ha) d d'

theorem monomialPairing_onChartDirections_eq_zero
    [IsAlgClosed K] [Algebra.IsStandardSmooth K R]
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
    [IsOpenImmersion a]
    (ha : a ≫ (G).imageι =
      familyTriplePoint (S := K) hn hm hsum (chartAffineFamily f (ferrersIndex_card n))
        (chartAffineFamily g (ferrersIndex_card m)) (chartAffineFamily k (ferrersIndex_card (n + m))))
    (e : R →ₐ[K] K)
    (hIL : (pointOfHom (e.comp f)).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom (e.comp g)).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom (e.comp k)).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    [IsReduced R] (d d' : PointDerivation e) :
    type_of% ((pointTripleTangentEquiv_preservesPairing_at_chart K D f g k e hIL hIR hIO
      (unionGraphChartTangentMap f g k e d) (unionGraphChartTangentMap f g k e d')).trans
      (chartPairing_onDirections_eq_zero K hn hm f g k a ha e d d')) :=
  (pointTripleTangentEquiv_preservesPairing_at_chart K D f g k e hIL hIR hIO
      (unionGraphChartTangentMap f g k e d) (unionGraphChartTangentMap f g k e d')).trans
      (chartPairing_onDirections_eq_zero K hn hm f g k a ha e d d')

end Chart

end QtSelection.Geometry.Replication
