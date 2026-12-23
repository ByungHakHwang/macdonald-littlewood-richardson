import QtSelection.Geometry.Replication.GlobalUnion
import QtSelection.Geometry.Replication.NamedFamilyTangent
import QtSelection.Geometry.Replication.TangentSubspace

/-!
# Horizontal replication of actual graph tangent lifts

At the three monomial diagram families, a tuple of ideal tangent maps gives
a dual-number point of the ambient Hilbert product. If this point factors
through the actual union graph closure, its residue-zero pullback also does.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial TrivSqZeroExt

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent
open QuadraticChart (PlaneVar)

universe u


variable (k : Type u) [Field k] {N n m : ℕ}

/-- The three diagram lengths corresponding to the two input indices. -/
def GraphDiagramSizes (D : Role → YoungDiagram) (n m : ℕ) : Prop :=
  (D .left).card = n ∧ (D .right).card = m ∧ (D .output).card = n + m

theorem GraphDiagramSizes.stretch {D : Role → YoungDiagram} (h : GraphDiagramSizes D n m) (N : ℕ) :
    GraphDiagramSizes (fun i ↦ stretch N (D i)) (N * n) (N * m) := by
  refine ⟨(card_stretch N _).trans (congrArg (N * ·) h.1),
    (card_stretch N _).trans (congrArg (N * ·) h.2.1), ?_⟩
  exact (card_stretch N _).trans ((congrArg (N * ·) h.2.2).trans (Nat.mul_add N n m))

variable (D : Role → YoungDiagram) (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

/-- The ambient dual-number point associated to three ideal tangent maps. -/
def globalGraphTangentFamilyPoint (φ : DiagramTangentFamily k D) :
    Spec (CommRingCat.of (DualNumber k)) ⟶ unionGraphAmbient k hn hm (Nat.add_pos_left hn m) :=
  familyTripleToFerrers (S := k) hn hm
    (h.1 ▸ namedTangentAffineFamily k (D .left) (φ .left))
    (h.2.1 ▸ namedTangentAffineFamily k (D .right) (φ .right))
    (h.2.2 ▸ namedTangentAffineFamily k (D .output) (φ .output))

private theorem cast_namedHorizontalPullback_tangent (hN : 0 < N) (μ : YoungDiagram)
    (φ : diagramIdeal k μ →ₗ[Plane k] (Plane k ⧸ diagramIdeal k μ)) {a b : ℕ}
    (e : μ.card = a) (f : N * a = b) (g : (stretch N μ).card = b) :
    (f ▸ namedHorizontalPullback hN (e ▸ namedTangentAffineFamily k μ φ) :
        AffineFamily PlaneVar (DualNumber k) b) =
      (g ▸ namedTangentAffineFamily k (stretch N μ) (tangentPullback k μ hN φ) :
        AffineFamily PlaneVar (DualNumber k) b) := by
  have he := congrArg AffineFamily.ideal (namedHorizontalPullback_tangentAffineFamily k μ hN φ)
  apply AffineFamily.ext
  simp only [AffineFamily.cast_ideal, namedHorizontalPullback_ideal] at he ⊢
  exact he

/-- The derivative of horizontal replication on the actual ambient Hilbert product
is the residue-zero pullback on the three ideal tangent maps. -/
theorem globalGraphTangentFamilyPoint_horizontal (hN : 0 < N) (φ : DiagramTangentFamily k D) :
    globalGraphTangentFamilyPoint k D hn hm h φ ≫ horizontalUnionGraphAmbientMorphism k hN hn hm =
      globalGraphTangentFamilyPoint k (fun i ↦ stretch N (D i)) (Nat.mul_pos hN hn) (Nat.mul_pos hN hm)
        (h.stretch N) (tangentFamilyPullback k D hN φ) := by
  unfold globalGraphTangentFamilyPoint
  rw [horizontalUnionGraphAmbientMorphism_apply]
  have hLeft : namedHorizontalPullback hN (h.1 ▸ namedTangentAffineFamily k (D .left) (φ .left)) =
      (h.stretch N).1 ▸ namedTangentAffineFamily k (stretch N (D .left))
        (tangentPullback k (D .left) hN (φ .left)) :=
    cast_namedHorizontalPullback_tangent k hN (D .left) (φ .left) h.1 rfl (h.stretch N).1
  have hRight : namedHorizontalPullback hN (h.2.1 ▸ namedTangentAffineFamily k (D .right) (φ .right)) =
      (h.stretch N).2.1 ▸ namedTangentAffineFamily k (stretch N (D .right))
        (tangentPullback k (D .right) hN (φ .right)) :=
    cast_namedHorizontalPullback_tangent k hN (D .right) (φ .right) h.2.1 rfl (h.stretch N).2.1
  rw [hLeft, hRight, cast_namedHorizontalPullback_tangent k hN (D .output) (φ .output) h.2.2
    (Nat.mul_add N n m) (h.stretch N).2.2]
  simp only [tangentFamilyPullback, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- The ambient dual-number point lifts to the actual graph closure. -/
def GlobalGraphTangentLifts (φ : DiagramTangentFamily k D) : Prop :=
  ∃ p : Spec (CommRingCat.of (DualNumber k)) ⟶ globalUnionGraphClosure k hn hm (Nat.add_pos_left hn m),
    p ≫ (globalUnionGraphMap k hn hm (Nat.add_pos_left hn m)).imageι =
      globalGraphTangentFamilyPoint k D hn hm h φ

/-- Horizontal pullback preserves dual-number tangent membership in the
actual scheme-theoretic union graph closure. -/
theorem GlobalGraphTangentLifts.horizontal (hN : 0 < N) {φ : DiagramTangentFamily k D}
    (hp : GlobalGraphTangentLifts k D hn hm h φ) :
    GlobalGraphTangentLifts k (fun i ↦ stretch N (D i)) (Nat.mul_pos hN hn) (Nat.mul_pos hN hm)
      (h.stretch N) (tangentFamilyPullback k D hN φ) := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨p ≫ horizontalUnionGraphClosureMorphism k hN hn hm, ?_⟩
  rw [Category.assoc, horizontalUnionGraphClosureMorphism_imageι, ← Category.assoc, hp,
    globalGraphTangentFamilyPoint_horizontal]

end QtSelection.Geometry.Replication
