import QtSelection.Geometry.Replication.AffineFamilyGluing
import QtSelection.Geometry.Replication.NamedPlane

/-!
# Horizontal pullback on the plane Hilbert schemes

The horizontal power map extends family ideals along `(x, y) ↦ (x^N, y)`.
The natural operation on affine families defines a global Hilbert morphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas
open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S] {N n m : ℕ}

/-- Horizontal pullback, as a natural operation on affine plane families. -/
def horizontalPullbackNatTrans (hN : 0 < N) (e : N * n = m) :
    affineFamilyFunctor S n ⟶ affineFamilyFunctor S m := by
  subst m
  refine { app := fun _ ↦ ↾(namedHorizontalPullback hN), naturality := ?_ }
  intro A B f
  apply ConcreteCategory.hom_ext
  intro F
  exact (namedHorizontalPullback_baseChange hN f.hom.toRingHom F).symm

@[simp] theorem horizontalPullbackNatTrans_apply (hN : 0 < N) (e : N * n = m)
    (A : CommAlgCat.{u} S) (F : (affineFamilyFunctor S n).obj A) :
    (horizontalPullbackNatTrans S hN e).app A F =
      (e ▸ namedHorizontalPullback hN F : AffineFamily PlaneVar A m) := by
  cases e
  rfl

/-- The morphism on the positive-length Hilbert schemes given by horizontal pullback. -/
def horizontalFerrersMorphism (hN : 0 < N) (hn : 0 < n) (hm : 0 < m) (e : N * n = m) :
    ferrersScheme S hn ⟶ ferrersScheme S hm :=
  affineFamilyTransformFerrersMorphism hn hm (horizontalPullbackNatTrans S hN e)

end QtSelection.Geometry.Replication
