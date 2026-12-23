import QtSelection.Algebra.FiniteTypeRationalPoint
import QtSelection.Algebra.StandardSmoothTangentRank
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.SmoothDisjointChart
import QtSelection.Geometry.MonomialTangent.TraceBridge.TensorPointDerivation
import QtSelection.Geometry.OpenAffineTangent

/-!
# Dimension of a smooth affine chart of the union graph closure

A nonempty smooth affine chart meets the original disjoint graph, where its
dimension can be computed on a product of the two input Hilbert charts.
The free cotangent module has constant rank throughout the chart.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable TraceBridge

universe u

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m} {F : FerrersIndex.{u} (n + m)}

private theorem finrank_kaehler_eq_tensorChart_of_common_open {T I J : Type u}
    [CommRing T] [Algebra K T] [Nontrivial T] [Algebra.FiniteType K T]
    [IsAlgClosed K] [Algebra.IsStandardSmooth K R]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {w : I → ℕ × ℕ} {v : J → ℕ × ℕ}
    (b : R →ₐ[K] T) (p : (CoordinateRing K w ⊗[K] CoordinateRing K v) →ₐ[K] T)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := R) (S := T) b.toRingHom))]
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (R := CoordinateRing K w ⊗[K] CoordinateRing K v) (S := T) p.toRingHom))] :
    Module.finrank R (KaehlerDifferential K R) = 2 * (Fintype.card I + Fintype.card J) := by
  obtain ⟨e⟩ := nonempty_algHom_of_finiteType_of_isAlgClosed K T
  have hR := finrank_pointedDerivations_eq_finrank_kaehlerDifferential_of_isStandardSmooth (e.comp b)
  have hT := finrank_pointedDerivation_eq_of_specOpen b e
  have hP := finrank_pointedDerivation_eq_of_specOpen
    (R := CoordinateRing K w ⊗[K] CoordinateRing K v) (T := T) p e
  have hPair := finrank_tensorChartPointDerivation (E := w) (F := v) (e.comp p)
  exact hR.symm.trans (hT.symm.trans (hP.trans hPair))

/-- The cotangent rank of a standard smooth affine chart of the closure over
an algebraically closed field equals twice the total degree. -/
theorem finrank_kaehlerDifferential_unionGraphClosure_chart [IsAlgClosed K]
    [Algebra.IsStandardSmooth K R] [Nontrivial R]
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm h) [IsOpenImmersion a]
    (f : CoordinateRing K (ferrersWords D) →ₐ[K] R)
    (g : CoordinateRing K (ferrersWords E) →ₐ[K] R)
    (k : CoordinateRing K (ferrersWords F) →ₐ[K] R)
    (ha : a ≫ (globalUnionGraphMap K hn hm h).imageι =
      familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp))) :
    Module.finrank R (KaehlerDifferential K R) = 2 * (n + m) := by
  obtain ⟨T, A, b, hT, hStd, hb, hPair⟩ := exists_affineOpen_into_disjoint_pair hn hm h a f g k ha
  let : Algebra K T := A
  let : Nontrivial T := hT
  let : Algebra.IsStandardSmooth K T := hStd
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := R) (S := T) b.toRingHom)) := hb
  let p := b.comp (Algebra.TensorProduct.productMap f g)
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := PairRing K D E) (S := T)
    p.toRingHom)) := hPair
  have hRank := finrank_kaehler_eq_tensorChart_of_common_open
    (w := ferrersWords D) (v := ferrersWords E) b p
  simpa only [Fintype.card_ulift, Fintype.card_fin] using hRank

end QtSelection.Geometry.MonomialChart.Atlas
