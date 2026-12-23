import QtSelection.Geometry.AffineUnionGraph
import QtSelection.Geometry.GraphClosure
import QtSelection.Geometry.MonomialChart.Atlas.ChartPoint
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.FiniteStability

/-!
# The union graph over an affine product of Ferrers charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}
  (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)

/-- The coordinate ring of the product of two affine Ferrers charts. -/
abbrev PairRing : Type u :=
  CoordinateRing S (ferrersWords D) ⊗[S] CoordinateRing S (ferrersWords E)

private abbrev firstPairAlgHom : CoordinateRing S (ferrersWords D) →ₐ[S] PairRing S D E :=
  Algebra.TensorProduct.includeLeft (R := S)

private abbrev secondPairAlgHom : CoordinateRing S (ferrersWords E) →ₐ[S] PairRing S D E :=
  Algebra.TensorProduct.includeRight (R := S)

/-- The first universal family on the product of two charts. -/
def firstPairFamily : AffineFamily QuadraticChart.PlaneVar (PairRing S D E) n :=
  chartAffineFamily (firstPairAlgHom S D E) (by simp)

/-- The second universal family on the product of two charts. -/
def secondPairFamily : AffineFamily QuadraticChart.PlaneVar (PairRing S D E) m :=
  chartAffineFamily (secondPairAlgHom S D E) (by simp)

/-- The disjoint locus on the product of the two input charts. -/
abbrev chartPairDisjoint : (Spec (CommRingCat.of (PairRing S D E))).Opens :=
  (firstPairFamily S D E).disjointOpen (secondPairFamily S D E)

/-- The scheme containing the graph over this fixed pair of input charts. -/
abbrev chartPairGraphAmbient (h : 0 < n + m) : Scheme.{u} :=
  pullback (Spec.map (CommRingCat.ofHom (algebraMap S (PairRing S D E)))) (ferrersToBase S h)

/-- The embedded disjoint-union graph over the product of two charts. -/
abbrev chartPairUnionGraph (h : 0 < n + m) :
    (chartPairDisjoint S D E : Scheme) ⟶ chartPairGraphAmbient S D E h :=
  (firstPairFamily S D E).unionGraphMap (secondPairFamily S D E) h

/-- The scheme-theoretic closure of the disjoint-union graph over the chart pair. -/
abbrev chartPairUnionClosure (h : 0 < n + m) : Scheme.{u} :=
  (chartPairUnionGraph S D E h).image

private instance [IsNoetherianRing S] : IsNoetherianRing (PairRing S D E) := by
  let : Algebra.FiniteType S (PairRing S D E) :=
    Algebra.FiniteType.trans (S := CoordinateRing S (ferrersWords D)) inferInstance inferInstance
  exact Algebra.FiniteType.isNoetherianRing S (PairRing S D E)

private instance [IsNoetherianRing S] (h : 0 < n + m) :
    QuasiCompact (chartPairUnionGraph S D E h) := by
  let : NoetherianSpace (chartPairDisjoint S D E : Scheme) :=
    noetherianSpace_iff_isCompact.mpr (fun _ ↦
      (chartPairDisjoint S D E).ι.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
        (NoetherianSpace.isCompact _))
  infer_instance

/-- The prescribed chart product maps to the product of the two Ferrers schemes. -/
def chartPairInclusion (hn : 0 < n) (hm : 0 < m) :
    Spec (CommRingCat.of (PairRing S D E)) ⟶ pullback (ferrersToBase S hn) (ferrersToBase S hm) :=
  (pullbackSpecIso S (CoordinateRing S (ferrersWords D))
    (CoordinateRing S (ferrersWords E))).inv ≫
    pullback.map
      (Spec.map (CommRingCat.ofHom (algebraMap S (CoordinateRing S (ferrersWords D)))))
      (Spec.map (CommRingCat.ofHom (algebraMap S (CoordinateRing S (ferrersWords E)))))
      (ferrersToBase S hn) (ferrersToBase S hm)
      (ferrersChartInclusion S hn D) (ferrersChartInclusion S hm E) (𝟙 _)
      (by rw [Category.comp_id, chartInGlued_comp_gluedToBase]; rfl)
      (by rw [Category.comp_id, chartInGlued_comp_gluedToBase]; rfl)

@[reassoc]
theorem chartPairInclusion_fst (hn : 0 < n) (hm : 0 < m) :
    chartPairInclusion S D E hn hm ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := S))) ≫
        ferrersChartInclusion S hn D := by
  rw [chartPairInclusion, Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]

@[reassoc]
theorem chartPairInclusion_snd (hn : 0 < n) (hm : 0 < m) :
    chartPairInclusion S D E hn hm ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := S)).toRingHom) ≫
        ferrersChartInclusion S hm E := by
  rw [chartPairInclusion, Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

/-- The first chart projection classifies the first universal family on the pair. -/
theorem firstPairFamily_toFerrers (hn : 0 < n) (hm : 0 < m) :
    familyToFerrers hn (firstPairFamily S D E) =
      chartPairInclusion S D E hn hm ≫ pullback.fst _ _ := by
  unfold firstPairFamily
  rw [chartAffineFamily_toFerrers (S := S) (R := PairRing S D E) hn D,
    chartPairInclusion_fst]
  rfl

/-- The second chart projection classifies the second universal family on the pair. -/
theorem secondPairFamily_toFerrers (hn : 0 < n) (hm : 0 < m) :
    familyToFerrers hm (secondPairFamily S D E) =
      chartPairInclusion S D E hn hm ≫ pullback.snd _ _ := by
  unfold secondPairFamily
  rw [chartAffineFamily_toFerrers (S := S) (R := PairRing S D E) hm E,
    chartPairInclusion_snd]

@[reassoc]
theorem chartPairInclusion_over_base (hn : 0 < n) (hm : 0 < m) :
    chartPairInclusion S D E hn hm ≫ pullback.fst _ _ ≫ ferrersToBase S hn =
      Spec.map (CommRingCat.ofHom (algebraMap S (PairRing S D E))) := by
  rw [← Category.assoc, ← firstPairFamily_toFerrers, familyToFerrers_over_base]

end QtSelection.Geometry.MonomialChart.Atlas
