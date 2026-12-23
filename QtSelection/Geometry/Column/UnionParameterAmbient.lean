import QtSelection.Geometry.Column.UnionParameters
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineFamilies

/-!
# The actual ambient product over three column charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart MonomialChart.Atlas MonomialChart.Representable QuadraticChart

universe u

variable (S : Type u) [CommRing S] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

private abbrev columnAt (_ : Type u) (n : ℕ) : FerrersIndex.{u} n := curvilinearColumnIndex n

local notation "D" => columnAt S n
local notation "E" => columnAt S m
local notation "F" => columnAt S (n + m)
local notation "Pair" => PairRing S D E
local notation "Out" => CoordinateRing S (ferrersWords F)
local notation "Triple" => CurvilinearTripleRing S n m

/-- The tensor product of the three actual column chart rings gives an
open of the union graph ambient. -/
def curvilinearTripleToAmbient :
    Spec (CommRingCat.of Triple) ⟶ unionGraphAmbient S hn hm h :=
  (pullbackSpecIso S Pair Out).inv ≫
    pullback.map (Spec.algebraMap S Pair) (Spec.algebraMap S Out)
      (inputPairToBase S hn hm) (ferrersToBase S h)
      (chartPairInclusion S D E hn hm) (ferrersChartInclusion S h F) (𝟙 _)
      (by rw [Category.comp_id, chartPairInclusion_over_base])
      (by rw [Category.comp_id, chartInGlued_comp_gluedToBase]; rfl)

instance : IsOpenImmersion (curvilinearTripleToAmbient S hn hm h) := by
  let : IsOpenImmersion (chartPairInclusion S D E hn hm) :=
    (chartPairOpenCover S hn hm).map_prop (D, E)
  unfold curvilinearTripleToAmbient
  infer_instance

@[reassoc]
theorem curvilinearTripleToAmbient_fst :
    curvilinearTripleToAmbient S hn hm h ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := S)
        (A := Pair) (B := Out))) ≫
        chartPairInclusion S D E hn hm := by
  rw [curvilinearTripleToAmbient, Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]

@[reassoc]
theorem curvilinearTripleToAmbient_snd :
    curvilinearTripleToAmbient S hn hm h ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := S)
        (A := Pair) (B := Out)).toRingHom) ≫
        ferrersChartInclusion S h F := by
  rw [curvilinearTripleToAmbient, Category.assoc, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

private theorem productMap_spec_fst {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra S A] [Algebra S B] [Algebra S C] (f : A →ₐ[S] C) (g : B →ₐ[S] C) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap f g).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := S))) =
      Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a))
  exact RingHom.ext (Algebra.TensorProduct.productMap_left_apply f g)

private theorem productMap_spec_snd {A B C : Type u} [CommRing A] [CommRing B]
    [CommRing C] [Algebra S A] [Algebra S B] [Algebra S C] (f : A →ₐ[S] C) (g : B →ₐ[S] C) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap f g).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := S)).toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a))
  exact RingHom.ext (Algebra.TensorProduct.productMap_right_apply f g)

/-- The three chart points and their plane quotient families give the same
point of the graph ambient. -/
theorem curvilinearColumnChartTriple_toAmbient {R : Type u} [CommRing R] [Algebra S R]
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
    (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
    (k : CoordinateRing S (ferrersWords F) →ₐ[S] R) :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.productMap
        (Algebra.TensorProduct.productMap f g) k).toRingHom) ≫ curvilinearTripleToAmbient S hn hm h =
      familyTriplePoint (S := S) hn hm h
        (chartAffineFamily f (by simp)) (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)) := by
  let p := Algebra.TensorProduct.productMap f g
  have hl := productMap_spec_fst S (A := Pair) (B := Out) p k
  have hr := productMap_spec_snd S (A := Pair) (B := Out) p k
  apply pullback.hom_ext
  · rw [Category.assoc, curvilinearTripleToAmbient_fst, ← Category.assoc, familyTriplePoint_fst]
    rw [hl]
    apply pullback.hom_ext
    · rw [Category.assoc, chartPairInclusion_fst, ← Category.assoc, productMap_spec_fst,
        familyInputPair_fst, chartAffineFamily_toFerrers]
    · rw [Category.assoc, chartPairInclusion_snd, ← Category.assoc, productMap_spec_snd,
        familyInputPair_snd, chartAffineFamily_toFerrers]
  · rw [Category.assoc, curvilinearTripleToAmbient_snd, ← Category.assoc, familyTriplePoint_snd,
      hr, chartAffineFamily_toFerrers]

/-- The ambient image of the parameter space classifies the three prescribed
actual affine plane families. -/
theorem curvilinearUnionParameterImmersion_toAmbient :
    curvilinearUnionParameterImmersion S hn hm h ≫ curvilinearTripleToAmbient S hn hm h =
      familyTriplePoint (S := S) hn hm h
        (chartAffineFamily (curvilinearUnionFirstPoint S (m := m) hn) (by simp))
        (chartAffineFamily (curvilinearUnionSecondPoint S (n := n) hm) (by simp))
        (chartAffineFamily (curvilinearUnionOutputPoint S h) (by simp)) :=
  curvilinearColumnChartTriple_toAmbient S hn hm h _ _ _

end QtSelection.Geometry.Column
