import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.Affine
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.UniversalProperty
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.Cover

/-!
# Restricting the nested Hilbert incidence to two Ferrers charts
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable (S : Type u) [CommRing S] {n m : ℕ} (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m)
  (hn : 0 < n) (hm : 0 < m)

local notation "P" => Spec (CommRingCat.of (PairRing S D E))

/-- The pair of Ferrers charts as an affine test scheme for the relative Hilbert product. -/
def nestedChartAmbientInclusion : P ⟶ nestedHilbertAmbient S n m := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m => exact chartPairInclusion S D E hn hm

instance nestedChartAmbientInclusion_isOpenImmersion :
    IsOpenImmersion (nestedChartAmbientInclusion S D E hn hm) := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      change IsOpenImmersion (chartPairInclusion S D E hn hm)
      exact (chartPairOpenCover S hn hm).map_prop (D, E)

theorem nestedHilbertFirstFamily_chartPair :
    nestedHilbertFirstFamily S n m (nestedChartAmbientInclusion S D E hn hm) =
      firstPairFamily S D E := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      apply familyOfAffineHilbertPoint_eq_of_classifying
      change familyToFerrers (S := S) hn (firstPairFamily S D E) =
        chartPairInclusion S D E hn hm ≫ pullback.fst _ _
      exact firstPairFamily_toFerrers S D E hn hm

theorem nestedHilbertSecondFamily_chartPair :
    nestedHilbertSecondFamily S n m (nestedChartAmbientInclusion S D E hn hm) =
      secondPairFamily S D E := by
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      apply familyOfAffineHilbertPoint_eq_of_classifying
      change familyToFerrers (S := S) hm (secondPairFamily S D E) =
        chartPairInclusion S D E hn hm ≫ pullback.snd _ _
      exact secondPairFamily_toFerrers S D E hn hm

private theorem chartLift_iff_globalLift {R : Type u} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ P) :
    (∃! g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (nestedChartRing S D E)),
      g ≫ nestedChartInclusion S D E = f) ↔
    (∃! g : Spec (CommRingCat.of R) ⟶ nestedHilbertScheme S n m,
      g ≫ nestedHilbertInclusion S n m = f ≫ nestedChartAmbientInclusion S D E hn hm) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have he := nestedChart_existsUnique_lift_iff S D E hn hm φ.hom
  change (∃! g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (nestedChartRing S D E)),
    g ≫ nestedChartInclusion S D E = Spec.map φ) ↔ _ at he
  let a := nestedChartAmbientInclusion S D E hn hm
  have h₁ := nestedHilbertFirstFamily_baseChange S n m a φ.hom
  have h₂ := nestedHilbertSecondFamily_baseChange S n m a φ.hom
  change nestedHilbertFirstFamily S n m (Spec.map φ ≫ a) = _ at h₁
  change nestedHilbertSecondFamily S n m (Spec.map φ ≫ a) = _ at h₂
  rw [he, nestedHilbert_existsUnique_affine_lift_iff, h₁, h₂]
  dsimp only [a]
  rw [nestedHilbertFirstFamily_chartPair, nestedHilbertSecondFamily_chartPair]

local notation "i" => nestedChartInclusion S D E
local notation "a" => nestedChartAmbientInclusion S D E hn hm
local notation "j" => nestedHilbertInclusion S n m

/-- The finite Ferrers equations give exactly the pullback of the global
nested Hilbert incidence, with its inclusion into the chart product. -/
theorem exists_nestedChartPullbackIso :
    ∃ e : Spec (CommRingCat.of (nestedChartRing S D E)) ≅ pullback a j,
      e.hom ≫ pullback.fst a j = i := by
  obtain ⟨g, hg, _⟩ := (chartLift_iff_globalLift S D E hn hm i).mp
    ⟨𝟙 _, Category.id_comp _, fun _ h ↦ (cancel_mono i).mp (h.trans (Category.id_comp _).symm)⟩
  let p := pullback.lift i g hg.symm
  let e := (pullback a j).isoSpec
  let f := e.inv ≫ pullback.fst a j
  let q := e.inv ≫ pullback.snd a j
  have hq : q ≫ j = f ≫ a := by
    dsimp only [q, f]
    rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨s, hs, _⟩ := (chartLift_iff_globalLift S D E hn hm f).mpr
    ⟨q, hq, fun _ h ↦ (cancel_mono j).mp (h.trans hq.symm)⟩
  let r := e.hom ≫ s
  have hp : p ≫ pullback.fst a j = i := pullback.lift_fst _ _ _
  have hr : r ≫ i = pullback.fst a j := by
    dsimp only [r]
    rw [Category.assoc, hs]
    exact e.hom_inv_id_assoc _
  refine ⟨⟨p, r, ?_, ?_⟩, hp⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, hr, hp, Category.id_comp]
  · apply (cancel_mono (pullback.fst a j)).mp
    rw [Category.assoc, hp, hr, Category.id_comp]

/-- The affine incidence chart maps to the global nested scheme as an open immersion. -/
def nestedChartToGlobal :
    Spec (CommRingCat.of (nestedChartRing S D E)) ⟶ nestedHilbertScheme S n m :=
  (exists_nestedChartPullbackIso S D E hn hm).choose.hom ≫ pullback.snd a j

instance nestedChartToGlobal_isOpenImmersion : IsOpenImmersion (nestedChartToGlobal S D E hn hm) := by
  unfold nestedChartToGlobal
  infer_instance

@[reassoc]
theorem nestedChartToGlobal_inclusion :
    nestedChartToGlobal S D E hn hm ≫ j = i ≫ a := by
  rw [nestedChartToGlobal, Category.assoc, ← pullback.condition, ← Category.assoc,
    (exists_nestedChartPullbackIso S D E hn hm).choose_spec]

end QtSelection.Geometry.MonomialChart.Atlas
