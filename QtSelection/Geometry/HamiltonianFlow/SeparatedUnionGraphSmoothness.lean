import QtSelection.Geometry.HamiltonianFlow.EtaleSchemeRationalSmoothness
import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphClosure
import QtSelection.Geometry.HamiltonianFlow.SmoothnessProduct

/-!
# Smoothness at the union of two separated graph points
-/

noncomputable section

set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (K : Type u) [NontriviallyNormedField K] {n m n' m' : ℕ}

private abbrev graph (n m : ℕ) := (hilbertUnionGraphMap K n m).image
private abbrev inc (n m : ℕ) := (hilbertUnionGraphMap K n m).imageι
private abbrev base (n m : ℕ) := hilbertUnionGraphClosureToBase K n m
private abbrev proj (n m : ℕ) := tripleProjection (hilbertFactors K (unionGraphLengths n m))

private theorem smoothLocus_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

/-- A smooth rational point of `GG` that matches a point of `X` gives a smooth
point of `Gt` when the étale pullback along `M` is the open pullback along `V`. -/
private theorem exists_smooth_point_of_pullbackIso {X Q GG Gt P : Scheme.{u}}
    {V : X ⟶ Q} {W : GG ⟶ Q} {M : X ⟶ P} {g : Gt ⟶ P}
    (e : pullback M g ≅ pullback V W) (hIso : e.hom ≫ pullback.fst V W = pullback.fst M g)
    {s : GG ⟶ Spec (CommRingCat.of K)} {f : Gt ⟶ Spec (CommRingCat.of K)}
    {b : Q ⟶ Spec (CommRingCat.of K)} {b' : P ⟶ Spec (CommRingCat.of K)}
    (hs : W ≫ b = s) (hf : g ≫ b' = f) (hb : M ≫ b' = V ≫ b)
    [IsOpenImmersion V] [Etale M] [LocallyOfFinitePresentation s] [LocallyOfFinitePresentation f]
    {x : Spec (CommRingCat.of K) ⟶ X} {y : Spec (CommRingCat.of K) ⟶ GG}
    (hxy : x ≫ V = y ≫ W) (hy : y ≫ s = 𝟙 _)
    (hSmooth : y (default : PrimeSpectrum K) ∈ s.smoothLocus) :
    ∃ z : Spec (CommRingCat.of K) ⟶ Gt,
      z (default : PrimeSpectrum K) ∈ f.smoothLocus ∧ z ≫ g = x ≫ M := by
  let z := pullback.lift x y hxy ≫ e.inv
  have hfst : z ≫ pullback.fst M g = x := by
    rw [← hIso]
    simp [z]
  have hsnd : z ≫ e.hom ≫ pullback.snd V W = y := by simp [z]
  have hBase : (e.hom ≫ pullback.snd V W) ≫ s = pullback.snd M g ≫ f := by
    rw [← hs, ← hf, Category.assoc, ← pullback.condition_assoc, reassoc_of% hIso, ← hb,
      pullback.condition_assoc]
  have hz : z (default : PrimeSpectrum K) ∈ (pullback.snd M g ≫ f).smoothLocus := by
    rw [← smoothLocus_eq_of_eq hBase, ← Scheme.Hom.preimage_smoothLocus_eq]
    change (z ≫ e.hom ≫ pullback.snd V W) (default : PrimeSpectrum K) ∈ s.smoothLocus
    rwa [hsnd]
  have hzBase : z ≫ pullback.snd M g ≫ f = 𝟙 _ := by
    rw [← hBase, ← Category.assoc, hsnd, hy]
  exact ⟨z ≫ pullback.snd M g,
    mem_smoothLocus_of_etale_at_rational (pullback.snd M g) f z hzBase hz, by
      rw [Category.assoc, ← pullback.condition, reassoc_of% hfst]⟩

private theorem graph_point_over_base {n m : ℕ}
    (p : Spec (CommRingCat.of K) ⟶ graph K n m)
    (F : ∀ i, AffineFamily PlaneVar K (unionGraphLengths n m i))
    (hp : ∀ i, p ≫ inc K n m ≫ proj K n m i = familyToHilbert K (F i)) :
    p ≫ base K n m = 𝟙 _ := by
  calc
    _ = (p ≫ inc K n m ≫ proj K n m 0) ≫ hilbertToBase K (unionGraphLengths n m 0) := by
      simp only [Category.assoc]
      rw [show proj K n m 0 ≫ hilbertToBase K (unionGraphLengths n m 0) =
        hilbertTripleToBase K n m (n + m)
        from tripleProjection_toBase _ _]
    _ = _ := by
      rw [hp, familyToHilbert_over_base]
      simp [Spec.algebraMap]

/-- The coordinatewise union of two smooth rational graph points with
cross-block coprime families gives a smooth point of the total graph closure. -/
theorem exists_smooth_hilbertUnionGraphClosure_of_separated_affine_points
    (p : Spec (CommRingCat.of K) ⟶ graph K n m)
    (q : Spec (CommRingCat.of K) ⟶ graph K n' m')
    (hpSmooth : p (default : PrimeSpectrum K) ∈ (base K n m).smoothLocus)
    (hqSmooth : q (default : PrimeSpectrum K) ∈ (base K n' m').smoothLocus)
    (F : ∀ i, AffineFamily PlaneVar K (unionGraphLengths n m i))
    (G : ∀ i, AffineFamily PlaneVar K (unionGraphLengths n' m' i))
    (hp : ∀ i, p ≫ inc K n m ≫ proj K n m i = familyToHilbert K (F i))
    (hq : ∀ i, q ≫ inc K n' m' ≫ proj K n' m' i = familyToHilbert K (G i))
    (hc : ∀ i j, IsCoprime (F i).ideal (G j).ideal) :
    ∃ z : Spec (CommRingCat.of K) ⟶ graph K (n + n') (m + m'),
      z (default : PrimeSpectrum K) ∈ (base K (n + n') (m + m')).smoothLocus ∧
      ∀ i, z ≫ inc K (n + n') (m + m') ≫ proj K (n + n') (m + m') i =
        familyToHilbert K (unionGraphLengths_add n m n' m' i ▸ (F i).disjointUnion (G i) (hc i i)) := by
  let V := separatedHilbertToTwoTriples K (unionGraphLengths n m) (unionGraphLengths n' m')
  let W := hilbertUnionGraphClosureProductι K n m n' m'
  let M := separatedUnionGraphAmbient K n m n' m'
  let fL := base K n m
  let fR := base K n' m'
  obtain ⟨x, hxF, hxG⟩ := exists_separatedHilbert_point K F G hc
  have hpBase := graph_point_over_base K p F hp
  have hqBase := graph_point_over_base K q G hq
  let y := pullback.lift p q (hpBase.trans hqBase.symm)
  have hPair : x ≫ V = y ≫ W := by
    apply pullback.hom_ext
    · apply tripleProduct_hom_ext
      intro i
      simp only [Category.assoc]
      refine (hxF i).trans ((hp i).symm.trans ?_)
      simp [y, W, Category.assoc, inc, proj]
    · apply tripleProduct_hom_ext
      intro i
      simp only [Category.assoc]
      refine (hxG i).trans ((hq i).symm.trans ?_)
      simp [y, W, Category.assoc, inc, proj]
  let s := pullback.snd fL fR ≫ fR
  let t := pullback.snd (hilbertTripleToBase K n m (n + m))
    (hilbertTripleToBase K n' m' (n' + m')) ≫ hilbertTripleToBase K n' m' (n' + m')
  have hLeft : W ≫ t = s := by
    simp [t, s, fL, fR, base, W, Category.assoc]
  have hMBase :
      M ≫ hilbertTripleToBase K (n + n') (m + m') ((n + n') + (m + m')) = V ≫ t := by
    change separatedUnionGraphAmbient K n m n' m' ≫ _ =
      separatedHilbertToTwoTriples K (unionGraphLengths n m) (unionGraphLengths n' m') ≫ t
    simp only [separatedUnionGraphAmbient, Category.assoc, mergeLengthCast, tripleMap_toBase]
    rw [← tripleProjection_toBase (hilbertFactors K (fun i ↦
      unionGraphLengths n m i + unionGraphLengths n' m' i)) 0,
      separatedHilbertUnion_projection_assoc]
    rw [hilbertDisjointUnion_over_base]
    have hProj := separatedHilbertToTwoTriples_fst_assoc K (unionGraphLengths n m)
      (unionGraphLengths n' m') 0 (hilbertToBase K (unionGraphLengths n m 0))
    refine hProj.symm.trans ?_
    rw [tripleProjection_toBase, pullback.condition]
  let : IsOpenImmersion V := IsOpenImmersion.comp (separatedHilbertTriplesOpen K
    (unionGraphLengths n m) (unionGraphLengths n' m')).ι _
  let : Etale M := etale_separatedUnionGraphAmbient K n m n' m'
  have hSmooth : y (default : PrimeSpectrum K) ∈ s.smoothLocus := by
    apply mem_smoothLocus_pullback_of_factors fL fR
    · change (y ≫ pullback.fst _ _) (default : PrimeSpectrum K) ∈ _
      rwa [show y ≫ pullback.fst fL fR = p from pullback.lift_fst _ _ _]
    · change (y ≫ pullback.snd _ _) (default : PrimeSpectrum K) ∈ _
      rwa [show y ≫ pullback.snd fL fR = q from pullback.lift_snd _ _ _]
  have hy : y ≫ s = 𝟙 _ := (pullback.lift_snd_assoc _ _ _ _).trans hqBase
  refine (exists_smooth_point_of_pullbackIso K (V := V) (W := W) (M := M)
    (g := inc K (n + n') (m + m')) (f := base K (n + n') (m + m'))
    (separatedUnionGraphClosureIso K n m n' m') (separatedUnionGraphClosureIso_hom_fst K n m n' m')
    hLeft rfl hMBase hPair hy hSmooth).imp fun z hz ↦ ⟨hz.1, fun i ↦ ?_⟩
  rw [← Category.assoc z, hz.2]
  have hMerged := separatedHilbertUnion_on_affine K F G x i (hxF i) (hxG i) (hc i i)
  calc
    _ = (x ≫ separatedHilbertUnion K (unionGraphLengths n m) (unionGraphLengths n' m') ≫
        tripleProjection (hilbertFactors K (fun j ↦
          unionGraphLengths n m j + unionGraphLengths n' m' j)) i) ≫
          eqToHom (congrArg (hilbertScheme K) (unionGraphLengths_add n m n' m' i)) := by
      simp only [M, separatedUnionGraphAmbient, mergeLengthCast, Category.assoc, proj,
        tripleMap_comp_projection]
    _ = _ := (congrArg (· ≫ _) hMerged).trans
      (familyToHilbert_cast K (unionGraphLengths_add n m n' m' i)
        ((F i).disjointUnion (G i) (hc i i)))

end QtSelection.Geometry.MonomialChart.Atlas
