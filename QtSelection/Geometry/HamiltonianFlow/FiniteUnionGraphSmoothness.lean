import QtSelection.Geometry.HamiltonianFlow.HilbertUnionEmptySmoothness
import QtSelection.Geometry.HamiltonianFlow.SeparatedUnionGraphSmoothness

/-!
# Smoothness at the union of finitely many separated graph points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open QtSelection.Geometry.HamiltonianFlow

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u w

variable (K : Type u) [NontriviallyNormedField K] [Algebra ℚ K] {ι : Type w}

private abbrev graph (n m : ℕ) := (hilbertUnionGraphMap K n m).image
private abbrev inc (n m : ℕ) := (hilbertUnionGraphMap K n m).imageι
private abbrev base (n m : ℕ) := hilbertUnionGraphClosureToBase K n m
private abbrev proj (n m : ℕ) := tripleProjection (hilbertFactors K (unionGraphLengths n m))

private abbrev emptyFamilies : ∀ i, AffineFamily PlaneVar K (unionGraphLengths 0 0 i) :=
  unionGraphFamilies AffineFamily.empty AffineFamily.empty AffineFamily.empty

private theorem exists_emptyGraphPoint :
    ∃ (p : Spec (CommRingCat.of K) ⟶ graph K 0 0),
      p (default : PrimeSpectrum K) ∈ (base K 0 0).smoothLocus ∧
      ∀ i, p ≫ inc K 0 0 ≫ proj K 0 0 i =
        familyToHilbert K (emptyFamilies K i) := by
  let E : AffineFamily PlaneVar K 0 := AffineFamily.empty
  obtain ⟨a, ha⟩ := (hilbertUnionGraph_factor_iff K E E E).mpr
    ⟨Ideal.isCoprime_iff_sup_eq.mpr (sup_idem (a := (⊤ : Ideal _))), (inf_idem _).symm⟩
  refine ⟨a ≫ (hilbertUnionGraphMap K 0 0).toImage, ?_, ?_⟩
  · let : Smooth (base K 0 0) := smooth_hilbertUnionGraph_of_empty K 0 0 (Or.inl rfl)
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  · intro i
    rw [Category.assoc, Scheme.Hom.toImage_imageι_assoc, ← Category.assoc, ha,
      hilbertFamilyTriple_comp_projection]

set_option maxHeartbeats 1200000 in
/-- Smooth rational points of all the separate local graph closures can
be joined into a smooth rational point of the total graph closure, and its
three plane ideals are exactly the intersections of the given ideals. -/
theorem exists_smooth_hilbertUnionGraphClosure_of_finset_affine_points
    (s : Finset ι) (n m : ι → ℕ)
    (F : ∀ a i, AffineFamily PlaneVar K (unionGraphLengths (n a) (m a) i))
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ i j, IsCoprime (F a i).ideal (F b j).ideal)
    (hLocal : ∀ a ∈ s, ∃ p : Spec (CommRingCat.of K) ⟶ graph K (n a) (m a),
      p (default : PrimeSpectrum K) ∈ (base K (n a) (m a)).smoothLocus ∧
      ∀ i, p ≫ inc K (n a) (m a) ≫ proj K (n a) (m a) i = familyToHilbert K (F a i)) :
    ∃ (G : ∀ i, AffineFamily PlaneVar K (unionGraphLengths (s.sum n) (s.sum m) i))
      (p : Spec (CommRingCat.of K) ⟶ graph K (s.sum n) (s.sum m)),
      p (default : PrimeSpectrum K) ∈ (base K (s.sum n) (s.sum m)).smoothLocus ∧
      ∀ i, (G i).ideal = s.inf (fun a ↦ (F a i).ideal) ∧
        p ≫ inc K (s.sum n) (s.sum m) ≫ proj K (s.sum n) (s.sum m) i = familyToHilbert K (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.inf_empty]
    obtain ⟨p, hs, hp⟩ := exists_emptyGraphPoint K
    refine ⟨emptyFamilies K, p, hs, fun i ↦ ⟨?_, hp i⟩⟩
    fin_cases i <;> exact AffineFamily.ideal_eq_top_of_length_zero _
  | insert a s ha ih =>
    obtain ⟨G, q, hqSmooth, hq⟩ := ih
      (fun b hb c hcb hne ↦ hc b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hcb) hne)
      (fun b hb ↦ hLocal b (Finset.mem_insert_of_mem hb))
    obtain ⟨p, hpSmooth, hp⟩ := hLocal a (Finset.mem_insert_self a s)
    have hCoprime (i j : Fin 3) : IsCoprime (F a i).ideal (G j).ideal := by
      rw [(hq j).1, Finset.inf_eq_iInf]
      exact Ideal.isCoprime_biInf (fun b hb ↦ hc a (Finset.mem_insert_self a s)
        b (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb)) i j)
    obtain ⟨z, hzSmooth, hz⟩ := exists_smooth_hilbertUnionGraphClosure_of_separated_affine_points
      K p q hpSmooth hqSmooth (F a) G hp (fun i ↦ (hq i).2) hCoprime
    let goalAt (l r : ℕ) : Prop :=
      ∃ (H : ∀ i, AffineFamily PlaneVar K (unionGraphLengths l r i))
        (p : Spec (CommRingCat.of K) ⟶ graph K l r),
        p (default : PrimeSpectrum K) ∈ (base K l r).smoothLocus ∧
        ∀ i, (H i).ideal = (insert a s).inf (fun b ↦ (F b i).ideal) ∧
          p ≫ inc K l r ≫ proj K l r i = familyToHilbert K (H i)
    change goalAt ((insert a s).sum n) ((insert a s).sum m)
    -- Rewrite the sums in the spelling of the separated lemma; the `simp only`
    -- spelling cost a 29 s unification in the smoothness argument.
    rw [show (insert a s).sum n = n a + s.sum n from Finset.sum_insert ha,
      show (insert a s).sum m = m a + s.sum m from Finset.sum_insert ha]
    refine ⟨fun i ↦ unionGraphLengths_add (n a) (m a) (s.sum n) (s.sum m) i ▸
      (F a i).disjointUnion (G i) (hCoprime i i), z, hzSmooth, fun i ↦ ⟨?_, hz i⟩⟩
    rw [AffineFamily.cast_ideal]
    change (F a i).ideal ⊓ (G i).ideal = _
    rw [(hq i).1, Finset.inf_insert]

end QtSelection.Geometry.MonomialChart.Atlas
