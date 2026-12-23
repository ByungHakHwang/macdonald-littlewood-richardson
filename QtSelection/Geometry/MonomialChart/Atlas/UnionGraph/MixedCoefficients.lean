import QtSelection.Geometry.MixedDual
import QtSelection.Geometry.AffineFamily.CoordinateChange.Scheme

/-!
# Mixed coefficients of affine points of the union graph

A graph point over two square-zero parameters with constant outer reduction
descends along the coefficient subalgebra that contains the mixed coefficient.
Projecting that coefficient gives another point of the same closed graph.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace QtSelection.Geometry.MonomialChart.Atlas

open Replication MixedDual
open QuadraticChart (PlaneVar)

universe u


variable {K : Type u} [Field K] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)

local notation "hsum" => Nat.add_pos_left hn m

private abbrev ambientToBase :
    unionGraphAmbient K hn hm hsum ⟶ Spec (CommRingCat.of K) :=
  pullback.fst _ _ ≫ inputPairToBase K hn hm

private theorem familyTripleToFerrers_over_base {A : Type u} [CommRing A] [Algebra K A]
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m) (H : AffineFamily PlaneVar A (n + m)) :
    familyTripleToFerrers (S := K) hn hm F G H ≫ ambientToBase (K := K) hn hm = Spec.algebraMap K A := by
  simp only [ambientToBase, inputPairToBase, familyTripleToFerrers_fst_assoc,
    familyPairToFerrers_fst_assoc, familyToFerrers_over_base]

/-- Scalar extension on an affine base pulls back the ambient point of the three families. -/
theorem familyTripleToFerrers_comp_baseChange {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (a : A →ₐ[K] B)
    (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m) (H : AffineFamily PlaneVar A (n + m)) :
    Spec.map (CommRingCat.ofHom a.toRingHom) ≫ familyTripleToFerrers (S := K) hn hm F G H =
      familyTripleToFerrers (S := K) hn hm
        (F.baseChange a.toRingHom) (G.baseChange a.toRingHom) (H.baseChange a.toRingHom) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, familyTripleToFerrers_fst, familyPairToFerrers_fst,
        familyToFerrers_natural]
    · simp only [Category.assoc, familyTripleToFerrers_fst, familyPairToFerrers_snd,
        familyToFerrers_natural]
  · simp only [Category.assoc, familyTripleToFerrers_snd, familyToFerrers_natural]

/-- A graph factorization of an affine triple remains a factorization after base change. -/
theorem FactorsThroughUnionGraph.baseChange_algHom {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (a : A →ₐ[K] B)
    {F : AffineFamily PlaneVar A n} {G : AffineFamily PlaneVar A m}
    {H : AffineFamily PlaneVar A (n + m)} (hf : FactorsThroughUnionGraph (S := K) hn hm F G H) :
    FactorsThroughUnionGraph (S := K) hn hm
      (F.baseChange a.toRingHom) (G.baseChange a.toRingHom) (H.baseChange a.toRingHom) := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨Spec.map (CommRingCat.ofHom a.toRingHom) ≫ p, ?_⟩
  rw [Category.assoc, hp, familyTripleToFerrers_comp_baseChange]

/-- The three families of a triple point are determined by the point. -/
theorem familyTripleToFerrers_components_eq {A : Type u} [CommRing A] [Algebra K A]
    {F F' : AffineFamily PlaneVar A n} {G G' : AffineFamily PlaneVar A m}
    {H H' : AffineFamily PlaneVar A (n + m)}
    (h : familyTripleToFerrers (S := K) hn hm F G H = familyTripleToFerrers (S := K) hn hm F' G' H') :
    F = F' ∧ G = G' ∧ H = H' := by
  refine ⟨familyToFerrers_injective (S := K) hn ?_, familyToFerrers_injective (S := K) hm ?_,
    familyToFerrers_injective (S := K) hsum ?_⟩
  · simpa only [familyTripleToFerrers_fst_assoc, familyPairToFerrers_fst] using
      congrArg (fun f ↦ f ≫ pullback.fst _ _ ≫ pullback.fst _ _) h
  · simpa only [familyTripleToFerrers_fst_assoc, familyPairToFerrers_snd] using
      congrArg (fun f ↦ f ≫ pullback.fst _ _ ≫ pullback.snd _ _) h
  · simpa only [familyTripleToFerrers_snd] using congrArg (fun f ↦ f ≫ pullback.snd _ _) h

private theorem exists_familyTripleToFerrers_eq {A : Type u} [CommRing A] [Algebra K A]
    (j : Spec (CommRingCat.of A) ⟶ unionGraphAmbient K hn hm hsum)
    (hj : j ≫ ambientToBase (K := K) hn hm = Spec.algebraMap K A) :
    ∃ (F : AffineFamily PlaneVar A n) (G : AffineFamily PlaneVar A m)
      (H : AffineFamily PlaneVar A (n + m)), familyTripleToFerrers (S := K) hn hm F G H = j := by
  let p := j ≫ pullback.fst _ _
  have hp₁ : (p ≫ pullback.fst _ _) ≫ ferrersToBase K hn = Spec.algebraMap K A := by
    simpa only [p, ambientToBase, inputPairToBase, Category.assoc] using hj
  have hp₂ : (p ≫ pullback.snd _ _) ≫ ferrersToBase K hm = Spec.algebraMap K A := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hp₁]
  have hp₃ : (j ≫ pullback.snd _ _) ≫ ferrersToBase K hsum = Spec.algebraMap K A := by
    rw [Category.assoc, ← pullback.condition]
    exact hj
  obtain ⟨F, hf⟩ := exists_familyToFerrers_eq hn _ hp₁
  obtain ⟨G, hg⟩ := exists_familyToFerrers_eq hm _ hp₂
  obtain ⟨H, hh⟩ := exists_familyToFerrers_eq hsum _ hp₃
  refine ⟨F, G, H, pullback.hom_ext ?_ ?_⟩
  · rw [familyTripleToFerrers_fst]
    apply pullback.hom_ext
    · rw [familyPairToFerrers_fst, hf]
    · rw [familyPairToFerrers_snd, hg]
  · rw [familyTripleToFerrers_snd, hh]

/-- The mixed coefficient subalgebra embeds into the double dual ring. -/
abbrev mixedScalarInclusion (K : Type u) [CommRing K] :
    constantOuterReduction K →+* DoubleDual K :=
  (constantOuterReduction K).val.toRingHom

private theorem spec_map_comp_ring {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

set_option backward.isDefEq.respectTransparency true in
private theorem mixedGraphFamilies_of_chart {C : Type u} [CommRing C] [Algebra K C]
    (j : Spec (CommRingCat.of C) ⟶ unionGraphAmbient K hn hm hsum)
    (F₁ : AffineFamily PlaneVar C n) (G₁ : AffineFamily PlaneVar C m)
    (H₁ : AffineFamily PlaneVar C (n + m))
    (hChart : familyTripleToFerrers (S := K) hn hm F₁ G₁ H₁ = j)
    (f : C →ₐ[K] DoubleDual K) (hz : ∀ c, (f c).fst.snd = 0)
    (F : AffineFamily PlaneVar (DoubleDual K) n) (G : AffineFamily PlaneVar (DoubleDual K) m)
    (H : AffineFamily PlaneVar (DoubleDual K) (n + m))
    (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ j =
      familyTripleToFerrers (S := K) hn hm F G H)
    (hGph : FactorsThroughUnionGraph (S := K) hn hm F G H) :
    ∃ (F' : AffineFamily PlaneVar (constantOuterReduction K) n)
      (G' : AffineFamily PlaneVar (constantOuterReduction K) m)
      (H' : AffineFamily PlaneVar (constantOuterReduction K) (n + m)),
      F'.baseChange (mixedScalarInclusion K) = F ∧ G'.baseChange (mixedScalarInclusion K) = G ∧
        H'.baseChange (mixedScalarInclusion K) = H ∧ FactorsThroughUnionGraph (S := K) hn hm
          (F'.baseChange (projectAlgHom K).toRingHom) (G'.baseChange (projectAlgHom K).toRingHom) (H'.baseChange (projectAlgHom K).toRingHom) := by
  let fm : C →ₐ[K] constantOuterReduction K := f.codRestrict (constantOuterReduction K) hz
  let fmixed := (projectAlgHom K).comp fm
  let inc : constantOuterReduction K →ₐ[K] DoubleDual K := (constantOuterReduction K).val
  have hfm : inc.toRingHom.comp fm.toRingHom = f.toRingHom := rfl
  have hMixedMap : fmixed.toRingHom = extract f.toRingHom hz := rfl
  let F' := F₁.baseChange (S := constantOuterReduction K) fm.toRingHom
  let G' := G₁.baseChange (S := constantOuterReduction K) fm.toRingHom
  let H' := H₁.baseChange (S := constantOuterReduction K) fm.toRingHom
  have hmodel0 := familyTripleToFerrers_comp_baseChange (A := C)
    (B := ↥(constantOuterReduction K)) hn hm fm F₁ G₁ H₁
  have hmodel : familyTripleToFerrers (S := K) hn hm F' G' H' =
      Spec.map (CommRingCat.ofHom fm.toRingHom) ≫ j := by
    rw [← hmodel0, hChart]
  have hCoeffs : familyTripleToFerrers (S := K) hn hm
      (F'.baseChange inc.toRingHom) (G'.baseChange inc.toRingHom)
      (H'.baseChange inc.toRingHom) = familyTripleToFerrers (S := K) hn hm F G H := by
    rw [← familyTripleToFerrers_comp_baseChange (A := ↥(constantOuterReduction K)) (B := DoubleDual K) hn hm inc, hmodel, ← Category.assoc,
      ← spec_map_comp_ring (A := C) (B := ↥(constantOuterReduction K)) (C := DoubleDual K) fm.toRingHom inc.toRingHom, hfm]
    exact hf
  obtain ⟨hF, hG, hH⟩ := familyTripleToFerrers_components_eq (A := DoubleDual K) hn hm hCoeffs
  obtain ⟨p, hp⟩ := hGph
  let i := (globalUnionGraphMap K hn hm hsum).imageι
  obtain ⟨q, hq⟩ := exists_extractSpecPoint_factor_in_chart i j f.toRingHom hz p (hp.trans hf.symm)
  refine ⟨F', G', H', hF, hG, hH, ⟨q, ?_⟩⟩
  have hProject := familyTripleToFerrers_comp_baseChange (A := ↥(constantOuterReduction K))
    (B := DualNumber K) hn hm (projectAlgHom K) F' G' H'
  rw [hq, ← hMixedMap, ← hProject, hmodel, ← Category.assoc,
    ← spec_map_comp_ring (A := C) (B := ↥(constantOuterReduction K)) (C := DualNumber K)
      fm.toRingHom (projectAlgHom K).toRingHom]
  exact congrArg (fun g : C →+* DualNumber K ↦
    Spec.map (CommRingCat.ofHom (R := C) (S := DualNumber K) g) ≫ j)
    (show fmixed.toRingHom = (projectAlgHom K).toRingHom.comp fm.toRingHom from rfl)

/-- A mixed graph triple with constant outer reduction comes from the mixed coefficient
subalgebra, and its projection to the mixed coefficient is still a graph triple. -/
theorem exists_mixedGraphFamilies
    (F : AffineFamily PlaneVar (DoubleDual K) n) (G : AffineFamily PlaneVar (DoubleDual K) m)
    (H : AffineFamily PlaneVar (DoubleDual K) (n + m))
    (F₀ : AffineFamily PlaneVar K n) (G₀ : AffineFamily PlaneVar K m)
    (H₀ : AffineFamily PlaneVar K (n + m))
    (hOuter : Spec.map (CommRingCat.ofHom (R := DoubleDual K) (S := DualNumber K) (outerResidue K)) ≫
        familyTripleToFerrers (S := K) hn hm F G H =
      Spec.map (CommRingCat.ofHom (R := K) (S := DualNumber K) (inlHom K K)) ≫
        familyTripleToFerrers (S := K) hn hm F₀ G₀ H₀)
    (hGph : FactorsThroughUnionGraph (S := K) hn hm F G H) :
    ∃ (F' : AffineFamily PlaneVar (constantOuterReduction K) n)
      (G' : AffineFamily PlaneVar (constantOuterReduction K) m)
      (H' : AffineFamily PlaneVar (constantOuterReduction K) (n + m)),
      F'.baseChange (mixedScalarInclusion K) = F ∧ G'.baseChange (mixedScalarInclusion K) = G ∧
        H'.baseChange (mixedScalarInclusion K) = H ∧ FactorsThroughUnionGraph (S := K) hn hm
          (F'.baseChange (projectAlgHom K).toRingHom) (G'.baseChange (projectAlgHom K).toRingHom) (H'.baseChange (projectAlgHom K).toRingHom) := by
  obtain ⟨C, j, f, f₀, _, hf, _, hfComp⟩ :=
    exists_affineChart_of_constantOuterReduction _ _ hOuter
  let π := ambientToBase (K := K) hn hm
  let _ : Algebra K C := affinePointAlgebra (j ≫ π)
  have hj : j ≫ π = Spec.algebraMap K C := (affinePointAlgebra_map _).symm
  obtain ⟨F₁, G₁, H₁, hChart⟩ := exists_familyTripleToFerrers_eq (A := C) hn hm j hj
  have hfBase :
      Spec.map (CommRingCat.ofHom (R := C) (S := DoubleDual K) f) ≫ Spec.algebraMap K C =
        Spec.algebraMap K (DoubleDual K) := by
    rw [← hj, ← Category.assoc, hf]
    exact familyTripleToFerrers_over_base hn hm F G H
  have hfMap : f.comp (algebraMap K C) = algebraMap K (DoubleDual K) := by
    have hh := Spec.map_injective
      ((Spec.map_comp (CommRingCat.ofHom (algebraMap K C))
        (CommRingCat.ofHom (R := C) (S := DoubleDual K) f)).trans hfBase)
    exact congrArg (fun g : CommRingCat.of K ⟶ CommRingCat.of (DoubleDual K) ↦ g.hom) hh
  let fAlg : C →ₐ[K] DoubleDual K :=
    { __ := f
      commutes' x := DFunLike.congr_fun hfMap x }
  exact mixedGraphFamilies_of_chart hn hm j F₁ G₁ H₁ hChart fAlg
    (outerConstant_of_comp_eq f f₀ hfComp) F G H hf hGph

end QtSelection.Geometry.MonomialChart.Atlas
