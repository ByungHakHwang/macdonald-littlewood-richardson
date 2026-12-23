import QtSelection.Geometry.AffineFamily.Split
import QtSelection.Geometry.Replication.AffineDisjointOpen

/-!
# Infinitesimal liftings for the Hilbert disjoint-union map

The actual global disjoint-union morphism has the unique lifting property
on affine nil thickenings. The lift is the ordered pair cut out by the
uniquely lifted support idempotents.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable {S R T : Type u} [CommRing S] [CommRing R] [CommRing T]
    [Algebra S R] [Algebra S T] {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)

local notation "U" => (disjointPairOpen S hn hm : Scheme)

private theorem familyPairToDisjointOpen_baseChange (g : R →ₐ[S] T)
    (F : AffineFamily PlaneVar R n) (G : AffineFamily PlaneVar R m)
    (hc : IsCoprime F.ideal G.ideal)
    (hc' : IsCoprime (F.baseChange g.toRingHom).ideal (G.baseChange g.toRingHom).ideal) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        familyPairToDisjointOpen (S := S) hn hm F G hc =
      familyPairToDisjointOpen (S := S) hn hm
        (F.baseChange g.toRingHom) (G.baseChange g.toRingHom) hc' := by
  rw [← cancel_mono (disjointPairOpen S hn hm).ι, Category.assoc,
    familyPairToDisjointOpen_comp, familyPairToDisjointOpen_comp]
  apply pullback.hom_ext
  · rw [Category.assoc, familyPairToFerrers_fst, familyPairToFerrers_fst,
      familyToFerrers_natural]
  · rw [Category.assoc, familyPairToFerrers_snd, familyPairToFerrers_snd,
      familyToFerrers_natural]

private theorem pair_eq_of_disjointPoint_eq
    {F F' : AffineFamily PlaneVar R n} {G G' : AffineFamily PlaneVar R m}
    {hc : IsCoprime F.ideal G.ideal} {hc' : IsCoprime F'.ideal G'.ideal}
    (h : familyPairToDisjointOpen (S := S) hn hm F G hc =
      familyPairToDisjointOpen (S := S) hn hm F' G' hc') :
    F = F' ∧ G = G' := by
  have h' := congrArg (fun q : Spec (CommRingCat.of R) ⟶ U ↦
    q ≫ (disjointPairOpen S hn hm).ι) h
  simp only [familyPairToDisjointOpen_comp] at h'
  constructor
  · apply familyToFerrers_injective (S := S) hn
    simpa only [familyPairToFerrers_fst] using congrArg (· ≫ pullback.fst _ _) h'
  · apply familyToFerrers_injective (S := S) hm
    simpa only [familyPairToFerrers_snd] using congrArg (· ≫ pullback.snd _ _) h'

/-- A map from an affine nil thickening to the Hilbert scheme and an ordered
disjoint decomposition of its restriction admit a unique lift to the
global disjoint-pair open. -/
theorem existsUnique_lift_globalUnionToFerrers_of_nil_extension
    (h : 0 < n + m) (g : R →ₐ[S] T)
    (hg : Function.Surjective g) (hNil : ∀ x ∈ RingHom.ker g.toRingHom, IsNilpotent x)
    (b : Spec (CommRingCat.of R) ⟶ ferrersScheme S h)
    (hb : b ≫ ferrersToBase S h = Spec.algebraMap S R)
    (a : Spec (CommRingCat.of T) ⟶ U)
    (ha : a ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm = Spec.algebraMap S T)
    (hSquare : a ≫ globalUnionToFerrers S hn hm h = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ b) :
    ∃! c : Spec (CommRingCat.of R) ⟶ U,
      c ≫ globalUnionToFerrers S hn hm h = b ∧
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ c = a := by
  obtain ⟨H, rfl⟩ := exists_familyToFerrers_eq h b hb
  obtain ⟨F, G, hc, rfl⟩ := exists_familyPairToDisjointOpen_eq hn hm a ha
  rw [familyPairToDisjointOpen_comp_globalUnionToFerrers,
    ← familyToFerrers_natural] at hSquare
  have hH : H.baseChange g.toRingHom = F.disjointUnion G hc :=
    familyToFerrers_injective (S := S) h hSquare.symm
  obtain ⟨⟨F₀, G₀⟩, ⟨hF, hG, hc₀, hH₀⟩, hUnique⟩ :=
    AffineFamily.lift_disjointUnion_of_nil_extension g.toRingHom hg hNil H F G hc hH
  refine ⟨familyPairToDisjointOpen (S := S) hn hm F₀ G₀ hc₀, ⟨?_, ?_⟩, ?_⟩
  · rw [familyPairToDisjointOpen_comp_globalUnionToFerrers, ← hH₀]
  · rw [familyPairToDisjointOpen_baseChange hn hm g F₀ G₀ hc₀
      (AffineFamily.baseChange_coprime _ hc₀)]
    have hPair := congrArg₂ (familyPairToFerrers (S := S) hn hm) hF hG
    rw [← cancel_mono (disjointPairOpen S hn hm).ι,
      familyPairToDisjointOpen_comp, familyPairToDisjointOpen_comp]
    exact hPair
  · intro c hcLift
    have hcBase : c ≫ (disjointPairOpen S hn hm).ι ≫ inputPairToBase S hn hm = Spec.algebraMap S R := by
      rw [← globalUnionToFerrers_over_base, ← Category.assoc, hcLift.1]
      exact hb
    obtain ⟨F', G', hc', rfl⟩ := exists_familyPairToDisjointOpen_eq hn hm c hcBase
    rw [familyPairToDisjointOpen_comp_globalUnionToFerrers] at hcLift
    have hH' : H = F'.disjointUnion G' hc' :=
      familyToFerrers_injective (S := S) h hcLift.1.symm
    have hBase := hcLift.2
    rw [familyPairToDisjointOpen_baseChange hn hm g F' G' hc'
      (AffineFamily.baseChange_coprime _ hc')] at hBase
    have hf := pair_eq_of_disjointPoint_eq hn hm hBase
    have he := hUnique (F', G') ⟨hf.1, hf.2, hc', hH'⟩
    have heF : F' = F₀ := congrArg Prod.fst he
    have heG : G' = G₀ := congrArg Prod.snd he
    subst F'
    subst G'
    rfl

end QtSelection.Geometry.MonomialChart.Atlas
