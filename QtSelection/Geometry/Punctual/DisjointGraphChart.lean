import QtSelection.Geometry.Punctual.DisjointSignIdeal
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineConverse

/-!
# The actual disjoint-union graph on an affine chart
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open AffineFamily QuadraticChart Representable

universe u


variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] {n m : ℕ}
variable {D : FerrersIndex.{u} n} {E : FerrersIndex.{u} m}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (f : CoordinateRing S (ferrersWords D) →ₐ[S] R)
variable (g : CoordinateRing S (ferrersWords E) →ₐ[S] R)
variable (H : AffineFamily PlaneVar R (n + m))

local notation "F" => (chartAffineFamily f (by simp) : AffineFamily PlaneVar R n)
local notation "G" => (chartAffineFamily g (by simp) : AffineFamily PlaneVar R m)
local notation "c" => familyTriplePoint (S := S) hn hm h F G H
local notation "graph" => globalUnionGraphMap S hn hm h
local notation "J" => AffineFamily.containmentIdeal F H ⊔ AffineFamily.containmentIdeal G H

/-- Over every coefficient quotient, the three families factor through the
actual disjoint-union graph exactly when the two containment ideals vanish. -/
theorem disjointUnionGraph_factor_iff_containmentIdeal_le
    (hc : IsCoprime (F).ideal (G).ideal) (I : Ideal R) :
    (∃ z : Spec (CommRingCat.of (R ⧸ I)) ⟶ (disjointPairOpen S hn hm : Scheme),
      z ≫ graph = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ c) ↔ J ≤ I := by
  let T := R ⧸ I
  let q : R →ₐ[S] T := IsScalarTower.toAlgHom S R T
  let F' := (F).baseChange q.toRingHom
  let G' := (G).baseChange q.toRingHom
  let H' := H.baseChange q.toRingHom
  have hf : F' = (chartAffineFamily (q.comp f) (by simp) : AffineFamily PlaneVar T n) := by
    obtain ⟨i, hi⟩ := ferrersWords_hasOne hn D
    exact (chartAffineFamily_comp q f (by simp) hi).symm
  have hg : G' = (chartAffineFamily (q.comp g) (by simp) : AffineFamily PlaneVar T m) := by
    obtain ⟨i, hi⟩ := ferrersWords_hasOne hm E
    exact (chartAffineFamily_comp q g (by simp) hi).symm
  have hbase : familyTriplePoint (S := S) hn hm h F' G' H' =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ c :=
    familyTriplePoint_natural hn hm h F G H q
  have hcop : IsCoprime F'.ideal G'.ideal := baseChange_coprime q.toRingHom hc
  rw [SignIdeal.disjointUnionIdeal_le_iff F G H hc I]
  change _ ↔ H' = ((F).disjointUnion G hc).baseChange q.toRingHom
  rw [baseChange_disjointUnion]
  constructor
  · rintro ⟨z, hz⟩
    have hz' : z ≫ graph = familyTriplePoint (S := S) hn hm h
        (chartAffineFamily (q.comp f) (by simp)) (chartAffineFamily (q.comp g) (by simp)) H' := by
      rw [← hf, ← hg, hbase]
      exact hz
    have hi := (familyTriplePoint_factor_classifies_chartMaps hn hm h (q.comp f) (q.comp g) H' z hz').2
    apply AffineFamily.ext
    rw [disjointUnion_ideal]
    change H'.ideal = F'.ideal ⊓ G'.ideal
    rw [hf, hg]
    exact hi
  · intro hUnion
    have hF : HasMonomialBasis (ferrersWords D) F'.ideal := hf ▸ (homEquivChartIdeal (q.comp f)).property
    have hG : HasMonomialBasis (ferrersWords E) G'.ideal := hg ▸ (homEquivChartIdeal (q.comp g)).property
    obtain ⟨z, hz⟩ := exists_familyTriplePoint_factor_disjointUnion (S := S) hn hm h F' G' D E hF hG hcop
    rw [← hUnion, hbase] at hz
    exact ⟨z, hz⟩

end QtSelection.Geometry.MonomialChart.Atlas
