import QtSelection.Geometry.MonomialChart.Atlas.AffineRepresentability
import QtSelection.Geometry.AffineFamily.Small

/-!
# The plane Hilbert scheme on affine bases

The positive-length Hilbert schemes are the glued Ferrers atlases. The
length-zero case is the base scheme, since the colength-zero ideal is unique.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart (PlaneVar)

universe u

variable (S : Type u) [CommRing S]

/-- The scheme of finite plane subschemes of length `n`, over the coefficient ring. -/
abbrev hilbertScheme : ℕ → Scheme.{u}
  | 0 => Spec (CommRingCat.of S)
  | n + 1 => ferrersScheme S (Nat.succ_pos n)

/-- The structural map from the plane Hilbert scheme to the base. -/
abbrev hilbertToBase : (n : ℕ) → hilbertScheme S n ⟶ Spec (CommRingCat.of S)
  | 0 => 𝟙 _
  | n + 1 => ferrersToBase S (Nat.succ_pos n)

private def zeroAffineFamilyEquiv (A : CommAlgCat.{u} S) :
    AffineFamily PlaneVar A 0 ≃ (affinePointFunctor (hilbertToBase S 0)).obj A where
  toFun _ := ⟨Spec.map (CommRingCat.ofHom (algebraMap S A)), Category.comp_id _⟩
  invFun _ := AffineFamily.empty
  left_inv _ := Subsingleton.elim _ _
  right_inv q := Subtype.ext <| by
    change Spec.map (CommRingCat.ofHom (algebraMap S A)) = q.val
    have hq := q.property
    change q.val ≫ 𝟙 _ = _ at hq
    simpa only [Category.comp_id] using hq.symm

/-- The Hilbert scheme represents the affine family functor in every length. -/
def hilbertFamilyNaturalIso : (n : ℕ) →
    affineFamilyFunctor S n ≅ affinePointFunctor (hilbertToBase S n)
  | 0 => NatIso.ofComponents (fun A ↦ equivEquivIso (zeroAffineFamilyEquiv S A)) (by
      intro A B g
      apply ConcreteCategory.hom_ext
      intro F
      apply Subtype.ext
      exact (spec_algHom_comp_algebraMap g.hom).symm)
  | n + 1 => affineFamilyNaturalIso S (Nat.succ_pos n)

end QtSelection.Geometry.MonomialChart.Atlas
