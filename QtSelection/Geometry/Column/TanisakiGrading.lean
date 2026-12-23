import QtSelection.Geometry.Column.TanisakiRelabel
import QtSelection.Geometry.Column.PolynomialTrace
import QtSelection.Geometry.Character.GradedPrincipalTrace
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.GradedQuotient

/-!
# The vertical degrees of the Tanisaki quotient and the monomial fibre

The ordinary grading of the Tanisaki quotient maps to the vertical grading of
the horizontal-zero monomial fibre. The map is surjective and equivariant
on each degree when the Tanisaki relations hold.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.Column

open Character MonomialChart.Atlas MvPolynomial

variable (K : Type u) [Field K] (μ : YoungDiagram)

local notation "Labels" => OrderedLabel μ.card
local notation "Hom" => homogeneousSubmodule Labels K
local notation "Q" => monomialFiberHorizontalZero K μ

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The component inherited from the ordered-points grading on the actual fibre. -/
abbrev monomialFiberHorizontalZeroPiece (m : ℕ × ℕ) : Submodule K Q :=
  orderedQuotientHomogeneousSubmodule (K := K) (A := Q) (n := μ.card)
    ((Ideal.Quotient.mkₐ K (monomialFiberHorizontalIdeal K μ)).comp
      (monomialIsospectralFiberEval K μ)) m

private theorem map_homogeneousSubmodule_rename_ulift (d : ℕ) :
    (homogeneousSubmodule (Fin μ.card) K d).map
      (rename (Equiv.ulift.symm : Fin μ.card ≃ Labels)).toLinearMap = Hom d := by
  ext p
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact IsHomogeneous.rename_isHomogeneous hf
  · intro hp
    refine ⟨rename (Equiv.ulift : Labels ≃ Fin μ.card) p,
      IsHomogeneous.rename_isHomogeneous hp, ?_⟩
    change rename (Equiv.ulift.symm : Fin μ.card ≃ Labels)
      (rename (Equiv.ulift : Labels ≃ Fin μ.card) p) = p
    rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]

/-- The pure vertical piece is the image of the ordinary homogeneous piece
under evaluation of the vertical label variables. -/
theorem monomialFiberHorizontalZeroPiece_eq_map_vertical (d : ℕ) :
    monomialFiberHorizontalZeroPiece K μ (0, d) =
      (Hom d).map (monomialFiberHorizontalZeroEval K μ).toLinearMap := by
  unfold monomialFiberHorizontalZeroPiece orderedQuotientHomogeneousSubmodule
  rw [monomialFiberHorizontalZeroEval_comp_projection, AlgHom.comp_toLinearMap,
    AlgHom.comp_toLinearMap, Submodule.map_comp, Submodule.map_comp,
    map_weightedHomogeneousSubmodule_zero_horizontal, map_homogeneousSubmodule_rename_ulift]

theorem monomialFiberHorizontalZeroPiece_eq_bot_of_horizontal_pos (h d : ℕ) (hh : 0 < h) :
    monomialFiberHorizontalZeroPiece K μ (h, d) = ⊥ := by
  unfold monomialFiberHorizontalZeroPiece orderedQuotientHomogeneousSubmodule
  rw [monomialFiberHorizontalZeroEval_comp_projection, AlgHom.comp_toLinearMap,
    AlgHom.comp_toLinearMap, Submodule.map_comp, Submodule.map_comp,
    map_weightedHomogeneousSubmodule_pos_horizontal K μ.card h d hh,
    Submodule.map_bot, Submodule.map_bot]

/-- The degreewise action of a permutation on the horizontal-zero monomial fibre. -/
def monomialFiberHorizontalZeroPieceRelabel (σ : Equiv.Perm Labels) (d : ℕ) :
    Module.End K (monomialFiberHorizontalZeroPiece K μ (0, d)) :=
  (monomialFiberHorizontalZeroRelabel K μ σ).toLinearMap.restrict fun p hp ↦ by
    rw [monomialFiberHorizontalZeroPiece_eq_map_vertical] at hp ⊢
    obtain ⟨f, hf, rfl⟩ := hp
    exact ⟨rename σ f, IsHomogeneous.rename_isHomogeneous hf,
      DFunLike.congr_fun (monomialFiberHorizontalZeroEval_comp_rename K μ σ) f⟩

end QtSelection.Geometry.Column
