import QtSelection.Geometry.RowPolynomial.CornerGraphRowDivisibility
import QtSelection.Geometry.RowPolynomial.CornerHornConstraints
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Active-face dimension bound on the actual corner tangent sector
-/

noncomputable section

open AlgebraicGeometry

namespace QtSelection.Geometry.RowPolynomials

open Character MonomialChart.Atlas MonomialTangent Replication

universe u


variable (K : Type u) [Field K] (T : DiagramTriple)

private theorem cornerTripleFamily_apply (v : CornerTriple K T) (j : Role) :
    cornerTripleFamily K T v j = (cornerDirection v j).val := by
  cases j <;> rfl

private theorem cornerTripleFamily_mem_sector (v : CornerTriple K T) :
    cornerTripleFamily K T v ∈ tangentFamilySector K T.diagram (-1) 0 := by
  apply (mem_tangentFamilySector K T.diagram (-1) 0 _).mpr
  intro j
  rw [cornerTripleFamily_apply]
  have hSector : lowerSector K (T.diagram j) 1 0 = homogeneousSector K (T.diagram j) (-1) 0 :=
    lowerSector_eq_homogeneousSector K (T.diagram j) 1 0
  exact (SetLike.ext_iff.mp hSector _).mp (cornerDirection v j).prop

private theorem mem_lowerSector_of_mem_cornerFamily (v : DiagramTangentFamily K T.diagram)
    (hv : v ∈ tangentFamilySector K T.diagram (-1) 0) (j : Role) :
    v j ∈ lowerSector K (T.diagram j) 1 0 := by
  rw [lowerSector_eq_homogeneousSector]
  exact (mem_tangentFamilySector K T.diagram (-1) 0 _).mp hv j

/-- The three lower row-reading tangent modules form the horizontal corner
sector of the ambient monomial triple. -/
def cornerTripleFamilyEquiv : CornerTriple K T ≃ₗ[K] tangentFamilySector K T.diagram (-1) 0 := by
  let f := (cornerTripleFamily K T).codRestrict _ (cornerTripleFamily_mem_sector K T)
  apply LinearEquiv.ofBijective f
  constructor
  · intro v w he
    have h : cornerTripleFamily K T v = cornerTripleFamily K T w := congrArg Subtype.val he
    refine Prod.ext (Subtype.ext (congrFun h .left))
      (Prod.ext (Subtype.ext (congrFun h .right)) (Subtype.ext (congrFun h .output)))
  · intro v
    let φ := mem_lowerSector_of_mem_cornerFamily K T v.val v.prop
    refine ⟨(⟨v.val .left, φ .left⟩, ⟨v.val .right, φ .right⟩, ⟨v.val .output, φ .output⟩), ?_⟩
    apply Subtype.ext
    funext j
    cases j <;> rfl

private def sectorGraphEquiv (V : Submodule K (DiagramTangentFamily K T.diagram)) :
    V.comap (cornerTripleFamily K T) ≃ₗ[K]
      (tangentFamilySector K T.diagram (-1) 0 ⊓ V : Submodule K (DiagramTangentFamily K T.diagram)) where
  toFun v := ⟨cornerTripleFamily K T v.val, cornerTripleFamily_mem_sector K T v.val, v.prop⟩
  invFun v :=
    let e := cornerTripleFamilyEquiv K T
    let a : tangentFamilySector K T.diagram (-1) 0 := ⟨v.val, v.prop.1⟩
    have he : cornerTripleFamily K T (e.symm a) = v.val :=
      congrArg Subtype.val (e.apply_symm_apply a)
    ⟨e.symm a, show cornerTripleFamily K T (e.symm a) ∈ V from he ▸ v.prop.2⟩
  left_inv v := by
    apply Subtype.ext
    exact (cornerTripleFamilyEquiv K T).symm_apply_apply v.val
  right_inv v := by
    apply Subtype.ext
    let a : tangentFamilySector K T.diagram (-1) 0 := ⟨v.val, v.prop.1⟩
    exact congrArg (fun w : tangentFamilySector K T.diagram (-1) 0 ↦ w.val)
      ((cornerTripleFamilyEquiv K T).apply_symm_apply a)
  map_add' v w := Subtype.ext (map_add (cornerTripleFamily K T) v.val w.val)
  map_smul' a v := Subtype.ext (map_smul (cornerTripleFamily K T) a v.val)

omit [Field K] in
/-- The horizontal corner dimension of the actual graph is bounded by the
dimension of the real active face determined by a Horn presentation. -/
theorem finrank_complex_lowerCorner_le_activeFace_of_flat_of_socle
    (hn : 0 < T.left.card) (hm : 0 < T.right.card)
    (hs : T.output.card = T.left.card + T.right.card)
    [Flat (isospectralToHilbert ℂ hn)] [Flat (isospectralToHilbert ℂ hm)]
    [Flat (isospectralToHilbert ℂ (Nat.add_pos_left hn T.right.card))]
    (hSocle : punctualOrderedFiberSocleOne ℂ)
    (V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram))
    (hV : ∀ v ∈ V, GlobalGraphTangentLifts ℂ T.diagram hn hm ⟨rfl, rfl, hs⟩ v)
    {n : ℕ} {ι : Type*} [Finite ι]
    (hl : T.left.colLen 0 ≤ n) (hr : T.right.colLen 0 ≤ n) (ho : T.output.colLen 0 ≤ n)
    (A : ι → BoundaryConstraint n) (flip : ι → Bool)
    (hA : ∀ a, (A a).IsHornConstraint (T.left.colLen 0) (T.right.colLen 0))
    (hBase : monomialBoundary n T ∈ LR.Cone.halfspaceCone (fun a ↦ (A a).toSignedMap (flip a))) :
    Module.finrank ℂ
      (tangentFamilySector ℂ T.diagram (-1) 0 ⊓ V : Submodule ℂ (DiagramTangentFamily ℂ T.diagram)) ≤
      Module.finrank ℝ (Submodule.span ℝ (LR.Cone.activeFace (fun a ↦ (A a).toSignedMap (flip a))
        (monomialBoundary n T))) := by
  rw [← (sectorGraphEquiv ℂ T V).finrank_eq]
  apply finrank_complex_le_activeFace_of_rowDivisibilities hl hr ho _ A flip hBase
  apply hasActiveRowDivisibilities_of_affineHornRowDivisibilities hA
  intro v hv
  exact cornerChart_hornDivisibilities_of_graphTangentLift ℂ T hn hm hs hSocle v
    (hV _ hv)

end QtSelection.Geometry.RowPolynomials
