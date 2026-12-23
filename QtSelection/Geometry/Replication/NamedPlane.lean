import QtSelection.Geometry.Replication.AffineFamily
import QtSelection.Geometry.RowPolynomial.AtlasCycle

/-!
# Horizontal pullback in the Ferrers coordinates

The Ferrers atlas uses named variables `x` and `y`. Transport along the
row-plane equivalence gives the same horizontal pullback of finite flat
families in these coordinates.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent RowPolynomials
open QuadraticChart (PlaneVar)

variable {R S : Type*} [CommRing R] [CommRing S] {N n m : ℕ}

private def transportFamily {σ τ : Type*} (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (F : AffineFamily σ R n) : AffineFamily τ R n := by
  let q := (Ideal.quotientEquivAlg F.ideal (F.ideal.map e.toRingHom) e rfl).toLinearEquiv
  refine ⟨F.ideal.map e.toRingHom, Module.Finite.equiv q, Module.Projective.of_equiv' q, ?_⟩
  intro p
  exact (congrFun (Module.rankAtStalk_eq_of_equiv q.symm) p).trans (F.rankAtStalk_eq p)

private theorem transportFamily_ideal {σ τ : Type*} (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (F : AffineFamily σ R n) : (transportFamily e F).ideal = F.ideal.map e.toRingHom :=
  rfl

private theorem transportFamily_baseChange {σ τ : Type*}
    (f : R →+* S) (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (e' : MvPolynomial σ S ≃ₐ[S] MvPolynomial τ S)
    (he : (MvPolynomial.map f).comp e.toRingHom = e'.toRingHom.comp (MvPolynomial.map f))
    (F : AffineFamily σ R n) :
    (transportFamily e F).baseChange f = transportFamily e' (F.baseChange f) := by
  apply AffineFamily.ext
  simp only [AffineFamily.baseChange_ideal, transportFamily_ideal, Ideal.map_map, he]

private theorem transportFamily_symm {σ τ : Type*} (e : MvPolynomial σ R ≃ₐ[R] MvPolynomial τ R)
    (F : AffineFamily σ R n) : transportFamily e.symm (transportFamily e F) = F := by
  apply AffineFamily.ext
  simp only [transportFamily_ideal, Ideal.map_map]
  rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
    RingHom.ext fun p ↦ e.symm_apply_apply p, Ideal.map_id]

private theorem namedPlaneEquiv_natural (f : R →+* S) :
    (MvPolynomial.map f).comp (namedPlaneEquiv R).toRingHom =
      (namedPlaneEquiv S).toRingHom.comp (MvPolynomial.map f) := by
  unfold namedPlaneEquiv
  exact MvPolynomial.map_comp_rename f _

private theorem namedPlaneEquiv_symm_natural (f : R →+* S) :
    (MvPolynomial.map f).comp (namedPlaneEquiv R).symm.toRingHom =
      (namedPlaneEquiv S).symm.toRingHom.comp (MvPolynomial.map f) := by
  unfold namedPlaneEquiv
  simp only [MvPolynomial.renameEquiv_symm]
  exact MvPolynomial.map_comp_rename f _

/-- Express a finite plane family in the named Ferrers coordinates. -/
def toNamedPlaneFamily (F : AffineFamily (Fin 2) R n) : AffineFamily PlaneVar R n :=
  transportFamily (namedPlaneEquiv R) F

@[simp] theorem toNamedPlaneFamily_ideal (F : AffineFamily (Fin 2) R n) :
    (toNamedPlaneFamily F).ideal = F.ideal.map (namedPlaneEquiv R).toRingHom :=
  rfl

/-- Renaming the plane variables commutes with change of coefficients. -/
theorem toNamedPlaneFamily_baseChange (f : R →+* S) (F : AffineFamily (Fin 2) R n) :
    (toNamedPlaneFamily F).baseChange f = toNamedPlaneFamily (F.baseChange f) :=
  transportFamily_baseChange f _ _ (namedPlaneEquiv_natural f) F

/-- The horizontal power map in the named variables of the Ferrers atlas. -/
def namedHorizontalMap (R : Type*) [CommRing R] (N : ℕ) :
    MvPolynomial PlaneVar R →ₐ[R] MvPolynomial PlaneVar R :=
  (namedPlaneEquiv R).toAlgHom.comp
    ((horizontalMap R N).comp (namedPlaneEquiv R).symm.toAlgHom)

@[simp] theorem namedHorizontalMap_X_x (N : ℕ) :
    namedHorizontalMap R N (X .x) = X .x ^ N := by
  have hx : (namedPlaneEquiv R).symm (X .x) = X 0 := by
    rw [← namedPlaneEquiv_X_zero, AlgEquiv.symm_apply_apply]
  simp [namedHorizontalMap, hx]

@[simp] theorem namedHorizontalMap_X_y (N : ℕ) :
    namedHorizontalMap R N (X .y) = X .y := by
  have hy : (namedPlaneEquiv R).symm (X .y) = X 1 := by
    rw [← namedPlaneEquiv_X_one, AlgEquiv.symm_apply_apply]
  simp [namedHorizontalMap, hy]

/-- Horizontal pullback of an embedded finite flat family in the named plane. -/
def namedHorizontalPullback (hN : 0 < N) (F : AffineFamily PlaneVar R n) :
    AffineFamily PlaneVar R (N * n) :=
  transportFamily (namedPlaneEquiv R)
    (horizontalPullback hN (transportFamily (namedPlaneEquiv R).symm F))

/-- Renaming the plane variables intertwines the two horizontal pullbacks. -/
theorem namedHorizontalPullback_toNamedPlaneFamily (hN : 0 < N) (F : AffineFamily (Fin 2) R n) :
    namedHorizontalPullback hN (toNamedPlaneFamily F) = toNamedPlaneFamily (horizontalPullback hN F) := by
  simp only [namedHorizontalPullback, toNamedPlaneFamily, transportFamily_symm]

@[simp] theorem namedHorizontalPullback_ideal (hN : 0 < N) (F : AffineFamily PlaneVar R n) :
    (namedHorizontalPullback hN F).ideal = F.ideal.map (namedHorizontalMap R N).toRingHom := by
  simp only [namedHorizontalPullback, transportFamily_ideal, horizontalPullback_ideal, Ideal.map_map]
  rfl

/-- Horizontal pullback in the named coordinates commutes with base change. -/
theorem namedHorizontalPullback_baseChange (hN : 0 < N) (f : R →+* S) (F : AffineFamily PlaneVar R n) :
    (namedHorizontalPullback hN F).baseChange f = namedHorizontalPullback hN (F.baseChange f) := by
  simp only [namedHorizontalPullback]
  rw [transportFamily_baseChange f _ _ (namedPlaneEquiv_natural f), horizontalPullback_baseChange,
    transportFamily_baseChange f _ _ (namedPlaneEquiv_symm_natural f)]

/-- The pullbacks of disjoint embedded families remain disjoint. -/
theorem namedHorizontalPullback_coprime (hN : 0 < N) {F : AffineFamily PlaneVar R n}
    {G : AffineFamily PlaneVar R m} (h : IsCoprime F.ideal G.ideal) :
    IsCoprime (namedHorizontalPullback hN F).ideal (namedHorizontalPullback hN G).ideal := by
  simp only [namedHorizontalPullback_ideal]
  exact isCoprime_map (namedHorizontalMap R N).toRingHom h

/-- Horizontal pullback preserves disjoint unions of named plane families. -/
theorem namedHorizontalPullback_disjointUnion (hN : 0 < N) (F : AffineFamily PlaneVar R n)
    (G : AffineFamily PlaneVar R m) (h : IsCoprime F.ideal G.ideal) :
    (Nat.mul_add N n m ▸ namedHorizontalPullback hN (F.disjointUnion G h) :
        AffineFamily PlaneVar R (N * n + N * m)) =
      (namedHorizontalPullback hN F).disjointUnion (namedHorizontalPullback hN G)
        (namedHorizontalPullback_coprime hN h) := by
  apply AffineFamily.ext
  simp only [AffineFamily.cast_ideal, AffineFamily.disjointUnion_ideal,
    namedHorizontalPullback_ideal]
  exact map_inf_of_isCoprime (namedHorizontalMap R N).toRingHom h

/-- The standard monomial family in the named coordinates. -/
def namedDiagramAffineFamily (R : Type*) [CommRing R] (μ : YoungDiagram) :
    AffineFamily PlaneVar R μ.card :=
  toNamedPlaneFamily (diagramAffineFamily R μ)

@[simp] theorem namedDiagramAffineFamily_ideal (μ : YoungDiagram) :
    (namedDiagramAffineFamily R μ).ideal = (diagramIdeal R μ).map (namedPlaneEquiv R).toRingHom :=
  rfl

end QtSelection.Geometry.Replication
