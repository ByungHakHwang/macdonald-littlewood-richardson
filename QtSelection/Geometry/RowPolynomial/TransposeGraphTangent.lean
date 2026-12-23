import QtSelection.Geometry.Column.UnionMonomialTranspose

/-!
# Transposition of actual graph tangents
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent RowPolynomials DualPolynomial
open QuadraticChart (PlaneVar swapXY_X_x swapXY_X_y)

universe u


variable (k : Type u) [Field k]

private theorem planeSwap_X_zero {R : Type*} [CommRing R] :
    planeSwap R (X 0) = X 1 := by
  change rename (Equiv.swap (0 : Fin 2) 1) (X 0) = X 1
  simp

private theorem planeSwap_X_one {R : Type*} [CommRing R] :
    planeSwap R (X 1) = X 0 := by
  change rename (Equiv.swap (0 : Fin 2) 1) (X 1) = X 0
  simp

private theorem extend_axisExchange_naming :
    (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k))
      (planeAxisExchange k)).toRingHom.comp (namedPlaneEquiv (DualNumber k)).toRingHom =
      (namedPlaneEquiv (DualNumber k)).toRingHom.comp (planeSwap (DualNumber k)).toRingHom := by
  change ((PolynomialCoordinateChange.extend (algebraMap k (DualNumber k))
    (planeAxisExchange k)).toAlgHom.comp (namedPlaneEquiv (DualNumber k)).toAlgHom).toRingHom =
      ((namedPlaneEquiv (DualNumber k)).toAlgHom.comp (planeSwap (DualNumber k)).toAlgHom).toRingHom
  apply congrArg AlgHom.toRingHom
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (planeAxisExchange k))
        (namedPlaneEquiv (DualNumber k) (X 0)) = namedPlaneEquiv (DualNumber k) (planeSwap (DualNumber k) (X 0))
    rw [namedPlaneEquiv_X_zero, planeSwap_X_zero, namedPlaneEquiv_X_one,
      PolynomialCoordinateChange.extend_X]
    change MvPolynomial.map _ (QuadraticChart.swapXY k (X .x)) = _
    rw [swapXY_X_x, MvPolynomial.map_X]
  · change (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (planeAxisExchange k))
        (namedPlaneEquiv (DualNumber k) (X 1)) = namedPlaneEquiv (DualNumber k) (planeSwap (DualNumber k) (X 1))
    rw [namedPlaneEquiv_X_one, planeSwap_X_one, namedPlaneEquiv_X_zero,
      PolynomialCoordinateChange.extend_X]
    change MvPolynomial.map _ (QuadraticChart.swapXY k (X .y)) = _
    rw [swapXY_X_y, MvPolynomial.map_X]

private theorem splitDualCoefficients_planeSwap :
    (splitDualCoefficients (σ := Fin 2) (K := k)).comp (planeSwap (DualNumber k)).toRingHom =
      (dualNumberCongr (planeSwap k).toRingEquiv).toRingHom.comp splitDualCoefficients := by
  apply RingHom.ext
  intro p
  exact splitDualCoefficients_rename _ p

section Ideal

variable (μ : YoungDiagram)

local notation "A" => Plane k
local notation "I" => diagramIdeal k μ
local notation "J" => diagramIdeal k μ.transpose
local notation "T" => I →ₗ[A] (A ⧸ I)

private theorem map_swap_idealOfHom (φ : T) :
    (idealOfHom I φ).map (dualNumberCongr (planeSwap k).toRingEquiv).toRingHom =
      idealOfHom J (transposeTangent k μ φ) := by
  let e := dualNumberCongr (planeSwap k).toRingEquiv
  apply SetLike.ext
  intro w
  obtain ⟨z, rfl⟩ := e.surjective w
  have hMap : e z ∈ (idealOfHom I φ).map e.toRingHom ↔ z ∈ idealOfHom I φ :=
    Ideal.apply_mem_of_equiv_iff (f := e)
  change e z ∈ (idealOfHom I φ).map e.toRingHom ↔ _
  rw [hMap, mem_idealOfHom_iff, mem_idealOfHom_iff]
  change (∃ h : z.fst ∈ I, Ideal.Quotient.mk I z.snd = -φ ⟨z.fst, h⟩) ↔
    (∃ h : planeSwap k z.fst ∈ J,
      Ideal.Quotient.mk J (planeSwap k z.snd) = -transposeTangent k μ φ ⟨planeSwap k z.fst, h⟩)
  have hEval (h : z.fst ∈ I) :
      transposeTangent k μ φ (diagramIdealSwap k μ ⟨z.fst, h⟩) =
        diagramQuotientSwap k μ (φ ⟨z.fst, h⟩) := by
    rw [transposeTangent_apply, LinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨h, hv⟩
    refine ⟨(planeSwap_mem_diagramIdeal k μ z.fst).mpr h, ?_⟩
    rw [← diagramQuotientSwap_mk, hv, map_neg, ← hEval]
    rfl
  · rintro ⟨h, hv⟩
    let hI := (planeSwap_mem_diagramIdeal k μ z.fst).mp h
    refine ⟨hI, (diagramQuotientSwap k μ).injective ?_⟩
    rw [diagramQuotientSwap_mk, map_neg, ← hEval]
    exact hv

private theorem map_planeSwap_tangentFamily_ideal (φ : T) :
    (tangentAffineFamily k μ φ).ideal.map (planeSwap (DualNumber k)).toRingHom =
      (tangentAffineFamily k μ.transpose (transposeTangent k μ φ)).ideal := by
  let e : Plane (DualNumber k) ≃+* DualNumber A := polynomialDualEquiv
  have he : ((tangentAffineFamily k μ φ).ideal.map (planeSwap (DualNumber k)).toRingHom).map
      e.toRingHom = (tangentAffineFamily k μ.transpose (transposeTangent k μ φ)).ideal.map e.toRingHom := by
    change _ = (tangentAffineFamily k μ.transpose (transposeTangent k μ φ)).ideal.map splitDualCoefficients
    rw [Ideal.map_map]
    change (tangentAffineFamily k μ φ).ideal.map
      (splitDualCoefficients.comp (planeSwap (DualNumber k)).toRingHom) = _
    rw [splitDualCoefficients_planeSwap, ← Ideal.map_map,
      tangentAffineFamily_splitIdeal, tangentAffineFamily_splitIdeal, map_swap_idealOfHom]
  have he' := congrArg (Ideal.map e.symm.toRingHom) he
  have hMap (L : Ideal (Plane (DualNumber k))) : (L.map e.toRingHom).map e.symm.toRingHom = L :=
    Ideal.map_of_equiv e
  rw [hMap, hMap] at he'
  exact he'

private theorem namedTangentAffineFamily_coordinateChange_axisExchange (φ : T) {r : ℕ}
    (h : μ.card = r) (h' : μ.transpose.card = r) :
    (h ▸ namedTangentAffineFamily k μ φ : AffineFamily PlaneVar (DualNumber k) r).coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (planeAxisExchange k)) =
      (h' ▸ namedTangentAffineFamily k μ.transpose (transposeTangent k μ φ) :
        AffineFamily PlaneVar (DualNumber k) r) := by
  apply AffineFamily.ext
  simp only [AffineFamily.coordinateChange_ideal, AffineFamily.cast_ideal,
    namedTangentAffineFamily_ideal, Ideal.map_map]
  change (tangentAffineFamily k μ φ).ideal.map
    ((PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (planeAxisExchange k)).toRingHom.comp
      (namedPlaneEquiv (DualNumber k)).toRingHom) = _
  rw [extend_axisExchange_naming, ← Ideal.map_map, map_planeSwap_tangentFamily_ideal]

end Ideal

variable (D : Role → YoungDiagram)

/-- Swap the plane coordinates on the three diagram tangent modules. -/
def transposeTangentFamily : DiagramTangentFamily k D ≃ₗ[k]
    DiagramTangentFamily k (fun i ↦ (D i).transpose) :=
  LinearEquiv.piCongrRight (fun i ↦ transposeTangent k (D i))

@[simp] theorem transposeTangentFamily_apply (φ : DiagramTangentFamily k D) (i : Role) :
    transposeTangentFamily k D φ i = transposeTangent k (D i) (φ i) := rfl

/-- Swapping plane coordinates exchanges the two homogeneous degrees. -/
theorem transposeTangentFamily_mem_sector_iff (u v : ℤ) (φ : DiagramTangentFamily k D) :
    transposeTangentFamily k D φ ∈ tangentFamilySector k (fun i ↦ (D i).transpose) v u ↔
      φ ∈ tangentFamilySector k D u v := by
  simp only [mem_tangentFamilySector, transposeTangentFamily_apply,
    transposeTangent_mem_homogeneousSector_iff]

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

/-- Transposing the diagrams preserves and reflects membership in the actual
union-graph tangent space. -/
theorem transposeTangentFamily_lifts_iff (φ : DiagramTangentFamily k D) :
    GlobalGraphTangentLifts k (fun i ↦ (D i).transpose) hn hm (h.transpose D)
        (transposeTangentFamily k D φ) ↔ GlobalGraphTangentLifts k D hn hm h φ := by
  change FactorsThroughUnionGraph (S := k) hn hm _ _ _ ↔ FactorsThroughUnionGraph (S := k) hn hm _ _ _
  simp only [transposeTangentFamily_apply]
  rw [← namedTangentAffineFamily_coordinateChange_axisExchange k _ (φ .left) h.1 ((h.transpose D).1),
    ← namedTangentAffineFamily_coordinateChange_axisExchange k _ (φ .right) h.2.1 ((h.transpose D).2.1),
    ← namedTangentAffineFamily_coordinateChange_axisExchange k _ (φ .output) h.2.2 ((h.transpose D).2.2)]
  apply factorsThroughUnionGraph_coordinateChange_iff

/-- Graph tangent membership is preserved by exchanging the axes. -/
theorem GlobalGraphTangentLifts.transpose {φ : DiagramTangentFamily k D}
    (hφ : GlobalGraphTangentLifts k D hn hm h φ) :
    GlobalGraphTangentLifts k (fun i ↦ (D i).transpose) hn hm (h.transpose D)
      (transposeTangentFamily k D φ) :=
  (transposeTangentFamily_lifts_iff k D hn hm h φ).mpr hφ

/-- Coordinate exchange identifies the two graph tangent sectors after
transposing the diagrams and interchanging the degrees. -/
def transposeGraphTangentSectorEquiv (a b : ℤ)
    (V : Submodule k (DiagramTangentFamily k D))
    (W : Submodule k (DiagramTangentFamily k (fun i ↦ (D i).transpose)))
    (hV : ∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts k D hn hm h φ)
    (hW : ∀ ψ, ψ ∈ W ↔ GlobalGraphTangentLifts k (fun i ↦ (D i).transpose) hn hm (h.transpose D) ψ) :
    (tangentFamilySector k D a b ⊓ V : Submodule k (DiagramTangentFamily k D)) ≃ₗ[k]
      (tangentFamilySector k (fun i ↦ (D i).transpose) b a ⊓ W :
        Submodule k (DiagramTangentFamily k (fun i ↦ (D i).transpose))) :=
  (transposeTangentFamily k D).ofSubmodules _ _ (by
    ext ψ
    constructor
    · rintro ⟨φ, ⟨ha, hf⟩, rfl⟩
      exact ⟨(transposeTangentFamily_mem_sector_iff k D a b φ).mpr ha,
        (hW _).mpr ((transposeTangentFamily_lifts_iff k D hn hm h φ).mpr ((hV φ).mp hf))⟩
    · rintro ⟨ha, hf⟩
      let e := transposeTangentFamily k D
      let φ := e.symm ψ
      have he : e φ = ψ := e.apply_symm_apply ψ
      refine ⟨φ, ⟨(transposeTangentFamily_mem_sector_iff k D a b φ).mp ?_,
        (hV φ).mpr ((transposeTangentFamily_lifts_iff k D hn hm h φ).mp ?_)⟩, he⟩
      · change e φ ∈ _
        rw [he]
        exact ha
      · change GlobalGraphTangentLifts k (fun i ↦ (D i).transpose) hn hm (h.transpose D) (e φ)
        rw [he]
        exact (hW ψ).mp hf)

end QtSelection.Geometry.Replication
