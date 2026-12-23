import QtSelection.Geometry.Replication.TorusProjection
import QtSelection.Geometry.Replication.GlobalTangent
import QtSelection.Geometry.AffineFamily.CoordinateChange.Scheme

/-!
# Torus rescaling of actual graph tangents

Simultaneous scaling acts on the union graph closure via the polynomial
coordinate-change automorphism. At a monomial triple, the resulting action on
its diagram ideal Hom spaces is conjugation by the scalings of the ideals and
their quotients.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial TrivSqZeroExt

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialTangent RowPolynomials DualPolynomial
open QuadraticChart (PlaneVar)

universe u

variable (k : Type u) [Field k]

private theorem scalePlane_inv_comp (a b : kˣ) :
    (scalePlane k a b).comp (scalePlane k a⁻¹ b⁻¹) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, scalePlane, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  · simp only [ite_eq_right hi, AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]

/-- Simultaneously rescale the two variables, using the row-plane coordinates. -/
def scalePlaneEquiv (a b : kˣ) : Plane k ≃ₐ[k] Plane k :=
  AlgEquiv.ofAlgHom (scalePlane k a b) (scalePlane k a⁻¹ b⁻¹)
    (scalePlane_inv_comp k a b) (by
      simpa only [inv_inv] using scalePlane_inv_comp k a⁻¹ b⁻¹)

private theorem scalePlaneEquiv_X_zero (a b : kˣ) :
    scalePlaneEquiv k a b (X 0) = C (a : k) * X 0 := by
  change scalePlane k a b (X 0) = _
  simp [scalePlane]

private theorem scalePlaneEquiv_X_one (a b : kˣ) :
    scalePlaneEquiv k a b (X 1) = C (b : k) * X 1 := by
  change scalePlane k a b (X 1) = _
  simp [scalePlane]

/-- Simultaneously rescale the two variables in the named plane of the Ferrers atlas. -/
def namedScalePlaneEquiv (a b : kˣ) : PlaneCoordinateAutomorphism k :=
  (namedPlaneEquiv k).symm.trans ((scalePlaneEquiv k a b).trans (namedPlaneEquiv k))

/-- Inverting the named plane coordinate action inverts the two units. -/
theorem namedScalePlaneEquiv_symm {K : Type u} [Field K] (a b : Kˣ) :
    (namedScalePlaneEquiv K a b).symm = namedScalePlaneEquiv K a⁻¹ b⁻¹ := by
  apply AlgEquiv.ext
  intro r
  rfl

private theorem namedScalePlaneEquiv_X_x (a b : kˣ) :
    namedScalePlaneEquiv k a b (X .x) = C (a : k) * X .x := by
  rw [← namedPlaneEquiv_X_zero]
  change namedPlaneEquiv k (scalePlaneEquiv k a b ((namedPlaneEquiv k).symm
    (namedPlaneEquiv k (X 0)))) = _
  rw [AlgEquiv.symm_apply_apply, scalePlaneEquiv_X_zero, map_mul,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private theorem namedScalePlaneEquiv_X_y (a b : kˣ) :
    namedScalePlaneEquiv k a b (X .y) = C (b : k) * X .y := by
  rw [← namedPlaneEquiv_X_one]
  change namedPlaneEquiv k (scalePlaneEquiv k a b ((namedPlaneEquiv k).symm
    (namedPlaneEquiv k (X 1)))) = _
  rw [AlgEquiv.symm_apply_apply, scalePlaneEquiv_X_one, map_mul,
    ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

private theorem splitDualCoefficients_extend {σ : Type*}
    (e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k) :
    (splitDualCoefficients : MvPolynomial σ (DualNumber k) →+* DualNumber (MvPolynomial σ k)).comp
        (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) e).toRingHom =
      (mapDualRingHom e.toRingHom).comp splitDualCoefficients := by
  apply MvPolynomial.ringHom_ext
  · intro c
    let E := PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) e
    change splitDualCoefficients (E (C c)) = mapDualRingHom e.toRingHom (splitDualCoefficients (C c))
    rw [show E (C c) = C c from E.commutes c, splitDualCoefficients_C, mapDualRingHom_apply]
    apply TrivSqZeroExt.ext
    · exact (e.commutes c.fst).symm
    · exact (e.commutes c.snd).symm
  · intro i
    change splitDualCoefficients ((PolynomialCoordinateChange.extend
      (algebraMap k (DualNumber k)) e) (X i)) =
        mapDualRingHom e.toRingHom (splitDualCoefficients (X i))
    rw [PolynomialCoordinateChange.extend_X, splitDualCoefficients_X]
    change splitDualCoefficients (MvPolynomial.map (inlHom k k) (e (X i))) = _
    rw [splitDualCoefficients_map_inl]
    apply TrivSqZeroExt.ext <;> simp

private theorem extend_namedScalePlaneEquiv_naming (a b : kˣ) :
    (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k))
      (namedScalePlaneEquiv k a b)).toRingHom.comp (namedPlaneEquiv (DualNumber k)).toRingHom =
      (namedPlaneEquiv (DualNumber k)).toRingHom.comp
        (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k))
          (scalePlaneEquiv k a b)).toRingHom := by
  let E := PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (namedScalePlaneEquiv k a b)
  let F := PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (scalePlaneEquiv k a b)
  let N := namedPlaneEquiv (DualNumber k)
  apply MvPolynomial.ringHom_ext
  · intro c
    change E (N (C c)) = N (F (C c))
    simp only [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  · intro i
    change E (N (X i)) = N (F (X i))
    fin_cases i
    · change E (namedPlaneEquiv (DualNumber k) (X 0)) = namedPlaneEquiv (DualNumber k) (F (X 0))
      rw [namedPlaneEquiv_X_zero]
      change (PolynomialCoordinateChange.extend _ (namedScalePlaneEquiv k a b)) (X .x) =
        namedPlaneEquiv (DualNumber k) ((PolynomialCoordinateChange.extend _ (scalePlaneEquiv k a b)) (X 0))
      simp only [PolynomialCoordinateChange.extend_X, namedScalePlaneEquiv_X_x, scalePlaneEquiv_X_zero,
        map_mul, MvPolynomial.map_C, MvPolynomial.map_X, namedPlaneEquiv_X_zero]
      rw [show namedPlaneEquiv (DualNumber k) (C (algebraMap k (DualNumber k) (a : k))) =
          C (algebraMap k (DualNumber k) (a : k)) from
        (namedPlaneEquiv (DualNumber k)).commutes _]
    · change E (namedPlaneEquiv (DualNumber k) (X 1)) = namedPlaneEquiv (DualNumber k) (F (X 1))
      rw [namedPlaneEquiv_X_one]
      change (PolynomialCoordinateChange.extend _ (namedScalePlaneEquiv k a b)) (X .y) =
        namedPlaneEquiv (DualNumber k) ((PolynomialCoordinateChange.extend _ (scalePlaneEquiv k a b)) (X 1))
      simp only [PolynomialCoordinateChange.extend_X, namedScalePlaneEquiv_X_y, scalePlaneEquiv_X_one,
        map_mul, MvPolynomial.map_C, MvPolynomial.map_X, namedPlaneEquiv_X_one]
      rw [show namedPlaneEquiv (DualNumber k) (C (algebraMap k (DualNumber k) (b : k))) =
          C (algebraMap k (DualNumber k) (b : k)) from
        (namedPlaneEquiv (DualNumber k)).commutes _]

section Ideal

variable (μ : YoungDiagram) (a b : kˣ)

local notation "A" => Plane k
local notation "I" => diagramIdeal k μ
local notation "T" => I →ₗ[A] (A ⧸ I)

private theorem scaleQuotient_injective : Function.Injective (scaleQuotient k μ a b) := by
  have h (c : A ⧸ I) : scaleQuotient k μ a⁻¹ b⁻¹ (scaleQuotient k μ a b c) = c := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [scaleQuotient_mk, scaleQuotient_mk]
    exact congrArg (Ideal.Quotient.mk I) ((scalePlaneEquiv k a b).symm_apply_apply p)
  exact Function.LeftInverse.injective h

private theorem mapDual_scalePlaneEquiv_idealOfHom (φ : T) :
    (idealOfHom I φ).map (mapDualRingHom (scalePlaneEquiv k a b).toRingHom) =
      idealOfHom I (scaleTangent k μ a b φ) := by
  let e := scalePlaneEquiv k a b
  let f := mapDualRingHom e.toRingHom
  let ψ := scaleTangent k μ a b φ
  have hS : Function.Surjective f := by
    intro w
    refine ⟨⟨e.symm w.fst, e.symm w.snd⟩, ?_⟩
    apply TrivSqZeroExt.ext
    · exact e.apply_symm_apply w.fst
    · exact e.apply_symm_apply w.snd
  have hComap : (idealOfHom I ψ).comap f = idealOfHom I φ := by
    ext w
    change f w ∈ idealOfHom I ψ ↔ w ∈ idealOfHom I φ
    rw [mem_idealOfHom_iff, mem_idealOfHom_iff]
    change (∃ h : scalePlane k a b w.fst ∈ I,
      Ideal.Quotient.mk I (scalePlane k a b w.snd) = -ψ ⟨scalePlane k a b w.fst, h⟩) ↔ _
    have hVal (h : w.fst ∈ I) :
        ψ ⟨scalePlane k a b w.fst, scalePlane_mem_diagramIdeal k μ a b h⟩ =
          scaleQuotient k μ a b (φ ⟨w.fst, h⟩) := by
      change scaleQuotient k μ a b (φ (scaleIdeal k μ a⁻¹ b⁻¹
        (scaleIdeal k μ a b ⟨w.fst, h⟩))) = _
      have hh := scaleIdeal_inverse_apply k μ a⁻¹ b⁻¹ (⟨w.fst, h⟩ : I)
      rw [inv_inv, inv_inv] at hh
      rw [hh]
    constructor
    · rintro ⟨h, hv⟩
      have h₀ : w.fst ∈ I := by
        have h' := scalePlane_mem_diagramIdeal k μ a⁻¹ b⁻¹ h
        exact (e.symm_apply_apply w.fst) ▸ h'
      refine ⟨h₀, scaleQuotient_injective k μ a b ?_⟩
      rw [scaleQuotient_mk, map_neg]
      rw [← hVal h₀]
      exact hv
    · rintro ⟨h, hv⟩
      refine ⟨scalePlane_mem_diagramIdeal k μ a b h, ?_⟩
      rw [← scaleQuotient_mk, hv, map_neg, ← hVal h]
  change (idealOfHom I φ).map f = _
  rw [← hComap, Ideal.map_comap_of_surjective f hS]

private theorem tangentAffineFamily_coordinateChange_scale (φ : T) :
    (tangentAffineFamily k μ φ).coordinateChange (PolynomialCoordinateChange.extend
      (algebraMap k (DualNumber k)) (scalePlaneEquiv k a b)) =
      tangentAffineFamily k μ (scaleTangent k μ a b φ) := by
  apply AffineFamily.ext
  have h : ((tangentAffineFamily k μ φ).coordinateChange (PolynomialCoordinateChange.extend
      (algebraMap k (DualNumber k)) (scalePlaneEquiv k a b))).ideal.map
        (splitDualCoefficients : Plane (DualNumber k) →+* DualNumber A) =
      (tangentAffineFamily k μ (scaleTangent k μ a b φ)).ideal.map splitDualCoefficients := by
    rw [AffineFamily.coordinateChange_ideal, Ideal.map_map,
      splitDualCoefficients_extend k (σ := Fin 2) (scalePlaneEquiv k a b),
      ← Ideal.map_map, tangentAffineFamily_splitIdeal, tangentAffineFamily_splitIdeal,
      mapDual_scalePlaneEquiv_idealOfHom]
  let e : Plane (DualNumber k) ≃+* DualNumber A := polynomialDualEquiv
  exact (Ideal.map_of_equiv e).symm.trans
    ((congrArg (Ideal.map e.symm.toRingHom) h).trans (Ideal.map_of_equiv e))

/-- Coordinate change of the named dual-number family conjugates its tangent map. -/
theorem namedTangentAffineFamily_coordinateChange_scale (φ : T) :
    (namedTangentAffineFamily k μ φ).coordinateChange (PolynomialCoordinateChange.extend
      (algebraMap k (DualNumber k)) (namedScalePlaneEquiv k a b)) =
      namedTangentAffineFamily k μ (scaleTangent k μ a b φ) := by
  apply AffineFamily.ext
  rw [AffineFamily.coordinateChange_ideal, namedTangentAffineFamily_ideal,
    namedTangentAffineFamily_ideal, Ideal.map_map, extend_namedScalePlaneEquiv_naming, ← Ideal.map_map]
  have h := congrArg AffineFamily.ideal (tangentAffineFamily_coordinateChange_scale k μ a b φ)
  rw [AffineFamily.coordinateChange_ideal] at h
  rw [h]

private theorem cast_namedTangentAffineFamily_coordinateChange_scale (φ : T) {n : ℕ}
    (h : μ.card = n) :
    (h ▸ namedTangentAffineFamily k μ φ : AffineFamily PlaneVar (DualNumber k) n).coordinateChange
        (PolynomialCoordinateChange.extend (algebraMap k (DualNumber k)) (namedScalePlaneEquiv k a b)) =
      (h ▸ namedTangentAffineFamily k μ (scaleTangent k μ a b φ) :
        AffineFamily PlaneVar (DualNumber k) n) := by
  subst n
  exact namedTangentAffineFamily_coordinateChange_scale k μ a b φ

end Ideal

section Graph

variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
variable (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)

/-- Simultaneous scaling on the ambient graph sends a diagram tangent to its
conjugate under the same torus element. -/
theorem globalGraphTangentFamilyPoint_torus (a b : kˣ) (φ : DiagramTangentFamily k D) :
    globalGraphTangentFamilyPoint k D hn hm h φ ≫
        coordinateChangeUnionAmbient hn hm (namedScalePlaneEquiv k a b) =
      globalGraphTangentFamilyPoint k D hn hm h (scaleTangentFamily k D a b φ) := by
  unfold globalGraphTangentFamilyPoint
  rw [coordinateChangeUnionAmbient_apply,
    cast_namedTangentAffineFamily_coordinateChange_scale k (D .left) a b (φ .left) h.1,
    cast_namedTangentAffineFamily_coordinateChange_scale k (D .right) a b (φ .right) h.2.1,
    cast_namedTangentAffineFamily_coordinateChange_scale k (D .output) a b (φ .output) h.2.2]
  rfl

/-- The torus action preserves lifts to the actual union graph closure. -/
theorem GlobalGraphTangentLifts.torus (a b : kˣ) {φ : DiagramTangentFamily k D}
    (hφ : GlobalGraphTangentLifts k D hn hm h φ) :
    GlobalGraphTangentLifts k D hn hm h (scaleTangentFamily k D a b φ) := by
  obtain ⟨p, hp⟩ := hφ
  refine ⟨p ≫ coordinateChangeUnionClosure hn hm (namedScalePlaneEquiv k a b), ?_⟩
  rw [Category.assoc, coordinateChangeUnionClosure_imageι, ← Category.assoc, hp,
    globalGraphTangentFamilyPoint_torus]

/-- Once graph tangents are identified with a linear subspace, their homogeneous
components also lift to the actual graph. -/
theorem GlobalGraphTangentLifts.degreeProject_of_mem_iff [Infinite k]
    (V : Submodule k (DiagramTangentFamily k D))
    (hV : ∀ ψ, ψ ∈ V ↔ GlobalGraphTangentLifts k D hn hm h ψ)
    (d : ℤ × ℤ) {φ : DiagramTangentFamily k D}
    (hφ : GlobalGraphTangentLifts k D hn hm h φ) :
    GlobalGraphTangentLifts k D hn hm h (tangentFamilyDegreeProject k D d φ) := by
  apply (hV _).mp
  refine tangentFamilyDegreeProject_mem_of_scaleTangentFamily_stable k D V ?_ d ((hV _).mpr hφ)
  exact fun a b ψ hψ => (hV _).mpr (GlobalGraphTangentLifts.torus k hn hm D h a b ((hV _).mp hψ))

end Graph

end QtSelection.Geometry.Replication
