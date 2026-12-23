import QtSelection.Geometry.Replication.Tangent
import QtSelection.Geometry.MonomialTangent.Degrees

/-!
# Bidegrees and the first tangent summand

The tangent summand for the residue `r` consists of the horizontal
`x^r` multiples of the original pullback maps. A bidegree `(u,v)`
in this summand becomes `(Nu+r,v)`.
-/

noncomputable section

namespace QtSelection.Geometry.Replication

open MvPolynomial MonomialTangent

variable (k : Type*) [CommRing k] (μ : YoungDiagram) {N : ℕ} (hN : 0 < N)

local notation "μₙ" => stretch N μ
local notation "A" => Plane k
local notation "I" => diagramIdeal k μ
local notation "Iₙ" => diagramIdeal k μₙ
local notation "T" => I →ₗ[A] (A ⧸ I)
local notation "Tₙ" => Iₙ →ₗ[A] (A ⧸ Iₙ)
local notation "x" => (X (0 : Fin 2) : A)

/-- Pulling back a row generator gives the corresponding stretched row generator. -/
theorem horizontalMap_rowGenerator (i : GeneratorRow μ) :
    horizontalMap k N (rowGenerator k μ i : A) =
      (rowGenerator k μₙ (stretchGeneratorRow μ hN i) : A) := by
  change horizontalMap k N (rowPolynomial k (diagramRowLengths μ) i) =
    rowPolynomial k (diagramRowLengths μₙ) (stretchGeneratorRow μ hN i)
  simp [rowPolynomial, diagramRowLengths, ← pow_mul]

theorem degreeTarget_stretch_iff (r : Fin N) (u v : ℤ) (i : GeneratorRow μ)
    (c : StandardCell μ) :
    DegreeTarget μₙ ((N : ℤ) * u + (r.val : ℤ)) v
      (stretchGeneratorRow μ hN i) (residueCellEquiv μ hN (r, c)) ↔
    DegreeTarget μ u v i c := by
  simp only [DegreeTarget, residueCellEquiv_val, rowLen_stretch,
    stretchGeneratorRow_val, Nat.cast_add, Nat.cast_mul]
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨?_, hv⟩
    apply mul_left_cancel₀ (show (N : ℤ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hN))
    rw [mul_add]
    apply add_right_cancel (b := (r.val : ℤ))
    rw [hc]
    ring
  · rintro ⟨hc, hv⟩
    refine ⟨?_, hv⟩
    rw [hc]
    ring

variable [IsDomain k]

/-- On the residue-`r` summand, the equivalence shifts the horizontal degree by `Nu+r`. -/
theorem tangentResidueEquiv_single_mem_homogeneousSector (r : Fin N) (u v : ℤ) (φ : T) :
    tangentResidueEquiv k μ hN (Pi.single r φ) ∈
      homogeneousSector k μₙ ((N : ℤ) * u + (r.val : ℤ)) v ↔
    φ ∈ homogeneousSector k μ u v := by
  constructor
  · intro hφ
    apply (mem_homogeneousSector k μ u v φ).mpr
    intro i c hc
    have h := (mem_homogeneousSector k μₙ _ _ _).mp hφ
      (stretchGeneratorRow μ hN i) (residueCellEquiv μ hN (r, c))
      (fun ht => hc ((degreeTarget_stretch_iff μ hN r u v i c).mp ht))
    rwa [tangentResidueEquiv_rowGenerator, quotientCoefficients_residue,
      Pi.single_eq_same] at h
  · intro hφ
    apply (mem_homogeneousSector k μₙ _ _ _).mpr
    intro i c hc
    obtain ⟨i, rfl⟩ := (stretchGeneratorRow μ hN).surjective i
    obtain ⟨⟨s, c⟩, rfl⟩ := (residueCellEquiv μ hN).surjective c
    rw [tangentResidueEquiv_rowGenerator, quotientCoefficients_residue]
    by_cases h : s = r
    · subst s
      rw [Pi.single_eq_same]
      exact (mem_homogeneousSector k μ u v φ).mp hφ i c
        (fun ht => hc ((degreeTarget_stretch_iff μ hN r u v i c).mpr ht))
    · rw [Pi.single_eq_of_ne h, LinearMap.zero_apply, map_zero, Pi.zero_apply]

/-- The image of one summand, evaluated on a stretched row generator. -/
theorem tangentResidueEquiv_single_rowGenerator (r : Fin N) (φ : T) (i : GeneratorRow μ) :
    tangentResidueEquiv k μ hN (Pi.single r φ)
      (rowGenerator k μₙ (stretchGeneratorRow μ hN i)) =
    x ^ (r : ℕ) • horizontalQuotientMap k N μ (φ (rowGenerator k μ i)) := by
  rw [tangentResidueEquiv_rowGenerator]
  have h : (fun e => Pi.single (M := fun _ : Fin N => T) r φ e (rowGenerator k μ i)) =
      Pi.single r (φ (rowGenerator k μ i)) := by
    funext e
    by_cases he : e = r
    · subst e
      simp
    · simp [he]
  rw [h, quotientResidueEquiv_single]

/-- Pullback of an ambient tangent map gives the residue-zero summand. -/
def tangentPullback : T →ₗ[k] Tₙ :=
  (tangentResidueEquiv k μ hN).toLinearMap.comp (LinearMap.single k (fun _ : Fin N => T) ⟨0, hN⟩)

@[simp] theorem tangentPullback_rowGenerator (φ : T) (i : GeneratorRow μ) :
    tangentPullback k μ hN φ (rowGenerator k μₙ (stretchGeneratorRow μ hN i)) =
      horizontalQuotientMap k N μ (φ (rowGenerator k μ i)) := by
  change tangentResidueEquiv k μ hN (Pi.single ⟨0, hN⟩ φ) _ = _
  rw [tangentResidueEquiv_single_rowGenerator]
  simp

/-- Every residue summand is the corresponding horizontal multiple of a pullback. -/
theorem tangentResidueEquiv_single (r : Fin N) (φ : T) :
    tangentResidueEquiv k μ hN (Pi.single r φ) = x ^ (r : ℕ) • tangentPullback k μ hN φ := by
  apply hom_ext_rows k μₙ
  intro i
  obtain ⟨i, rfl⟩ := (stretchGeneratorRow μ hN).surjective i
  rw [tangentResidueEquiv_single_rowGenerator, LinearMap.smul_apply, tangentPullback_rowGenerator]

end QtSelection.Geometry.Replication
