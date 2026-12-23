import QtSelection.LR.Hive.Measure.Dual.StableVertices

/-!
# Supporting-line incidences of interior dual segments

When a dual triangle vertex is on the closed dual segment of a rhombus,
its supporting affine plane touches both vertices of the primal shared
side. The two contact equalities persist along the full active kernel.
They determine the same dual supporting line after the deformation.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open Saturation Cone

variable {n : ℕ} {f g : Vertex n → ℝ}

/-- Both shared vertices lie in the up triangle of the rhombus. -/
theorem sharedVertices_mem_left (r : RhombusIndex n) :
    (rhombusSharedVertices r).1 ∈ triangleVertices (rhombusTriangles r).1 ∧
      (rhombusSharedVertices r).2 ∈ triangleVertices (rhombusTriangles r).1 := by
  rcases r with (_ | (_ | _)) <;> simp [rhombusSharedVertices, triangleVertices]

/-- Both shared vertices lie in the down triangle of the rhombus. -/
theorem sharedVertices_mem_right (r : RhombusIndex n) :
    (rhombusSharedVertices r).1 ∈ triangleVertices (rhombusTriangles r).2 ∧
      (rhombusSharedVertices r).2 ∈ triangleVertices (rhombusTriangles r).2 := by
  rcases r with (⟨⟨j, i⟩, hji⟩ | (⟨⟨j, i⟩, hji⟩ | ⟨⟨⟨j, i⟩, hji⟩, hN⟩)) <;>
    simp only [rhombusSharedVertices, triangleVertices, rhombusTriangles,
      Finset.mem_insert, Finset.mem_singleton]
  · exact ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩

/-- Take a linear combination of affine labels in coefficient coordinates. -/
def affineBlend (a b : AffineLabel) (α β : ℝ) : AffineLabel :=
  ⟨α * a.deltaJ + β * b.deltaJ, α * a.deltaI + β * b.deltaI,
    α * a.intercept + β * b.intercept⟩

theorem affineBlend_atVertex (a b : AffineLabel) (α β : ℝ) (p : Vertex n) :
    (affineBlend a b α β).atVertex p = α * a.atVertex p + β * b.atVertex p := by
  simp only [affineBlend, AffineLabel.atVertex]
  ring

/-- Supporting affine labels with the same gradient and contact with the hive agree. -/
theorem supportedAffine_eq_of_same_gradient (a b : AffineLabel)
    (hJ : a.deltaJ = b.deltaJ) (hI : a.deltaI = b.deltaI)
    (ha : ∀ p : Vertex n, f p ≤ a.atVertex p) (hb : ∀ p : Vertex n, f p ≤ b.atVertex p)
    (pa pb : Vertex n) (hpa : a.atVertex pa = f pa) (hpb : b.atVertex pb = f pb) :
    a = b := by
  have h₁ := hb pa
  have h₂ := ha pb
  rw [← hpa] at h₁
  rw [← hpb] at h₂
  apply AffineLabel.ext hJ hI
  simp only [AffineLabel.atVertex, hJ, hI] at h₁ h₂
  linarith only [h₁, h₂]

end QtSelection.LR.Hive.Measure.Inflation
