import QtSelection.Geometry.Polygraph.FinalArrangementCyclic
import QtSelection.Geometry.Polygraph.FinalArrangementDegree
import QtSelection.Geometry.Polygraph.HorizontalDegreeModule

/-!
# The degreewise kernel of the last arrangement cut
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

variable (K : Type*) [Field K] (ι κ : Type*)

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => horizontalDegreeModule K ι κ
local notation "x" => originalHorizontalCoordinate K ι κ
local notation "J" => fun i : ι ↦ (Ideal.span ({x i} : Set A))

/-- The horizontal piece of the principal cut inside the polygraph. -/
def principalArrangementDegree (i : ι) (d : ℕ) : Submodule V A :=
  ((J i : Submodule A A).restrictScalars V) ⊓ H d

/-- The principal cut introduces no kernel in horizontal degree zero. -/
theorem principalArrangementDegree_zero (i : ι) :
    principalArrangementDegree K ι κ i 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha.1
  have h := (mem_horizontalDegreeModule K ι κ 0 a).mp ha.2
  change coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight 0 a = a at h
  rw [← hb, coordinateRingHomogeneousComponent_mul_originalHorizontalCoordinate_eq_zero K κ
    horizontalDegreeWeight 0 i b (by decide)] at h
  rw [Submodule.mem_bot]
  exact hb.symm.trans h.symm

/-- The principal cut is stable under all horizontal projections. -/
theorem horizontalDegreeProjection_mem_principalArrangement (i : ι) (d : ℕ) (a : A)
    (ha : a ∈ J i) : horizontalDegreeProjection K ι κ d a ∈ J i := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  change coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight d (b * x i) ∈ J i
  cases d with
  | zero =>
    rw [coordinateRingHomogeneousComponent_mul_originalHorizontalCoordinate_eq_zero K κ
      horizontalDegreeWeight 0 i b (by decide)]
    exact (J i).zero_mem
  | succ d =>
    have h : d + 1 = d + horizontalDegreeWeight false := rfl
    rw [h, coordinateRingHomogeneousComponent_mul_originalHorizontalCoordinate]
    exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩

/-- The degree shift identifies each horizontal piece of the whole
polygraph with the next degree of the principal cut. -/
def mulOriginalHorizontalDegreeEquiv (i : ι) (d : ℕ) :
    H d ≃ₗ[V] principalArrangementDegree K ι κ i (d + 1) := by
  let e := mulOriginalHorizontalEquiv K ι κ i
  let f := ((J i : Submodule A A).restrictScalars V).subtype.comp
    (e.toLinearMap.comp (H d).subtype)
  have hf (a : H d) : f a = a.val * x i := rfl
  have hDeg (a : H d) : f a ∈ principalArrangementDegree K ι κ i (d + 1) := by
    refine ⟨(e a.val).property, ?_⟩
    change f a ∈ horizontalDegreeModule K ι κ (d + 1)
    rw [hf, mem_horizontalDegreeModule, horizontalDegreeProjection_apply]
    exact (isHomogeneous_mul_originalHorizontalCoordinate_iff K κ horizontalDegreeWeight d i a.val).mpr
      ((mem_horizontalDegreeModule K ι κ d a.val).mp a.property)
  refine LinearEquiv.ofBijective (f.codRestrict _ hDeg) ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have he : f a = f b :=
      congrArg (fun p : principalArrangementDegree K ι κ i (d + 1) ↦ p.val) hab
    exact e.injective (Subtype.ext he)
  · intro a
    obtain ⟨b, hb⟩ := e.surjective ⟨a.val, a.property.1⟩
    have he : b * x i = a.val := congrArg Subtype.val hb
    have hdeg : b ∈ H d := by
      rw [mem_horizontalDegreeModule, horizontalDegreeProjection_apply]
      apply (isHomogeneous_mul_originalHorizontalCoordinate_iff K κ horizontalDegreeWeight d i b).mp
      rw [he]
      exact (mem_horizontalDegreeModule K ι κ (d + 1) a.val).mp a.property.2
    exact ⟨⟨b, hdeg⟩, Subtype.ext he⟩

@[simp]
theorem mulOriginalHorizontalDegreeEquiv_apply (i : ι) (d : ℕ) (a : H d) :
    (mulOriginalHorizontalDegreeEquiv K ι κ i d a).val = a.val * x i :=
  rfl

open RankTwo (prefixArrangementIdeal)

/-- At each degree, the arranged ideals in the principal cut pull back to
the cyclic relabeling of the smaller original prefix. -/
theorem prefixArrangementIdeal_comap_mulOriginalHorizontalDegreeEquiv (n l m r k d : ℕ)
    (hr : r ≤ n + 1) :
    let A' := CoordinateRing K (Fin (n + 1)) (Fin l)
    let V' := VerticalRing K (Fin (n + 1))
    let D := horizontalDegreeModule K (Fin (n + 1)) (Fin l) d
    ((prefixArrangementIdeal K (n + 1) l m r k : Submodule A' A').restrictScalars V').comap
      ((principalArrangementDegree K (Fin (n + 1)) (Fin l) 0 (d + 1)).subtype.comp
        (mulOriginalHorizontalDegreeEquiv K (Fin (n + 1)) (Fin l) 0 d).toLinearMap) =
      ((Ideal.map (originalRelabelEquiv K (Fin l) (finRotate (n + 1))).toRingHom
        (prefixArrangementIdeal K (n + 1) l m (r - 1) k) : Submodule A' A').restrictScalars V').comap
        D.subtype := by
  dsimp only
  ext a
  change a.val * originalHorizontalCoordinate K (Fin (n + 1)) (Fin l) 0 ∈
    prefixArrangementIdeal K (n + 1) l m r k ↔ _
  rw [← Ideal.mem_colon_span_singleton, prefixArrangementIdeal_colon_zero K n l m r k hr]
  rfl

end QtSelection.Geometry.Polygraph
