import QtSelection.LR.Hive.Saturation.Maximizer
import QtSelection.LR.Hive.Saturation.RegularBoundary
import QtSelection.LR.Hive.Saturation.RegularReduction

/-!
# Reducing integral hive maximization to regular integral borders

The linear recovery cones for a unique maximizer remove the regularity
assumption on the border once integrality of the maximizer has been proved
at regular integral borders. This step uses two consecutive integral points
on a common recovery cone along an explicit regular boundary ray.
-/

namespace QtSelection.LR.Hive.Saturation

variable {n : ℕ}

/-- Pointwise inclusion of the integer labels as real labels. -/
def intCastLabels (n : ℕ) : (Vertex n → ℤ) →+ (Vertex n → ℝ) where
  toFun f p := (f p : ℝ)
  map_zero' := by funext p; exact Int.cast_zero
  map_add' f g := by funext p; exact Int.cast_add _ _

/-- The additive subgroup of real labelings with integer coordinates. -/
def integralLabels (n : ℕ) : AddSubgroup (Vertex n → ℝ) := (intCastLabels n).range

/-- A real hive with integral labels and prescribed integral boundary yields
an integer hive in the native fibre with the same labels. -/
theorem exists_integerFibre_labels_eq_of_integralLabels {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b)) (hIntegral : h.val.val ∈ integralLabels n) :
    ∃ g : Fibre b, ∀ p, (g.val.val p : ℝ) = h.val.val p := by
  obtain ⟨f, hf⟩ := hIntegral
  have hCast (p : Vertex n) : (f p : ℝ) = h.val.val p := congrFun hf p
  have hOrigin : f (Vertex.origin n) = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [hCast, h.val.apply_origin, Int.cast_zero]
  have hCompare (a b c d : Vertex n)
      (hle : h.val.val a + h.val.val b ≤ h.val.val c + h.val.val d) :
      f a + f b ≤ f c + f d := by
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_add, Int.cast_add, hCast, hCast, hCast, hCast]
    exact hle
  let g : IntegerHive n := ⟨f, hOrigin,
    ⟨fun j i hj hi ↦ hCompare _ _ _ _ (h.val.rhombusConcave.1 j i hj hi),
      fun j i hj hi ↦ hCompare _ _ _ _ (h.val.rhombusConcave.2.1 j i hj hi),
      fun j i hj hi ↦ hCompare _ _ _ _ (h.val.rhombusConcave.2.2 j i hj hi)⟩⟩
  refine ⟨⟨g, ?_⟩, hCast⟩
  ext i
  · apply Int.cast_injective (α := ℝ)
    rw [boundary_left, Int.cast_sub]
    change (f (Vertex.left n i.succ) : ℝ) - (f (Vertex.left n i.castSucc) : ℝ) = (b.1 i : ℝ)
    rw [hCast, hCast, ← boundary_left, h.property]
    rfl
  · apply Int.cast_injective (α := ℝ)
    rw [boundary_right, Int.cast_sub]
    change (f (Vertex.right n i.succ) : ℝ) - (f (Vertex.right n i.castSucc) : ℝ) = (b.2.1 i : ℝ)
    rw [hCast, hCast, ← boundary_right, h.property]
    rfl
  · apply Int.cast_injective (α := ℝ)
    rw [boundary_diagonal, Int.cast_sub]
    change (f (Vertex.diagonal n i.succ) : ℝ) - (f (Vertex.diagonal n i.castSucc) : ℝ) = (b.2.2 i : ℝ)
    rw [hCast, hCast, ← boundary_diagonal, h.property]
    rfl

theorem nonempty_integerFibre_of_integralLabels {b : HiveBoundary n ℤ}
    (h : Fibre (realBoundary b)) (hIntegral : h.val.val ∈ integralLabels n) : Nonempty (Fibre b) := by
  obtain ⟨g, _⟩ := exists_integerFibre_labels_eq_of_integralLabels h hIntegral
  exact ⟨g⟩

/-- It suffices to prove integrality of the unique maximizing labels on
the regular integral borders. This extends it to every integral border. -/
theorem maximizingLabels_mem_integralLabels_of_regular {w : Vertex n → ℝ}
    (hUnique : HasUniqueMaximizers w)
    (hRegular : ∀ c : HiveBoundary n ℤ, RegularBoundary c →
      ∀ hc : Nonempty (Fibre (realBoundary c)),
        maximizingLabels hUnique ⟨realBoundary c, hc⟩ ∈ integralLabels n)
    {b : HiveBoundary n ℤ} (hb : Nonempty (Fibre (realBoundary b))) :
    maximizingLabels hUnique ⟨realBoundary b, hb⟩ ∈ integralLabels n := by
  classical
  let f (x : HiveBoundary n ℝ) : Vertex n → ℝ :=
    if hx : Nonempty (Fibre x) then maximizingLabels hUnique ⟨x, hx⟩ else 0
  let D (S : OptimalSelection w) := recoveryDomain S.val
  let L (S : OptimalSelection w) := recoverHiveLabels S.val
  have hLinear (S : OptimalSelection w) (x : HiveBoundary n ℝ) (hx : x ∈ D S) :
      f x = L S x := by
    obtain ⟨h, _, _⟩ := max_of_mem_recoveryDomain S hx
    simp only [f, dite_eq_left (show Nonempty (Fibre x) from ⟨h⟩)]
    exact maximizingLabels_eq_recovery hUnique S hx
  let a := realBoundary (regularIntegralBoundary n)
  have hRay (k : ℕ) : realBoundary (regularBoundaryRay b k) = (k : ℝ) • realBoundary b + a :=
    realBoundary_regularBoundaryRay b k
  have hCover (k : ℕ) : ∃ S, (k : ℝ) • realBoundary b + a ∈ D S := by
    rw [← hRay]
    exact exists_mem_recoveryDomain hUnique ⟨_, nonempty_fibre_regularBoundaryRay hb k⟩
  have hInt (k : ℕ) : f ((k : ℝ) • realBoundary b + a) ∈ integralLabels n := by
    rw [← hRay]
    simp only [f, dite_eq_left (nonempty_fibre_regularBoundaryRay hb k)]
    exact hRegular _ (regularBoundary_regularBoundaryRay hb k) _
  have h := value_mem_addSubgroup_of_ray D L
    (fun S ↦ (isConvexPolyhedron_recoveryDomain S.val).convex)
    (fun S ↦ isClosed_recoveryDomain S.val)
    (fun S _ hx t ht ↦ smul_mem_recoveryDomain S.val hx t ht)
    f hLinear (realBoundary b) a hCover (integralLabels n) hInt
  simpa only [f, dite_eq_left hb] using h

end QtSelection.LR.Hive.Saturation
