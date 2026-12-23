import QtSelection.LR.Hive.Fulton.General
import QtSelection.LR.Hive.Measure.Attachments
import QtSelection.LR.Hive.Measure.ExitMoments
import QtSelection.LR.Hive.Measure.FiniteCoordinates

/-!
# Attachment coordinates determine rigid lattice directions

The native attachment coordinates detect every signed balanced direction
supported on a rigid lattice measure. In particular, the dimension of the
active hive face is at most the number of attachments. This is the
attachment-coordinate injectivity underlying Angiuli–Bercovici Proposition
3.1, stated directly on the span of the lattice face.
-/

namespace QtSelection.LR.Hive.Measure

open Cone

variable {n : ℕ}

private theorem attachmentRead_fromLabels (f : Vertex n → ℝ) (a : AttachmentIndex n) :
    (LatticeDensities.fromLabels f).attachmentRead a = density f a.rayIndex := by
  rw [LatticeDensities.attachmentRead_eq_atIndex, LatticeDensities.fromLabels_atIndex]

namespace LatticeDensities

/-- Finite positive side-coordinate readings determine all exit densities. -/
theorem exits_eq_zero_of_attachmentRead_eq_zero {d : LatticeDensities ℝ}
    (hn : 0 < n) (hs : d.Supported n) (hb : d.Balanced n)
    (hz : ∀ a : AttachmentIndex n, d.attachmentRead a = 0) :
    d.exits = 0 := by
  apply d.exits_eq_zero_of_positive_coordinate_rays_zero hn hs hb
  · intro i hi hle
    have h := hz (.left, ⟨i - 1, by omega⟩)
    change d.leftExit (i - 1 + 1) = 0 at h
    simpa only [Nat.sub_add_cancel hi] using h
  · intro i hi hle
    have h := hz (.right, ⟨i - 1, by omega⟩)
    change d.rightExit (i - 1 + 1) = 0 at h
    simpa only [Nat.sub_add_cancel hi] using h
  · intro i hi
    have h := hz (.output, ⟨n - i - 1, by omega⟩)
    change d.diagonalExit (n - (n - i - 1 + 1)) = 0 at h
    have he : n - (n - i - 1 + 1) = i := by omega
    rwa [he] at h

end LatticeDensities

/-- Read signed directions only at the attachments that are present
in the base measure. -/
def attachmentDirectionMap (h : Hive n ℝ) :
    activeKernel (hiveConstraint n) h.val →ₗ[ℝ]
      ({a // a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n} → ℝ) :=
  LinearMap.pi fun a ↦
    ((LinearMap.proj a.val.rayIndex).comp (densityLinear n)).comp
      (activeKernel (hiveConstraint n) h.val).subtype

private theorem boundaryMap_eq_zero_of_attachment_directions_zero (hn : 0 < n)
    (f : Vertex n → ℝ)
    (hz : ∀ a : AttachmentIndex n, density f a.rayIndex = 0) :
    Hive.boundaryMap f = 0 := by
  have he := LatticeDensities.exits_eq_zero_of_attachmentRead_eq_zero hn
    (LatticeDensities.supported_fromLabels f) (LatticeDensities.balanced_fromLabels f)
    (fun a ↦ (attachmentRead_fromLabels f a).trans (hz a))
  have hZeroExits : (LatticeDensities.fromLabels (0 : Vertex n → ℝ)).exits = 0 := by
    change (leftRay (0 : Vertex n → ℝ), rightRay (0 : Vertex n → ℝ),
      diagonalRay (0 : Vertex n → ℝ)) = 0
    ext k <;> simp [leftRay, rightRay, diagonalRay, leftPart, rightPart, outputPart, valueAt]
  have hEq := exits_eq_iff_boundaryMap_eq.mp (he.trans hZeroExits.symm)
  change boundaryLinearMap n f = boundaryLinearMap n 0 at hEq
  rwa [map_zero] at hEq

/-- The attachment projection is injective on the directions of a
positive-size normalized hive with singleton real boundary fibre. -/
theorem attachmentDirectionMap_injective (hn : 0 < n) {h : Hive n ℝ}
    (hpos : h.val ∈ positiveHiveLabels n)
    (hu : Subsingleton (Fibre (boundary h))) :
    Function.Injective (attachmentDirectionMap h) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hs : f.val ∈ twoSidedDirections (positiveHiveLabels n) h.val := by
    rw [positiveHiveLabels, twoSidedDirections_halfspaceCone (hiveConstraint n) hpos]
    exact f.property
  obtain ⟨t, ht, hp, hm⟩ := hs
  have hv (a : AttachmentIndex n) : density f.val a.rayIndex = 0 := by
    classical
    by_cases ha : a ∈ (LatticeDensities.fromLabels h.val).attachmentIndices n
    · have he := congrFun (LinearMap.mem_ker.mp hf) ⟨a, ha⟩
      exact he
    · have haNonpos : (LatticeDensities.fromLabels h.val).attachmentRead a ≤ 0 :=
        le_of_not_gt (fun hh ↦ ha ((LatticeDensities.mem_attachmentIndices _ _).mpr hh))
      rw [attachmentRead_fromLabels] at haNonpos
      have hBase : density h.val a.rayIndex = 0 :=
        le_antisymm haNonpos (density_nonnegative hpos a.rayIndex)
      have hPlus := density_nonnegative hp a.rayIndex
      have hMinus := density_nonnegative hm a.rayIndex
      change 0 ≤ densityLinear n (h.val + t • f.val) a.rayIndex at hPlus
      change 0 ≤ densityLinear n (h.val - t • f.val) a.rayIndex at hMinus
      rw [map_add, map_smul] at hPlus
      rw [map_sub, map_smul] at hMinus
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, densityLinear_apply,
        hBase, zero_add, zero_sub] at hPlus hMinus
      exact (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hMinus) hPlus)).resolve_left ht.ne'
  have hBoundary := boundaryMap_eq_zero_of_attachment_directions_zero hn f.val hv
  have hSumBoundary : boundaryMap (h.val + t • f.val) = boundary h := by
    change boundaryLinearMap n (h.val + t • f.val) = boundaryLinearMap n h.val
    change boundaryLinearMap n f.val = 0 at hBoundary
    rw [map_add, map_smul, hBoundary, smul_zero, add_zero]
  obtain ⟨hPlusOrigin, hPlusConcave, _, _⟩ := mem_positiveHiveLabels_iff.mp hp
  let g : Fibre (boundary h) := ⟨⟨h.val + t • f.val, hPlusOrigin, hPlusConcave⟩, hSumBoundary⟩
  have he : h.val + t • f.val = h.val :=
    congrArg (fun x : Fibre (boundary h) ↦ x.val.val) (hu.elim g ⟨h, rfl⟩)
  have hSmul : t • f.val = 0 := add_left_cancel (he.trans (add_zero h.val).symm)
  exact Subtype.ext ((smul_eq_zero.mp hSmul).resolve_left ht.ne')

/-- Linear independence of lattice directions is preserved by retaining
only the densities at attachment points. -/
theorem linearIndependent_attachmentDirections {ι : Type*} (hn : 0 < n) {h : Hive n ℝ}
    (hpos : h.val ∈ positiveHiveLabels n) (hu : Subsingleton (Fibre (boundary h)))
    (v : ι → activeKernel (hiveConstraint n) h.val) (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (attachmentDirectionMap h ∘ v) :=
  hv.map' _ (LinearMap.ker_eq_bot.mpr (attachmentDirectionMap_injective hn hpos hu))

end QtSelection.LR.Hive.Measure
