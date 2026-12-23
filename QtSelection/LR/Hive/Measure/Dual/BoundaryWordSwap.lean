import QtSelection.LR.Hive.Measure.BoundaryWord
import QtSelection.LR.Hive.Measure.Dual.GridBoundary

/-!
# Boundary words of unreflected plane duals

One dual ray of density one is attached to each primal unit side edge.
Its side coordinate is the total of the primal exit densities preceding
that edge in the side word. Grouping coincident dual rays exchanges the
two letters of the original word.
-/

namespace QtSelection.LR.Hive.Measure.Inflation

open BoundaryWord

/-- Write the primal side word from integer exit densities at coordinates
zero through the given side length. -/
def exitWord : ℕ → (ℕ → ℕ) → List Step
  | 0, density => List.replicate (density 0) .horizontal
  | size + 1, density => List.replicate (density 0) .horizontal ++
      .vertical :: exitWord size (fun i => density (i + 1))

/-- The coordinate of the unreflected density-one dual ray coming from a
primal unit edge. The edges are indexed in the same direction as the side. -/
def dualRaySite {size : ℕ} (density : ℕ → ℕ) (edge : Fin size) : ℕ :=
  ∑ j ∈ Finset.range (edge.val + 1), density j

/-- The total density of all dual rays at a side coordinate. -/
def dualExitDensity (size : ℕ) (density : ℕ → ℕ) (site : ℕ) : ℕ :=
  (List.ofFn (dualRaySite (size := size) density)).count site

private def horizontalSites : List Step → List ℕ
  | [] => []
  | .horizontal :: word => 0 :: horizontalSites word
  | .vertical :: word => (horizontalSites word).map Nat.succ

private theorem horizontalSites_replicate_vertical (count : ℕ) (word : List Step) :
    horizontalSites (List.replicate count .vertical ++ word) =
      (horizontalSites word).map (fun i => count + i) := by
  induction count with
  | zero => simp
  | succ count ih =>
    simp only [List.replicate_succ, List.cons_append, horizontalSites, ih, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    omega

private theorem swapped_exitWord_data (size : ℕ) (density : ℕ → ℕ) :
    ((exitWord size density).map Step.swap).count .vertical =
      ∑ j ∈ Finset.range (size + 1), density j ∧
    horizontalSites ((exitWord size density).map Step.swap) =
      List.ofFn (dualRaySite (size := size) density) := by
  induction size generalizing density with
  | zero =>
    refine ⟨by simp [exitWord, Step.swap], ?_⟩
    simpa [exitWord, Step.swap, horizontalSites] using
      horizontalSites_replicate_vertical (density 0) []
  | succ size ih =>
    obtain ⟨hCount, hSites⟩ := ih (fun i => density (i + 1))
    constructor
    · simp only [exitWord, List.map_append, List.map_replicate, List.map_cons, Step.swap,
        List.count_append, List.count_replicate_self,
        List.count_cons_of_ne (show Step.horizontal ≠ .vertical from by decide), hCount,
        Finset.sum_range_succ']
      exact Nat.add_comm _ _
    · simp only [exitWord, List.map_append, List.map_replicate, List.map_cons, Step.swap,
        horizontalSites_replicate_vertical, horizontalSites, hSites, List.map_cons, List.map_ofFn]
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      change density 0 + (∑ j ∈ Finset.range (i.val + 1), density (j + 1)) =
        ∑ j ∈ Finset.range (i.val + 1 + 1), density j
      rw [Finset.sum_range_succ' density (i.val + 1)]
      exact Nat.add_comm _ _

private theorem exitWord_add_first_exit (size : ℕ) (density : ℕ → ℕ) :
    exitWord size (fun i => if i = 0 then density i + 1 else density i) =
      .horizontal :: exitWord size density := by
  cases size <;> simp [exitWord, List.replicate_succ]

private theorem recover_exitWord (word : List Step) :
    exitWord (word.count .vertical) (fun i => (horizontalSites word).count i) = word := by
  induction word with
  | nil => rfl
  | cons step word ih =>
    cases step with
    | horizontal =>
      have hDensity : (fun i => (horizontalSites (.horizontal :: word)).count i) =
          fun i => if i = 0 then (horizontalSites word).count i + 1
            else (horizontalSites word).count i := by
        funext i
        cases i <;> simp [horizontalSites]
      rw [List.count_cons_of_ne (show Step.horizontal ≠ .vertical from by decide),
        hDensity, exitWord_add_first_exit, ih]
    | vertical =>
      have hZero : ((horizontalSites word).map Nat.succ).count 0 = 0 := by
        apply List.count_eq_zero_of_not_mem
        simp
      have hSucc : (fun i => ((horizontalSites word).map Nat.succ).count (i + 1)) =
          fun i => (horizontalSites word).count i := by
        funext i
        exact List.count_map_of_injective _ Nat.succ Nat.succ_injective i
      rw [List.count_cons_self]
      simp only [horizontalSites, exitWord, hZero, List.replicate_zero, List.nil_append, hSucc, ih]

/-- The word of the dual exit densities on a side is the word of the primal exit
densities with the two letters exchanged. This holds for all nonnegative integral
exit densities. The dual rays are read on the unreflected side. -/
theorem unreflectedDual_exitWord (size : ℕ) (density : ℕ → ℕ) :
    exitWord (∑ j ∈ Finset.range (size + 1), density j) (dualExitDensity size density) =
      (exitWord size density).map Step.swap := by
  obtain ⟨hCount, hSites⟩ := swapped_exitWord_data size density
  have h := recover_exitWord ((exitWord size density).map Step.swap)
  rwa [hCount, hSites] at h

end QtSelection.LR.Hive.Measure.Inflation
