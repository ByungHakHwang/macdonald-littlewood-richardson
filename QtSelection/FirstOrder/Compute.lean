import QtSelection.FirstOrder.Phi
import QtSelection.LR.Compute

/-!
# Executable first-order integers

The computation sums over partitions of the required degrees. It uses
bounded row tests for rim hooks and finite tableau enumeration for
Littlewood–Richardson coefficients.
-/

namespace QtSelection.FirstOrder

open YoungDiagram

private def IsBoundedRimHook (upper lower : YoungDiagram) : Prop :=
  lower.cells ⊆ upper.cells ∧ lower.cells ≠ upper.cells ∧
    (∀ a b i : Fin (upper.colLen 0), a ≤ i → i ≤ b →
      lower.rowLen a < upper.rowLen a → lower.rowLen b < upper.rowLen b →
      lower.rowLen i < upper.rowLen i) ∧
    (∀ i : Fin (upper.colLen 0), lower.rowLen i < upper.rowLen i →
      lower.rowLen (i.val + 1) < upper.rowLen (i.val + 1) →
      upper.rowLen (i.val + 1) = lower.rowLen i + 1)

private instance (upper lower : YoungDiagram) : Decidable (IsBoundedRimHook upper lower) := by
  unfold IsBoundedRimHook
  infer_instance

private theorem row_lt_height_of_rowLen_lt {upper lower : YoungDiagram} {i : ℕ}
    (h : lower.rowLen i < upper.rowLen i) : i < upper.colLen 0 :=
  YoungDiagram.lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr ((Nat.zero_le _).trans_lt h) :
    (i, 0) ∈ upper)

private theorem boundedRimHook_iff (upper lower : YoungDiagram) :
    IsBoundedRimHook upper lower ↔ upper.IsRimHook lower := by
  constructor
  · rintro ⟨hle, hne, hconnected, hsucc⟩
    refine ⟨cells_subset_iff.mp hle, fun he => hne (congrArg YoungDiagram.cells he), ⟨?_⟩, ?_⟩
    · intro a ha b hb i hi
      have haPos := row_lt_height_of_rowLen_lt ha
      have hbPos := row_lt_height_of_rowLen_lt hb
      have hiPos := hi.2.trans_lt hbPos
      exact hconnected ⟨a, haPos⟩ ⟨b, hbPos⟩ ⟨i, hiPos⟩ hi.1 hi.2 ha hb
    · intro i hi hi'
      exact hsucc ⟨i, row_lt_height_of_rowLen_lt hi⟩ hi hi'
  · intro h
    refine ⟨cells_subset_iff.mpr h.le, fun he => h.ne (YoungDiagram.ext he), ?_, ?_⟩
    · intro a b i hai hib ha hb
      exact h.ordConnected.out' ha hb ⟨hai, hib⟩
    · intro i hi hi'
      exact h.rowLen_succ i hi hi'

/-- Test both the change in degree and the rim-hook conditions to compute its sign. -/
def computeRimSign (r : ℕ) {d e : ℕ} (upper : e.Partition) (lower : d.Partition) : ℤ :=
  if d + r = e ∧ IsBoundedRimHook (ofPartition upper) (ofPartition lower) then
    (-1) ^ (ofPartition upper).rimHookHeight (ofPartition lower)
  else 0

theorem computeRimSign_eq (r : ℕ) {d e : ℕ} (upper : e.Partition) (lower : d.Partition) :
    computeRimSign r upper lower = rimSign r upper lower := by
  have hTest : (d + r = e ∧ IsBoundedRimHook (ofPartition upper) (ofPartition lower)) ↔
      (d + r = e ∧ (ofPartition upper).IsRimHook (ofPartition lower)) :=
    and_congr_right fun _ => boundedRimHook_iff _ _
  unfold computeRimSign rimSign
  by_cases h : d + r = e ∧ IsBoundedRimHook (ofPartition upper) (ofPartition lower)
  · rw [ite_eq_left h, ite_eq_left (hTest.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hp => h (hTest.mpr hp))]

/-- The rim-hook expansion of the Hall Gram coefficient in fixed degree. -/
def computeRimGram (r : ℕ) {d : ℕ} (κ θ : d.Partition) : ℤ :=
  ∑ τ : (d - r).Partition, computeRimSign r κ τ * computeRimSign r θ τ

theorem computeRimGram_eq (r : ℕ) {d : ℕ} (κ θ : d.Partition) :
    computeRimGram r κ θ = rimGram r κ θ := by
  simp only [computeRimGram, rimGram, computeRimSign_eq]

/-- Retain only the entries strictly below the source in dominance order. -/
def computeLowerGram (r : ℕ) {d : ℕ} (κ θ : d.Partition) : ℤ :=
  if TauCeti.StrictlyDominates κ θ then computeRimGram r κ θ else 0

theorem computeLowerGram_eq (r : ℕ) {d : ℕ} (κ θ : d.Partition) :
    computeLowerGram r κ θ = lowerGram r κ θ := by
  simp only [computeLowerGram, lowerGram, computeRimGram_eq]

private def computeLRCoeff {d e : ℕ} (lam : d.Partition) (μ : e.Partition)
    (ν : (d + e).Partition) : ℤ :=
  LR.computeCoefficient (ofPartition lam) (ofPartition μ) (ofPartition ν)

private theorem computeLRCoeff_eq {d e : ℕ} (lam : d.Partition) (μ : e.Partition)
    (ν : (d + e).Partition) : computeLRCoeff lam μ ν = lrCoeff lam μ ν := by
  simp only [computeLRCoeff, LR.computeCoefficient_eq, lrCoeff]

/-- Compute the integer first-order coefficient on partitions. -/
def computePhi (r : ℕ) {d e : ℕ} (lam : d.Partition) (μ : e.Partition)
    (ν : (d + e).Partition) : ℤ :=
  if r = 0 ∨ d + e < r then 0
  else (∑ θ, computeLowerGram r lam θ * computeLRCoeff θ μ ν) +
    (∑ θ, computeLowerGram r μ θ * computeLRCoeff lam θ ν) -
    ∑ κ, computeLRCoeff lam μ κ * computeLowerGram r κ ν

theorem computePhi_eq (r : ℕ) {d e : ℕ} (lam : d.Partition) (μ : e.Partition)
    (ν : (d + e).Partition) : computePhi r lam μ ν = phi r lam μ ν := by
  by_cases hzero : r = 0
  · simp [computePhi, hzero]
  · by_cases hsize : d + e < r
    · rw [computePhi, ite_eq_left (Or.inr hsize), phi_eq_zero_of_gt hsize]
    · simp only [computePhi, phi, hzero, hsize, or_self, ite_false, computeLowerGram_eq,
        computeLRCoeff_eq]

/-- Compute the first-order coefficient on diagrams, returning zero for unmatched degrees. -/
def computeDiagramPhi (r : ℕ) (lam μ ν : YoungDiagram) : ℤ :=
  if h : ν.card = lam.card + μ.card then
    computePhi r (lam.toPartition rfl) (μ.toPartition rfl) (ν.toPartition h)
  else 0

/-- The executable integer agrees with the first-order coefficient `diagramPhi`. -/
@[simp] theorem computeDiagramPhi_eq (r : ℕ) (lam μ ν : YoungDiagram) :
    computeDiagramPhi r lam μ ν = diagramPhi r lam μ ν := by
  unfold computeDiagramPhi diagramPhi
  split_ifs
  · apply computePhi_eq
  · rfl

end QtSelection.FirstOrder
