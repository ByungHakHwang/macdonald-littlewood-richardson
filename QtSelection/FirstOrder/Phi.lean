import QtSelection.LR.Schur
import QtSelection.Upstream.TauCeti.MurnaghanNakayama
import Mathlib.Tactic.Ring

/-!
# The first-order integer coefficients

The homogeneous Schur coordinate model uses Littlewood–Richardson coefficients
for multiplication and signed rim hooks for multiplication by a power sum.
Transposing the signed rim-hook matrix implements its Hall adjoint. This gives
the finite integer formula for the first-order integers `Φ_r`. Their identification with
the derivative of Macdonald structure constants uses the deformed scalar product.
-/

namespace QtSelection.FirstOrder

open YoungDiagram

noncomputable section

/-- The Littlewood–Richardson coefficient of a homogeneous Schur product. -/
def lrCoeff {d e : ℕ} (lam : d.Partition) (μ : e.Partition) (ν : (d + e).Partition) : ℤ :=
  LR.coefficient (ofPartition lam) (ofPartition μ) (ofPartition ν)

/-- The signed coefficient for adding a rim hook of size `r`. -/
def rimSign (r : ℕ) {d e : ℕ} (upper : e.Partition) (lower : d.Partition) : ℤ :=
  open scoped Classical in
  if d + r = e ∧ (ofPartition upper).IsRimHook (ofPartition lower) then
    (-1) ^ (ofPartition upper).rimHookHeight (ofPartition lower)
  else 0

theorem rimSign_eq_zero_of_size_ne {r d e : ℕ} {upper : e.Partition} {lower : d.Partition}
    (h : d + r ≠ e) : rimSign r upper lower = 0 := by
  simp [rimSign, h]

/-- The signed coefficient matrix recovers the Murnaghan–Nakayama expansion
of multiplication by a power sum in each finite alphabet. -/
theorem powerSum_mul_schur_eq_rimSign (N : ℕ) {d r : ℕ} (hr : 0 < r)
    (τ : d.Partition) :
    MvPolynomial.psum (Fin N) ℤ r * TauCeti.diagramSchurPoly N ℤ (ofPartition τ) =
      ∑ μ : (d + r).Partition,
        rimSign r μ τ • TauCeti.diagramSchurPoly N ℤ (ofPartition μ) := by
  classical
  have h := TauCeti.psum_mul_diagramSchurPoly (R := ℤ) (N := N) (ofPartition τ) hr
  rw [card_ofPartition] at h
  rw [h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro μ _
  by_cases hμ : (ofPartition μ).IsRimHook (ofPartition τ)
  · simp [rimSign, hμ, zsmul_eq_mul]
  · simp [rimSign, hμ]

/-- The `κ,θ` matrix entry of `p_r p_r^⊥` on homogeneous Schur coordinates. -/
def rimGram (r : ℕ) {d : ℕ} (κ θ : d.Partition) : ℤ :=
  ∑ τ : (d - r).Partition, rimSign r κ τ * rimSign r θ τ

/-- Restrict the rim-hook Gram matrix to the strict dominance-lower entries. -/
def lowerGram (r : ℕ) {d : ℕ} (κ θ : d.Partition) : ℤ :=
  open scoped Classical in
  if TauCeti.StrictlyDominates κ θ then rimGram r κ θ else 0

/-- The first-order integer `Φ_r(lam, μ; ν)`, defined by the rim-hook formula. -/
def phi (r : ℕ) {d e : ℕ} (lam : d.Partition) (μ : e.Partition) (ν : (d + e).Partition) : ℤ :=
  if r = 0 then 0
  else (∑ θ, lowerGram r lam θ * lrCoeff θ μ ν) +
    (∑ θ, lowerGram r μ θ * lrCoeff lam θ ν) -
    ∑ κ, lrCoeff lam μ κ * lowerGram r κ ν

@[simp] theorem phi_zero {d e : ℕ} (lam : d.Partition) (μ : e.Partition)
    (ν : (d + e).Partition) : phi 0 lam μ ν = 0 := by
  simp [phi]

/-- There is no first-order term when dominance rules out every matrix entry
in the three summands of the formula. -/
theorem phi_eq_zero_of_no_strictDominance (r : ℕ) {d e : ℕ}
    (lam : d.Partition) (μ : e.Partition) (ν : (d + e).Partition)
    (hlam : ∀ θ, ¬ TauCeti.StrictlyDominates lam θ)
    (hμ : ∀ θ, ¬ TauCeti.StrictlyDominates μ θ)
    (hν : ∀ κ, ¬ TauCeti.StrictlyDominates κ ν) :
    phi r lam μ ν = 0 := by
  have hd {n : ℕ} (κ θ : n.Partition) (h : ¬ TauCeti.StrictlyDominates κ θ) :
      lowerGram r κ θ = 0 := by
    rw [lowerGram, ite_eq_right h]
  simp [phi, hd lam _ (hlam _), hd μ _ (hμ _), hd _ ν (hν _)]

private theorem not_strictlyDominates_partitionOne (κ θ : Nat.Partition 1) :
    ¬ TauCeti.StrictlyDominates κ θ := by
  intro h
  apply (TauCeti.strictlyDominates_iff.mp h).2
  apply Nat.Partition.ext
  simp

/-- The coefficient of the top-row output in the degree-one by degree-one
product has zero first-order term. -/
theorem phi_eq_zero_of_one_one_row (r : ℕ) (lam μ : Nat.Partition 1) :
    phi r lam μ (Nat.Partition.indiscrete 2) = 0 := by
  apply phi_eq_zero_of_no_strictDominance
  · exact not_strictlyDominates_partitionOne lam
  · exact not_strictlyDominates_partitionOne μ
  · intro κ h
    obtain ⟨hdom, hne⟩ := TauCeti.strictlyDominates_iff.mp h
    exact hne (TauCeti.dominates_indiscrete_iff.mp hdom)

theorem phi_eq_zero_of_gt {r d e : ℕ} (h : d + e < r)
    (lam : d.Partition) (μ : e.Partition) (ν : (d + e).Partition) : phi r lam μ ν = 0 := by
  have hzero {n : ℕ} (hn : n < r) (κ θ : n.Partition) : lowerGram r κ θ = 0 := by
    classical
    unfold lowerGram
    split
    · simp [rimGram, rimSign_eq_zero_of_size_ne (by omega : n - r + r ≠ n)]
    · rfl
  simp [phi, hzero (show d < r by omega), hzero (show e < r by omega), hzero h]

/-- The same formula on diagrams, with zero outside the homogeneous degree condition. -/
def diagramPhi (r : ℕ) (lam μ ν : YoungDiagram) : ℤ :=
  if h : ν.card = lam.card + μ.card then
    phi r (lam.toPartition rfl) (μ.toPartition rfl) (ν.toPartition h)
  else 0

theorem diagramPhi_eq_phi (r : ℕ) {d e : ℕ} (lam μ ν : YoungDiagram)
    (hlam : lam.card = d) (hμ : μ.card = e) (hν : ν.card = d + e) :
    diagramPhi r lam μ ν = phi r (lam.toPartition hlam) (μ.toPartition hμ) (ν.toPartition hν) := by
  subst d
  subst e
  rw [diagramPhi, dite_eq_left hν]

@[simp] theorem diagramPhi_ofPartition (r : ℕ) {d e : ℕ}
    (lam : d.Partition) (μ : e.Partition) (ν : (d + e).Partition) :
    diagramPhi r (ofPartition lam) (ofPartition μ) (ofPartition ν) = phi r lam μ ν := by
  simp only [diagramPhi_eq_phi r _ _ _ (card_ofPartition lam) (card_ofPartition μ)
    (card_ofPartition ν), toPartition_ofPartition]

theorem diagramPhi_one_one_row (r : ℕ) (lam μ : Nat.Partition 1) :
    diagramPhi r (ofPartition lam) (ofPartition μ)
      (ofPartition (Nat.Partition.indiscrete 2)) = 0 := by
  simpa using phi_eq_zero_of_one_one_row r lam μ

@[simp] theorem diagramPhi_zero (lam μ ν : YoungDiagram) :
    diagramPhi 0 lam μ ν = 0 := by
  simp [diagramPhi]

theorem diagramPhi_eq_zero_of_gt {r : ℕ} {lam μ ν : YoungDiagram} (h : ν.card < r) :
    diagramPhi r lam μ ν = 0 := by
  unfold diagramPhi
  split
  · rename_i hsize
    exact phi_eq_zero_of_gt (hsize ▸ h) _ _ _
  · rfl

/-- The first-order integer table has finite support bounded by the output degree. -/
def diagramPhiTable (lam μ ν : YoungDiagram) : ℕ →₀ ℤ :=
  Finsupp.onFinset (Finset.range (ν.card + 1)) (fun r => diagramPhi r lam μ ν) (by
    intro r hr
    apply Finset.mem_range.mpr
    by_contra! h
    exact hr (diagramPhi_eq_zero_of_gt (by omega)))

@[simp] theorem diagramPhiTable_apply (lam μ ν : YoungDiagram) (r : ℕ) :
    diagramPhiTable lam μ ν r = diagramPhi r lam μ ν := by
  rw [diagramPhiTable, Finsupp.onFinset_apply]

end

end QtSelection.FirstOrder
