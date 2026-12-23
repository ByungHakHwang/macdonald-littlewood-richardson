module

public import QtSelection.LR.Hive.Measure.ReconstructLabels
import Mathlib.Tactic.Abel

/-!
# The lattice measure dictionary

The input rays recover the boundary parts on the first two sides. The
second-direction interior-edge densities determine the remaining labels by
moving in increasing column order and in decreasing row order. Balance
determines the other densities from those same parameters.
-/

@[expose] public section

namespace QtSelection.LR.Hive.Measure

variable {n : ℕ} {R : Type*} [AddCommGroup R]

/-- The horizontal slack at `(j, i)` and the other three labels of the rhombus
determine the label at `(j + 1, i)`. -/
theorem valueAt_succ_column (f : Vertex n → R) (j i : ℕ) :
    valueAt f (j + 1) i = horizontalSlack f j i - valueAt f j i +
      valueAt f j (i - 1) + valueAt f (j + 1) (i + 1) := by
  unfold horizontalSlack
  abel

/-- The two sets of input boundary parts and the internal horizontal slacks
determine a labelling up to its value at the origin. -/
theorem eq_of_inputParts_of_horizontalSlacks {f g : Vertex n → R}
    (h₀ : f (Vertex.origin n) = g (Vertex.origin n))
    (hleft : ∀ i, 0 < i → i ≤ n → leftPart f i = leftPart g i)
    (hright : ∀ j, 0 < j → j ≤ n → rightPart f j = rightPart g j)
    (hslack : ∀ j i, j < i → i < n → horizontalSlack f j i = horizontalSlack g j i) : f = g := by
  have hleftLabel (i : ℕ) (hin : i ≤ n) : valueAt f 0 i = valueAt g 0 i := by
    induction i with
    | zero => simpa [valueAt_chart] using h₀
    | succ i ih =>
      have hi := ih (by omega)
      have hp := hleft (i + 1) (by omega) hin
      simp only [leftPart, ite_eq_left (show 0 < i + 1 ∧ i + 1 ≤ n from ⟨by omega, hin⟩),
        Nat.add_sub_cancel, hi] at hp
      exact sub_left_inj.mp hp
  have hrightLabel (j : ℕ) (hjn : j ≤ n) : valueAt f j n = valueAt g j n := by
    induction j with
    | zero => exact hleftLabel n le_rfl
    | succ j ih =>
      have hj := ih (by omega)
      have hp := hright (j + 1) (by omega) hjn
      simp only [rightPart, ite_eq_left (show 0 < j + 1 ∧ j + 1 ≤ n from ⟨by omega, hjn⟩),
        Nat.add_sub_cancel, hj] at hp
      exact sub_left_inj.mp hp
  have hlabels (j i : ℕ) (hji : j ≤ i) (hin : i ≤ n) : valueAt f j i = valueAt g j i := by
    induction j generalizing i with
    | zero => exact hleftLabel i hin
    | succ j ih =>
      refine Nat.decreasingInduction' (P := fun k => valueAt f (j + 1) k = valueAt g (j + 1) k)
        (fun k hkn hik ih' => ?_) hin (hrightLabel (j + 1) (hji.trans hin))
      rw [valueAt_succ_column f j k, valueAt_succ_column g j k, hslack j k (by omega) hkn,
        ih k (by omega) (by omega), ih (k - 1) (by omega) (by omega), ih']
  funext x
  rcases x with ⟨⟨⟨j, hj⟩, ⟨i, hi⟩⟩, hji⟩
  have hji' : j ≤ i := hji
  have hin : i ≤ n := by omega
  have h := hlabels j i hji' hin
  rw [valueAt_chart f hji' hin, valueAt_chart g hji' hin] at h
  exact h

/-- A normalized hive is uniquely recovered from its lattice measure.
Only the positive input ray indices and the internal horizontal densities
are needed for the reconstruction. -/
theorem eq_of_inputRays_of_horizontalDensities {f g : Vertex n → R}
    (h₀ : f (Vertex.origin n) = g (Vertex.origin n))
    (hleft : ∀ i, 0 < i → i ≤ n → leftRay f i = leftRay g i)
    (hright : ∀ i, 0 < i → i ≤ n → rightRay f i = rightRay g i)
    (hslack : ∀ j i, j < i → i < n → horizontalDensity f j i = horizontalDensity g j i) :
    f = g := by
  apply eq_of_inputParts_of_horizontalSlacks h₀
  · intro i hi hin
    have hn : 0 < n := hi.trans_le hin
    have hlast : leftPart f n = leftPart g n := by
      rw [← leftRay_last f hn, ← leftRay_last g hn]
      exact hleft n hn le_rfl
    rw [leftPart_eq_sum_rays f hi hin, leftPart_eq_sum_rays g hi hin, hlast]
    congr 1
    exact Finset.sum_congr rfl fun k hk =>
      hleft k (hi.trans_le (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le
  · intro i hi hin
    have hn : 0 < n := hi.trans_le hin
    have hlast : rightPart f n = rightPart g n := by
      rw [← rightRay_last f hn, ← rightRay_last g hn]
      exact hright n hn le_rfl
    rw [rightPart_eq_sum_rays f hi hin, rightPart_eq_sum_rays g hi hin, hlast]
    congr 1
    exact Finset.sum_congr rfl fun k hk =>
      hright k (hi.trans_le (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le
  · intro j i hji hin
    simpa [horizontalDensity, hji, hin.le, hin.ne] using hslack j i hji hin

/-- Raw densities on all six kinds of edges and rays. `Supported` specifies
the valid indices for a triangle of size `n`. -/
@[ext] structure LatticeDensities (R : Type*) where
  vertical : ℕ → ℕ → R
  horizontal : ℕ → ℕ → R
  diagonal : ℕ → ℕ → R
  leftExit : ℕ → R
  rightExit : ℕ → R
  diagonalExit : ℕ → R

namespace LatticeDensities

/-- All absent edges and rays have zero density, including the normalized
second-direction ray at the origin. -/
structure Supported (d : LatticeDensities R) (n : ℕ) : Prop where
  vertical_zero : ∀ j i, ¬ (j ≤ i ∧ i < n) → d.vertical j i = 0
  horizontal_zero : ∀ j i, ¬ (j < i ∧ i ≤ n) → d.horizontal j i = 0
  diagonal_zero : ∀ j i, ¬ (j ≤ i ∧ i < n) → d.diagonal j i = 0
  leftExit_zero : ∀ i, n < i → d.leftExit i = 0
  rightExit_zero : ∀ i, n < i → d.rightExit i = 0
  diagonalExit_zero : ∀ i, n < i → d.diagonalExit i = 0
  diagonalExit_origin : d.diagonalExit 0 = 0

/-- First-direction outgoing minus incoming density. -/
def flux₁ (d : LatticeDensities R) (n j i : ℕ) : R :=
  d.vertical j i + (if i = n then d.rightExit j else 0) -
    (if 0 < i then d.vertical j (i - 1) else 0)

/-- Second-direction outgoing minus incoming density. -/
def flux₂ (d : LatticeDensities R) (j i : ℕ) : R :=
  d.horizontal j i + (if j = i then d.diagonalExit i else 0) -
    (if 0 < j then d.horizontal (j - 1) i else 0)

/-- Third-direction outgoing minus incoming density. -/
def flux₃ (d : LatticeDensities R) (j i : ℕ) : R :=
  (if 0 < j then d.diagonal (j - 1) (i - 1) else 0) +
    (if j = 0 then d.leftExit i else 0) - d.diagonal j i

/-- Equality of the three oriented fluxes at all lattice vertices. -/
def Balanced (d : LatticeDensities R) (n : ℕ) : Prop :=
  ∀ j i, j ≤ i → i ≤ n → d.flux₁ n j i = d.flux₂ j i ∧ d.flux₂ j i = d.flux₃ j i

instance : Zero (LatticeDensities R) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance : Sub (LatticeDensities R) where
  sub d e := ⟨d.vertical - e.vertical, d.horizontal - e.horizontal, d.diagonal - e.diagonal,
    d.leftExit - e.leftExit, d.rightExit - e.rightExit, d.diagonalExit - e.diagonalExit⟩

@[simp] theorem vertical_sub (d e : LatticeDensities R) (j i : ℕ) :
    (d - e).vertical j i = d.vertical j i - e.vertical j i := rfl
@[simp] theorem horizontal_sub (d e : LatticeDensities R) (j i : ℕ) :
    (d - e).horizontal j i = d.horizontal j i - e.horizontal j i := rfl
@[simp] theorem diagonal_sub (d e : LatticeDensities R) (j i : ℕ) :
    (d - e).diagonal j i = d.diagonal j i - e.diagonal j i := rfl
@[simp] theorem leftExit_sub (d e : LatticeDensities R) (i : ℕ) :
    (d - e).leftExit i = d.leftExit i - e.leftExit i := rfl
@[simp] theorem rightExit_sub (d e : LatticeDensities R) (i : ℕ) :
    (d - e).rightExit i = d.rightExit i - e.rightExit i := rfl
@[simp] theorem diagonalExit_sub (d e : LatticeDensities R) (i : ℕ) :
    (d - e).diagonalExit i = d.diagonalExit i - e.diagonalExit i := rfl

theorem Supported.sub {d e : LatticeDensities R} (hd : d.Supported n) (he : e.Supported n) :
    (d - e).Supported n where
  vertical_zero j i h := by simp [hd.vertical_zero j i h, he.vertical_zero j i h]
  horizontal_zero j i h := by simp [hd.horizontal_zero j i h, he.horizontal_zero j i h]
  diagonal_zero j i h := by simp [hd.diagonal_zero j i h, he.diagonal_zero j i h]
  leftExit_zero i h := by simp [hd.leftExit_zero i h, he.leftExit_zero i h]
  rightExit_zero i h := by simp [hd.rightExit_zero i h, he.rightExit_zero i h]
  diagonalExit_zero i h := by simp [hd.diagonalExit_zero i h, he.diagonalExit_zero i h]
  diagonalExit_origin := by simp [hd.diagonalExit_origin, he.diagonalExit_origin]

private theorem flux₁_sub (d e : LatticeDensities R) (n j i : ℕ) :
    (d - e).flux₁ n j i = d.flux₁ n j i - e.flux₁ n j i := by
  simp only [flux₁, vertical_sub, rightExit_sub]
  split_ifs <;> abel

private theorem flux₂_sub (d e : LatticeDensities R) (j i : ℕ) :
    (d - e).flux₂ j i = d.flux₂ j i - e.flux₂ j i := by
  simp only [flux₂, horizontal_sub, diagonalExit_sub]
  split_ifs <;> abel

private theorem flux₃_sub (d e : LatticeDensities R) (j i : ℕ) :
    (d - e).flux₃ j i = d.flux₃ j i - e.flux₃ j i := by
  simp only [flux₃, diagonal_sub, leftExit_sub]
  split_ifs <;> abel

theorem Balanced.sub {d e : LatticeDensities R} (hd : d.Balanced n) (he : e.Balanced n) :
    (d - e).Balanced n := by
  intro j i hji hin
  rw [flux₁_sub, flux₂_sub, flux₃_sub, (hd j i hji hin).1, (hd j i hji hin).2,
    (he j i hji hin).1, (he j i hji hin).2]
  exact ⟨rfl, rfl⟩

/-- The raw density data defined by a hive labelling. -/
def fromLabels (f : Vertex n → R) : LatticeDensities R where
  vertical := verticalDensity f
  horizontal := horizontalDensity f
  diagonal := diagonalDensity f
  leftExit := leftRay f
  rightExit := rightRay f
  diagonalExit := diagonalRay f

theorem supported_fromLabels (f : Vertex n → R) : (fromLabels f).Supported n where
  vertical_zero j i h := by simp [fromLabels, verticalDensity, h]
  horizontal_zero j i h := by simp [fromLabels, horizontalDensity, h]
  diagonal_zero j i h := by simp [fromLabels, diagonalDensity, h]
  leftExit_zero i h := by
    have h₀ : i ≠ 0 := by omega
    have h₁ : ¬ i + 1 ≤ n := by omega
    simp [fromLabels, leftRay, leftPart, h₀, h.not_ge, h₁]
  rightExit_zero i h := by
    have h₀ : i ≠ 0 := by omega
    have h₁ : ¬ i + 1 ≤ n := by omega
    simp [fromLabels, rightRay, rightPart, h₀, h.not_ge, h₁]
  diagonalExit_zero i h := by
    have h₀ : i ≠ 0 := by omega
    have h₁ : ¬ i + 1 ≤ n := by omega
    simp [fromLabels, diagonalRay, outputPart, h₀, h.not_ge, h₁]
  diagonalExit_origin := by simp [fromLabels, diagonalRay]

theorem balanced_fromLabels (f : Vertex n → R) : (fromLabels f).Balanced n :=
  fun _ _ hji hin => Measure.balanced f hji hin

/-- A supported balanced density with zero input rays at positive indices
and zero internal horizontal densities has zero density everywhere. -/
theorem eq_zero_of_inputRays_of_internalHorizontal {d : LatticeDensities R}
    (hd : d.Supported n) (hb : d.Balanced n)
    (hleft : ∀ i, 0 < i → i ≤ n → d.leftExit i = 0)
    (hright : ∀ i, 0 < i → i ≤ n → d.rightExit i = 0)
    (hhor : ∀ j i, j < i → i < n → d.horizontal j i = 0) : d = 0 := by
  have hOrigin : d.flux₂ 0 0 = 0 := by
    simp [flux₂, hd.horizontal_zero 0 0 (by omega), hd.diagonalExit_origin]
  have hInterior {j i : ℕ} (hji : j < i) (hin : i < n) : d.flux₂ j i = 0 := by
    rw [flux₂, hhor j i hji hin, ite_eq_right hji.ne, add_zero]
    by_cases hj : 0 < j
    · rw [ite_eq_left hj, hhor _ _ (by omega) hin, sub_zero]
    · rw [ite_eq_right hj, sub_zero]
  have hOffDiag (j i : ℕ) (hji : j < i) (hin : i < n) : d.diagonal j i = 0 := by
    have hz := (hb j i hji.le hin.le).2.symm.trans (hInterior hji hin)
    induction j generalizing i with
    | zero =>
      simpa [flux₃, hleft i hji hin.le] using hz
    | succ j ih =>
      have hprev := ih (i - 1) (by omega) (by omega)
        ((hb j (i - 1) (by omega) (by omega)).2.symm.trans (hInterior (by omega) (by omega)))
      simpa [flux₃, Nat.add_sub_cancel, hprev] using hz
  have hRightFlux (j : ℕ) (hjn : j ≤ n) :
      d.flux₁ n j n = 0 ∧ d.flux₂ j n = 0 ∧ d.flux₃ j n = 0 := by
    obtain ⟨h₁, h₂⟩ := hb j n hjn le_rfl
    rcases lt_or_eq_of_le hjn with hjn | rfl
    · have hOut := hd.diagonal_zero j n (by omega)
      have h₃ : d.flux₃ j n = 0 := by
        by_cases hj : 0 < j
        · have hIn := hOffDiag (j - 1) (n - 1) (by omega) (by omega)
          simp [flux₃, hj, Nat.ne_of_gt hj, hIn, hOut]
        · have hleft' := hleft n (by omega) le_rfl
          simp [flux₃, hj, hleft', hOut]
      exact ⟨(h₁.trans h₂).trans h₃, h₂.trans h₃, h₃⟩
    · have h₁' : d.flux₁ j j j = 0 := by
        by_cases hj : 0 < j
        · simp [flux₁, hj, hd.vertical_zero j j (by omega),
            hd.vertical_zero j (j - 1) (by omega), hright j hj le_rfl]
        · have hj0 : j = 0 := by omega
          subst j
          exact h₁.trans hOrigin
      exact ⟨h₁', h₁.symm.trans h₁', h₂.symm.trans (h₁.symm.trans h₁')⟩
  have hLeftVert (i : ℕ) (hin : i < n) : d.vertical 0 i = 0 := by
    induction i with
    | zero =>
      have hz := (hb 0 0 le_rfl (by omega)).1.trans hOrigin
      simpa [flux₁, hin.ne] using hz
    | succ i ih =>
      have hz := (hb 0 (i + 1) (by omega) hin.le).1.trans (hInterior (by omega) hin)
      simpa [flux₁, hin.ne, ih (by omega)] using hz
  have hVert (j i : ℕ) : d.vertical j i = 0 := by
    by_cases h : j ≤ i ∧ i < n
    · by_cases hj : 0 < j
      · have hn : 0 < n := by omega
        have hBase : d.vertical j (n - 1) = 0 := by
          have hz := (hRightFlux j (by omega)).1
          simpa [flux₁, hd.vertical_zero j n (by omega), hright j hj (by omega), hn] using hz
        refine Nat.decreasingInduction' (P := fun k => d.vertical j k = 0)
          (fun k hk hik hnext => ?_) (by omega) hBase
        have hk' : k + 1 < n := by omega
        have hji : j < k + 1 := by omega
        have hz := (hb j (k + 1) hji.le hk'.le).1.trans (hInterior hji hk')
        simpa [flux₁, hk'.ne, hnext] using hz
      · have hj0 : j = 0 := by omega
        exact hj0 ▸ hLeftVert i h.2
    · exact hd.vertical_zero j i h
  have hTopHor (j : ℕ) (hjn : j < n) : d.horizontal j n = 0 := by
    induction j with
    | zero =>
      have hz := (hRightFlux 0 hjn.le).2.1
      simpa [flux₂, hjn.ne] using hz
    | succ j ih =>
      have hz := (hRightFlux (j + 1) hjn.le).2.1
      simpa [flux₂, hjn.ne, ih (by omega)] using hz
  have hHor (j i : ℕ) : d.horizontal j i = 0 := by
    by_cases h : j < i ∧ i ≤ n
    · rcases lt_or_eq_of_le h.2 with hin | rfl
      · exact hhor j i h.1 hin
      · exact hTopHor j h.1
    · exact hd.horizontal_zero j i h
  have hDiagFlux (i : ℕ) (hin : i ≤ n) : d.flux₁ n i i = 0 := by
    rcases lt_or_eq_of_le hin with hin | rfl
    · simp [flux₁, hVert, hin.ne]
    · exact (hRightFlux i le_rfl).1
  have hDiagDensity (i : ℕ) (hin : i ≤ n) : d.diagonal i i = 0 := by
    refine Nat.decreasingInduction' (P := fun k => d.diagonal k k = 0) (fun k hk _ hnext => ?_)
      hin (hd.diagonal_zero n n (by omega))
    obtain ⟨h₁, h₂⟩ := hb (k + 1) (k + 1) le_rfl (by omega)
    have hz := (h₁.trans h₂).symm.trans (hDiagFlux (k + 1) (by omega))
    simpa [flux₃, hnext] using hz
  have hDiag (j i : ℕ) : d.diagonal j i = 0 := by
    by_cases h : j ≤ i ∧ i < n
    · rcases lt_or_eq_of_le h.1 with hji | rfl
      · exact hOffDiag j i hji h.2
      · exact hDiagDensity j h.2.le
    · exact hd.diagonal_zero j i h
  have hL0 : d.leftExit 0 = 0 := by
    have hz := (hb 0 0 le_rfl (Nat.zero_le _)).2.symm.trans hOrigin
    simpa [flux₃, hDiag] using hz
  have hR0 : d.rightExit 0 = 0 := by
    have hz := (hRightFlux 0 (Nat.zero_le _)).1
    simpa [flux₁, hVert] using hz
  apply LatticeDensities.ext
  · exact funext fun j => funext fun i => hVert j i
  · exact funext fun j => funext fun i => hHor j i
  · exact funext fun j => funext fun i => hDiag j i
  · funext i
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
    · exact hL0
    · exact if hin : i ≤ n then hleft i hi hin else hd.leftExit_zero i (by omega)
  · funext i
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi
    · exact hR0
    · exact if hin : i ≤ n then hright i hi hin else hd.rightExit_zero i (by omega)
  · funext i
    change d.diagonalExit i = 0
    by_cases hin : i ≤ n
    · have hz := (hb i i le_rfl hin).1.symm.trans (hDiagFlux i hin)
      simpa [flux₂, hHor] using hz
    · exact hd.diagonalExit_zero i (by omega)

/-- The two positive-index input ray families and the internal horizontal
densities are coordinates for supported balanced density data. -/
theorem ext_of_inputRays_of_internalHorizontal {d e : LatticeDensities R}
    (hd : d.Supported n) (he : e.Supported n) (bd : d.Balanced n) (be : e.Balanced n)
    (hleft : ∀ i, 0 < i → i ≤ n → d.leftExit i = e.leftExit i)
    (hright : ∀ i, 0 < i → i ≤ n → d.rightExit i = e.rightExit i)
    (hhor : ∀ j i, j < i → i < n → d.horizontal j i = e.horizontal j i) : d = e := by
  have hz := eq_zero_of_inputRays_of_internalHorizontal (hd.sub he) (bd.sub be)
    (fun i hi hin => sub_eq_zero.mpr (hleft i hi hin))
    (fun i hi hin => sub_eq_zero.mpr (hright i hi hin))
    (fun j i hji hin => sub_eq_zero.mpr (hhor j i hji hin))
  apply LatticeDensities.ext
  · exact funext fun j => funext fun i => sub_eq_zero.mp (congrArg (fun x => x.vertical j i) hz)
  · exact funext fun j => funext fun i => sub_eq_zero.mp (congrArg (fun x => x.horizontal j i) hz)
  · exact funext fun j => funext fun i => sub_eq_zero.mp (congrArg (fun x => x.diagonal j i) hz)
  · exact funext fun i => sub_eq_zero.mp (congrArg (fun x => x.leftExit i) hz)
  · exact funext fun i => sub_eq_zero.mp (congrArg (fun x => x.rightExit i) hz)
  · exact funext fun i => sub_eq_zero.mp (congrArg (fun x => x.diagonalExit i) hz)

/-- Reconstruct labels over the same additive group as the density data. -/
def reconstruct (n : ℕ) (d : LatticeDensities R) : Vertex n → R :=
  reconstructLabels n (raySuffixPart n d.leftExit) (raySuffixPart n d.rightExit) d.horizontal

@[simp] theorem reconstruct_origin (d : LatticeDensities R) :
    d.reconstruct n (Vertex.origin n) = 0 := reconstructLabels_origin _ _ _ _

private theorem leftExit_fromLabels_reconstruct (d : LatticeDensities R) {i : ℕ}
    (hi : 0 < i) (hin : i ≤ n) : (fromLabels (d.reconstruct n)).leftExit i = d.leftExit i := by
  let l := raySuffixPart n d.leftExit
  let r := raySuffixPart n d.rightExit
  let f := reconstructLabels n l r d.horizontal
  have hcurrent : leftPart f i = l i := leftPart_reconstructLabels n l r d.horizontal hi hin
  have hnext : leftPart f (i + 1) = l (i + 1) := by
    by_cases h : i + 1 ≤ n
    · exact leftPart_reconstructLabels n l r d.horizontal (by omega) h
    · have hi' : i = n := by omega
      simp [leftPart, l, hi']
  change leftRay f i = d.leftExit i
  rw [leftRay, ite_eq_right (Nat.ne_of_gt hi), hcurrent, hnext]
  exact raySuffixPart_sub_succ n d.leftExit hin

private theorem rightExit_fromLabels_reconstruct (d : LatticeDensities R) {i : ℕ}
    (hi : 0 < i) (hin : i ≤ n) : (fromLabels (d.reconstruct n)).rightExit i = d.rightExit i := by
  let l := raySuffixPart n d.leftExit
  let r := raySuffixPart n d.rightExit
  let f := reconstructLabels n l r d.horizontal
  have hcurrent : rightPart f i = r i := rightPart_reconstructLabels n l r d.horizontal hi hin
  have hnext : rightPart f (i + 1) = r (i + 1) := by
    by_cases h : i + 1 ≤ n
    · exact rightPart_reconstructLabels n l r d.horizontal (by omega) h
    · have hi' : i = n := by omega
      simp [rightPart, r, hi']
  change rightRay f i = d.rightExit i
  rw [rightRay, ite_eq_right (Nat.ne_of_gt hi), hcurrent, hnext]
  exact raySuffixPart_sub_succ n d.rightExit hin

/-- Every supported balanced lattice density is the measure of its
reconstructed normalized labels. The argument works over `ℤ` and `ℝ`. -/
theorem fromLabels_reconstruct (d : LatticeDensities R) (hs : d.Supported n) (hb : d.Balanced n) :
    fromLabels (d.reconstruct n) = d := by
  apply ext_of_inputRays_of_internalHorizontal (supported_fromLabels _) hs (balanced_fromLabels _) hb
  · exact fun _ => leftExit_fromLabels_reconstruct d
  · exact fun _ => rightExit_fromLabels_reconstruct d
  · intro j i hji hin
    simp only [fromLabels, horizontalDensity, hji, hin.le, hin.ne, and_self, ite_true, ite_false]
    exact horizontalSlack_reconstructLabels _ _ _ _ hji hin

theorem reconstruct_fromLabels (f : Vertex n → R) (h₀ : f (Vertex.origin n) = 0) :
    (fromLabels f).reconstruct n = f := by
  have h := fromLabels_reconstruct (fromLabels f) (supported_fromLabels f) (balanced_fromLabels f)
  refine eq_of_inputRays_of_horizontalDensities (by simp [h₀]) ?_ ?_ ?_
  · exact fun i _ _ => congrArg (fun x => x.leftExit i) h
  · exact fun i _ _ => congrArg (fun x => x.rightExit i) h
  · exact fun j i _ _ => congrArg (fun x => x.horizontal j i) h

/-- Reversible lattice-measure dictionary for normalized labels and
supported balanced densities, before imposing nonnegativity. -/
def normalizedLabelsEquiv (n : ℕ) (R : Type*) [AddCommGroup R] :
    {f : Vertex n → R // f (Vertex.origin n) = 0} ≃
      {d : LatticeDensities R // d.Supported n ∧ d.Balanced n} where
  toFun f := ⟨fromLabels f.val, supported_fromLabels _, balanced_fromLabels _⟩
  invFun d := ⟨d.val.reconstruct n, reconstruct_origin _⟩
  left_inv f := Subtype.ext (reconstruct_fromLabels f.val f.property)
  right_inv d := Subtype.ext (fromLabels_reconstruct d.val d.property.1 d.property.2)

variable {S : Type*} [AddCommGroup S]

/-- Apply the same additive map to all bounded edges and exterior rays. -/
def map (φ : R →+ S) (d : LatticeDensities R) : LatticeDensities S where
  vertical j i := φ (d.vertical j i)
  horizontal j i := φ (d.horizontal j i)
  diagonal j i := φ (d.diagonal j i)
  leftExit i := φ (d.leftExit i)
  rightExit i := φ (d.rightExit i)
  diagonalExit i := φ (d.diagonalExit i)

end LatticeDensities

end QtSelection.LR.Hive.Measure
