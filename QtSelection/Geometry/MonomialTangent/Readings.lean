module

public import QtSelection.Diagram
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Readings at the rows of a monomial diagram

For a degree `(-j,l)`, a reading is a scalar on each row. The adjacent
relations propagate a reading to the next row when its target survives
multiplication by the vertical variable. The rows where the target is
standard but this vertical multiple vanishes are the free sites.
-/

@[expose] public section

namespace QtSelection

/-- The last row in a column determines the leg of each cell in it. -/
theorem cell_leg_iff_rowLen_bounds (μ : YoungDiagram) (i j l : ℕ) :
    μ.rowLen (i + l + 1) ≤ j ∧ j < μ.rowLen (i + l) ↔
      (i, j) ∈ μ ∧ leg μ (i, j) = l := by
  have hRow (r : ℕ) : j < μ.rowLen r ↔ r < μ.colLen j :=
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  simp only [← not_lt, hRow, YoungDiagram.mem_iff_lt_colLen, leg]
  omega

end QtSelection

namespace QtSelection.Geometry.MonomialTangent

/-- The shifted target monomial of row `i` is standard. -/
def Eligible (μ : YoungDiagram) (j l i : ℕ) : Prop :=
  j ≤ μ.rowLen i ∧ μ.rowLen i - j < μ.rowLen (i + l)

/-- The vertical multiple of the shifted target monomial is still standard. -/
def Link (μ : YoungDiagram) (j l i : ℕ) : Prop :=
  j ≤ μ.rowLen i ∧ μ.rowLen i - j < μ.rowLen (i + l + 1)

/-- At a site the shifted target is standard and its vertical multiple vanishes. -/
def Site (μ : YoungDiagram) (j l i : ℕ) : Prop :=
  Eligible μ j l i ∧ ¬ Link μ j l i

instance (μ : YoungDiagram) (j l i : ℕ) : Decidable (Eligible μ j l i) := by
  unfold Eligible
  infer_instance

instance (μ : YoungDiagram) (j l i : ℕ) : Decidable (Link μ j l i) := by
  unfold Link
  infer_instance

instance (μ : YoungDiagram) (j l i : ℕ) : Decidable (Site μ j l i) := by
  unfold Site
  infer_instance

theorem Link.eligible {μ : YoungDiagram} {j l i : ℕ} (h : Link μ j l i) :
    Eligible μ j l i :=
  ⟨h.1, h.2.trans_le (μ.rowLen_anti _ _ (Nat.le_succ _))⟩

theorem Link.next_eligible {μ : YoungDiagram} {j l i : ℕ}
    (h : Link μ j l i) (hw : j ≤ μ.rowLen (i + 1)) :
    Eligible μ j l (i + 1) := by
  have hle := Nat.sub_le_sub_right (μ.rowLen_anti i (i + 1) (Nat.le_succ i)) j
  refine ⟨hw, hle.trans_lt ?_⟩
  simpa only [Nat.add_right_comm i 1 l] using h.2

theorem Eligible.lt_height {μ : YoungDiagram} {j l i : ℕ} (h : Eligible μ j l i) :
    i < μ.colLen 0 := by
  apply (rowLen_pos_iff_lt_height μ i).mp
  exact (Nat.zero_le _).trans_lt
    (h.2.trans_le (μ.rowLen_anti _ _ (Nat.le_add_right _ _)))

instance (μ : YoungDiagram) (j l : ℕ) : Fintype {i : ℕ // Site μ j l i} :=
  Fintype.ofFinset ((Finset.range (μ.colLen 0)).filter (Site μ j l)) (by
    intro i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.1.lt_height, h⟩⟩)

variable (k : Type*) [Semiring k]

/-- Reading assignments satisfying the zero conditions and all adjacent equalities. -/
def readingSubmodule (μ : YoungDiagram) (j l : ℕ) : Submodule k (ℕ → k) where
  carrier := {f | (∀ i, ¬ Eligible μ j l i → f i = 0) ∧ (∀ i, Link μ j l i → f i = f (i + 1))}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' {f g} hf hg := by
    obtain ⟨hf₀, hf₁⟩ := hf
    obtain ⟨hg₀, hg₁⟩ := hg
    exact ⟨fun i hi => by simp [Pi.add_apply, hf₀ i hi, hg₀ i hi],
      fun i hi => by simp only [Pi.add_apply, hf₁ i hi, hg₁ i hi]⟩
  smul_mem' r f hf := by
    obtain ⟨hf₀, hf₁⟩ := hf
    exact ⟨fun i hi => by simp [Pi.smul_apply, hf₀ i hi],
      fun i hi => by simp only [Pi.smul_apply, hf₁ i hi]⟩

theorem reading_zero_off_eligible {μ : YoungDiagram} {j l : ℕ}
    (f : readingSubmodule k μ j l) {i : ℕ} (hi : ¬ Eligible μ j l i) :
    f.1 i = 0 :=
  f.2.1 i hi

theorem reading_eq_next {μ : YoungDiagram} {j l : ℕ}
    (f : readingSubmodule k μ j l) {i : ℕ} (hi : Link μ j l i) :
    f.1 i = f.1 (i + 1) :=
  f.2.2 i hi

/-- Restriction of the row readings to the free sites. -/
def restrictReadings (μ : YoungDiagram) (j l : ℕ) :
    readingSubmodule k μ j l →ₗ[k] ({i : ℕ // Site μ j l i} → k) :=
  LinearMap.funLeft k k Subtype.val ∘ₗ (readingSubmodule k μ j l).subtype

/-- The finite downward recursion for reading from the next row when linked. -/
def fillReadings {μ : YoungDiagram} {j l : ℕ}
    (f : {i : ℕ // Site μ j l i} → k) : ℕ → ℕ → k
  | 0, _ => 0
  | n + 1, i =>
    if hi : Site μ j l i then f ⟨i, hi⟩
    else if Link μ j l i then fillReadings f n (i + 1)
    else 0

private theorem height_sub_eq_succ {μ : YoungDiagram} {i : ℕ} (h : i < μ.colLen 0) :
    μ.colLen 0 - i = (μ.colLen 0 - (i + 1)) + 1 := by omega

/-- Extend site values by the adjacent relations towards earlier rows. -/
def extendReadings (μ : YoungDiagram) (j l : ℕ) (f : {i : ℕ // Site μ j l i} → k) :
    readingSubmodule k μ j l := by
  refine ⟨fun i => fillReadings k f (μ.colLen 0 - i) i, ?_, ?_⟩
  · intro i hi
    change fillReadings k f (μ.colLen 0 - i) i = 0
    have hs : ¬ Site μ j l i := fun h => hi h.1
    have hl : ¬ Link μ j l i := fun h => hi h.eligible
    cases hn : μ.colLen 0 - i with
    | zero => rw [fillReadings]
    | succ n => rw [fillReadings, dite_eq_right hs, ite_eq_right hl]
  · intro i hi
    change fillReadings k f (μ.colLen 0 - i) i =
      fillReadings k f (μ.colLen 0 - (i + 1)) (i + 1)
    have hs : ¬ Site μ j l i := fun h => h.2 hi
    have hheight := hi.eligible.lt_height
    have hmeasure : μ.colLen 0 - i = (μ.colLen 0 - (i + 1)) + 1 := by omega
    conv_lhs => rw [hmeasure]
    simp [fillReadings, hs, hi]

@[simp] theorem extendReadings_at_site (μ : YoungDiagram) (j l : ℕ)
    (f : {i : ℕ // Site μ j l i} → k) (i : {i : ℕ // Site μ j l i}) :
    (extendReadings k μ j l f).1 i.1 = f i := by
  change fillReadings k f (μ.colLen 0 - i.1) i.1 = _
  rw [height_sub_eq_succ i.2.1.lt_height]
  simp [fillReadings, i.2]

/-- A consistent reading assignment is determined by its values at the sites. -/
theorem restrictReadings_injective (μ : YoungDiagram) (j l : ℕ) :
    Function.Injective (restrictReadings k μ j l) := by
  intro f g h
  apply Subtype.ext
  funext i
  suffices ∀ n i : ℕ, μ.colLen 0 - i = n → f.1 i = g.1 i from this _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hm
    by_cases he : Eligible μ j l i
    · by_cases hl : Link μ j l i
      · rw [reading_eq_next k f hl, reading_eq_next k g hl]
        apply ih (μ.colLen 0 - (i + 1)) _ _ rfl
        have ht := he.lt_height
        omega
      · exact congrFun h ⟨i, he, hl⟩
    · rw [reading_zero_off_eligible k f he, reading_zero_off_eligible k g he]

/-- The free site coordinates describe the full space of consistent reading assignments. -/
def readingsEquivSites (μ : YoungDiagram) (j l : ℕ) :
    readingSubmodule k μ j l ≃ₗ[k] ({i : ℕ // Site μ j l i} → k) where
  toLinearMap := restrictReadings k μ j l
  invFun := extendReadings k μ j l
  left_inv f := by
    apply restrictReadings_injective k μ j l
    funext i
    exact extendReadings_at_site k μ j l (restrictReadings k μ j l f) i
  right_inv f := funext (extendReadings_at_site k μ j l f)

@[simp] theorem readingsEquivSites_apply (μ : YoungDiagram) (j l : ℕ)
    (f : readingSubmodule k μ j l) (i : {i : ℕ // Site μ j l i}) :
    readingsEquivSites k μ j l f i = f.1 i.1 :=
  rfl

@[simp] theorem readingsEquivSites_symm_apply (μ : YoungDiagram) (j l : ℕ)
    (f : {i : ℕ // Site μ j l i} → k) :
    (readingsEquivSites k μ j l).symm f = extendReadings k μ j l f :=
  rfl

/-- The hook cell at a free row is at column `rowLen i - j`. -/
theorem site_iff_hook_cell (μ : YoungDiagram) {j l i : ℕ} (hj : 0 < j) :
    Site μ j l i ↔
      (i, μ.rowLen i - j) ∈ μ ∧ hook μ (i, μ.rowLen i - j) = (j - 1, l) := by
  let c := μ.rowLen i - j
  have hs := cell_leg_iff_rowLen_bounds μ i c l
  constructor
  · rintro ⟨⟨hw, hupper⟩, hn⟩
    have hlower : μ.rowLen (i + l + 1) ≤ c :=
      Nat.le_of_not_gt fun h => hn ⟨hw, h⟩
    obtain ⟨hc, hleg⟩ := hs.mp ⟨hlower, hupper⟩
    refine ⟨hc, Prod.ext ?_ hleg⟩
    change μ.rowLen i - (c + 1) = j - 1
    dsimp [c]
    omega
  · rintro ⟨hc, hhook⟩
    have hleg : leg μ (i, c) = l := congrArg Prod.snd hhook
    have harm : arm μ (i, c) = j - 1 := congrArg Prod.fst hhook
    have hw' : arm μ (i, c) + (c + 1) = μ.rowLen i := arm_add_column hc
    rw [harm] at hw'
    have hw : j ≤ μ.rowLen i := by omega
    obtain ⟨hlower, hupper⟩ := hs.mpr ⟨hc, hleg⟩
    exact ⟨⟨hw, hupper⟩, fun h => (Nat.not_lt_of_ge hlower) h.2⟩

private theorem hook_column_eq (μ : YoungDiagram) {i c j l : ℕ} (hj : 0 < j)
    (hc : (i, c) ∈ μ) (hh : hook μ (i, c) = (j - 1, l)) :
    c = μ.rowLen i - j := by
  have harm : arm μ (i, c) = j - 1 := congrArg Prod.fst hh
  have hsum := arm_add_column hc
  omega

/-- Free sites biject with cells having arm `j - 1` and leg `l`. -/
def sitesEquivHookCells (μ : YoungDiagram) (j l : ℕ) (hj : 0 < j) :
    {i : ℕ // Site μ j l i} ≃
      {c : ℕ × ℕ // c ∈ μ ∧ hook μ c = (j - 1, l)} where
  toFun i := ⟨(i.1, μ.rowLen i.1 - j), (site_iff_hook_cell μ hj).mp i.2⟩
  invFun c := ⟨c.1.1, (site_iff_hook_cell μ hj).mpr (by
    obtain ⟨⟨i, c⟩, hc, hh⟩ := c
    have h := hook_column_eq μ hj hc hh
    simpa [← h] using And.intro hc hh)⟩
  left_inv i := Subtype.ext (by rfl)
  right_inv c := by
    obtain ⟨⟨i, c⟩, hc, hh⟩ := c
    apply Subtype.ext
    exact Prod.ext rfl (hook_column_eq μ hj hc hh).symm

instance instFintypeHookCells (μ : YoungDiagram) (j l : ℕ) :
    Fintype {c : ℕ × ℕ // c ∈ μ ∧ hook μ c = (j - 1, l)} :=
  Fintype.ofFinset (μ.cells.filter fun c => hook μ c = (j - 1, l)) (by
    intro c
    exact Finset.mem_filter.trans (and_congr_left fun _ => YoungDiagram.mem_cells c))

theorem card_sites (μ : YoungDiagram) (j l : ℕ) (hj : 0 < j) :
    Fintype.card {i : ℕ // Site μ j l i} = hookMultiplicity μ (j - 1) l := by
  have hmem (c : ℕ × ℕ) :
      c ∈ μ.cells.filter (fun c => hook μ c = (j - 1, l)) ↔
        c ∈ {c : ℕ × ℕ | c ∈ μ ∧ hook μ c = (j - 1, l)} :=
    Finset.mem_filter.trans (and_congr_left fun _ => YoungDiagram.mem_cells c)
  calc
    _ = @Fintype.card {c : ℕ × ℕ // c ∈ μ ∧ hook μ c = (j - 1, l)}
        (instFintypeHookCells μ j l) := Fintype.card_congr (sitesEquivHookCells μ j l hj)
    _ = _ := Fintype.card_ofFinset _ hmem

/-- The dimension of the consistent reading space is the hook multiplicity. -/
theorem finrank_readings (K : Type*) [Field K] (μ : YoungDiagram) (j l : ℕ) (hj : 0 < j) :
    Module.finrank K (readingSubmodule K μ j l) = hookMultiplicity μ (j - 1) l := by
  rw [(readingsEquivSites K μ j l).finrank_eq, Module.finrank_pi, card_sites μ j l hj]

end QtSelection.Geometry.MonomialTangent
