module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Diagrams, their cells, and horizontal stretching

Rows and columns are zero-based. Mathlib's Young diagrams include the empty diagram and
have a zero row length beyond their last row. Roles allow the same Young diagram to occur
in several positions of a triple while retaining distinct cells.
-/

@[expose] public section

namespace QtSelection

/-- The position of a diagram in a product coefficient. -/
inductive Role
  | left
  | right
  | output
  deriving DecidableEq, Repr

namespace Role

/-- The number of a diagram in the order left input, right input, output. -/
def tag : Role → ℕ
  | left => 0
  | right => 1
  | output => 2

theorem tag_injective : Function.Injective tag := by
  intro r s h
  cases r <;> cases s <;> simp_all [tag]

/-- All three positions in a product coefficient. -/
def all : Finset Role := {left, right, output}

@[simp] theorem mem_all (r : Role) : r ∈ all := by
  cases r <;> simp [all]

instance : Fintype Role := ⟨all, mem_all⟩

end Role

/-- The two inputs and the output of a structure coefficient. -/
structure DiagramTriple where
  left : YoungDiagram
  right : YoungDiagram
  output : YoungDiagram

namespace DiagramTriple

/-- The diagram at a specified position. -/
def diagram (T : DiagramTriple) : Role → YoungDiagram
  | .left => T.left
  | .right => T.right
  | .output => T.output

@[simp] theorem diagram_left (T : DiagramTriple) : T.diagram .left = T.left := rfl
@[simp] theorem diagram_right (T : DiagramTriple) : T.diagram .right = T.right := rfl
@[simp] theorem diagram_output (T : DiagramTriple) : T.diagram .output = T.output := rfl

/-- The cells of the three diagrams with their positions retained. -/
def taggedCells (T : DiagramTriple) : Finset (Role × (ℕ × ℕ)) :=
  Role.all.biUnion fun r =>
    (T.diagram r).cells.map ⟨Prod.mk r, fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_taggedCells (T : DiagramTriple) (r : Role) (c : ℕ × ℕ) :
    (r, c) ∈ T.taggedCells ↔ c ∈ T.diagram r := by
  simp only [taggedCells, Finset.mem_biUnion, Role.mem_all, true_and, Finset.mem_map]
  constructor
  · rintro ⟨s, b, hb, he⟩
    change (s, b) = (r, c) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hb
  · exact fun h => ⟨r, c, h, rfl⟩

/-- Both inputs are subdiagrams of the output. -/
def InputsContained (T : DiagramTriple) : Prop :=
  T.left ≤ T.output ∧ T.right ≤ T.output

theorem diagram_le_output {T : DiagramTriple} (h : T.InputsContained) (r : Role) :
    T.diagram r ≤ T.output := by
  cases r
  · exact h.1
  · exact h.2
  · exact le_rfl

end DiagramTriple

/-- The number of cells strictly to the right of a cell in its row. -/
def arm (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.rowLen c.1 - (c.2 + 1)

/-- The number of cells strictly below a cell in its column. -/
def leg (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := μ.colLen c.2 - (c.1 + 1)

/-- A hook is indexed by its arm and leg lengths. -/
def hook (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ := (arm μ c, leg μ c)

theorem arm_add_column {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    arm μ (i, j) + (j + 1) = μ.rowLen i := by
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp h))

theorem leg_add_row {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) :
    leg μ (i, j) + (i + 1) = μ.colLen j := by
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt (YoungDiagram.mem_iff_lt_colLen.mp h))

@[simp] theorem arm_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    arm μ.transpose c.swap = leg μ c := by
  rcases c with ⟨i, j⟩
  simp [arm, leg]

@[simp] theorem leg_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    leg μ.transpose c.swap = arm μ c := by
  rcases c with ⟨i, j⟩
  simp [arm, leg]

theorem rowLen_le_card (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem rowLen_ofRows (w : List ℕ) (h : w.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens w h).rowLen i = w[i]?.getD 0 := by
  by_cases hi : i < w.length
  · rw [getElem?_pos w i hi]
    exact YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩
  · rw [getElem?_neg w i hi]
    by_contra! hn
    have hm : (i, 0) ∈ YoungDiagram.ofRowLens w h :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by simpa using Nat.pos_of_ne_zero hn)
    exact hi (YoungDiagram.mem_ofRowLens.mp hm).1

theorem eq_bot_of_card_eq_zero {μ : YoungDiagram} (h : μ.card = 0) : μ = ⊥ :=
  YoungDiagram.ext (Finset.card_eq_zero.mp h)

theorem rowLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) (i : ℕ) :
    μ.rowLen i ≤ ν.rowLen i := by
  by_contra! hi
  apply (Nat.lt_irrefl (ν.rowLen i))
  exact YoungDiagram.mem_iff_lt_rowLen.mp (h (YoungDiagram.mem_iff_lt_rowLen.mpr hi))

theorem colLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) (j : ℕ) :
    μ.colLen j ≤ ν.colLen j := by
  simpa using rowLen_mono (YoungDiagram.transpose_mono h) j

theorem rowLen_pos_iff_lt_height (μ : YoungDiagram) (i : ℕ) :
    0 < μ.rowLen i ↔ i < μ.colLen 0 :=
  YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen

theorem rowLen_eq_zero_of_height (μ : YoungDiagram) {i : ℕ} (h : μ.colLen 0 ≤ i) :
    μ.rowLen i = 0 :=
  Nat.eq_zero_of_not_pos fun hpos => (Nat.not_lt_of_ge h) ((rowLen_pos_iff_lt_height μ i).mp hpos)

theorem leg_lt_height {μ : YoungDiagram} {c : ℕ × ℕ} (h : c ∈ μ) :
    leg μ c < μ.colLen 0 := by
  rcases c with ⟨i, j⟩
  have hc := leg_add_row h
  have hw := μ.colLen_anti 0 j (Nat.zero_le j)
  omega

/-- Number of cells with a specified hook shape. -/
def hookMultiplicity (μ : YoungDiagram) (a l : ℕ) : ℕ :=
  (μ.cells.filter fun c => hook μ c = (a, l)).card

theorem hookMultiplicity_eq_zero_of_height (μ : YoungDiagram) (a l : ℕ)
    (h : μ.colLen 0 ≤ l) : hookMultiplicity μ a l = 0 := by
  rw [hookMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc he
  have hl := leg_lt_height ((YoungDiagram.mem_cells c).mp hc)
  have he' : leg μ c = l := congrArg Prod.snd he
  omega

/-- A corner is the last cell of a row and has no cell immediately below it. -/
theorem hook_eq_zero_zero_iff {μ : YoungDiagram} {i j : ℕ} (hc : (i, j) ∈ μ) :
    hook μ (i, j) = (0, 0) ↔ j + 1 = μ.rowLen i ∧ μ.rowLen (i + 1) ≤ j := by
  simp only [hook, arm, leg, Prod.mk.injEq]
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hbelow : i + 1 < μ.colLen j ↔ j < μ.rowLen (i + 1) :=
    YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen
  omega

/-- The number of distinct positive row lengths. -/
def cornerCount (μ : YoungDiagram) : ℕ := μ.rowLens.toFinset.card

theorem hookMultiplicity_zero_zero (μ : YoungDiagram) :
    hookMultiplicity μ 0 0 = cornerCount μ := by
  unfold hookMultiplicity cornerCount
  refine Finset.card_nbij (fun c => μ.rowLen c.1) ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have hc : (i, j) ∈ μ := (Finset.mem_filter.mp h).1
    have hi : i < μ.rowLens.length := YoungDiagram.length_rowLens ▸
      (rowLen_pos_iff_lt_height μ i).mp (Nat.zero_le j |>.trans_lt
        (YoungDiagram.mem_iff_lt_rowLen.mp hc))
    change μ.rowLen i ∈ μ.rowLens.toFinset
    rw [List.mem_toFinset, ← YoungDiagram.get_rowLens (h := hi)]
    exact List.getElem_mem hi
  · rintro ⟨i, j⟩ hij ⟨s, t⟩ hst h
    obtain ⟨hijCell, hijHook⟩ := Finset.mem_filter.mp hij
    obtain ⟨hstCell, hstHook⟩ := Finset.mem_filter.mp hst
    obtain ⟨hi, hiNext⟩ := (hook_eq_zero_zero_iff hijCell).mp hijHook
    obtain ⟨hs, hsNext⟩ := (hook_eq_zero_zero_iff hstCell).mp hstHook
    change μ.rowLen i = μ.rowLen s at h
    have his : i = s := by
      rcases lt_trichotomy i s with hlt | heq | hgt
      · have hle := μ.rowLen_anti (i + 1) s hlt
        omega
      · exact heq
      · have hle := μ.rowLen_anti (s + 1) i hgt
        omega
    have hjt : j = t := by omega
    exact Prod.ext his hjt
  · intro k hk
    have hkList := List.mem_toFinset.mp hk
    have hkPos := μ.pos_of_mem_rowLens k hkList
    let rows := (Finset.range (μ.colLen 0)).filter fun i => μ.rowLen i = k
    have hrows : rows.Nonempty := by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hkList
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
      · simpa only [YoungDiagram.length_rowLens] using hi
      · exact (YoungDiagram.get_rowLens (h := hi)).symm.trans hget
    let i := rows.max' hrows
    have hi : μ.rowLen i = k := (Finset.mem_filter.mp (rows.max'_mem hrows)).2
    have hiNext : μ.rowLen (i + 1) < k := by
      have hle := μ.rowLen_anti i (i + 1) (Nat.le_succ i)
      by_contra! hge
      have hei : μ.rowLen (i + 1) = k := by omega
      have hinext : i + 1 ∈ rows := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_range.mpr ((rowLen_pos_iff_lt_height μ _).mp ?_), hei⟩
        simpa only [hei] using hkPos
      have hmax : i + 1 ≤ i := rows.le_max' (i + 1) hinext
      omega
    have hc : (i, k - 1) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    refine ⟨(i, k - 1), Finset.mem_filter.mpr ⟨hc, (hook_eq_zero_zero_iff hc).mpr ?_⟩, hi⟩
    omega

/-- Multiply every row length by `n`. -/
def stretch (n : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLens (μ.rowLens.map (n * ·)) <| by
    rw [List.sortedGE_iff_pairwise, List.pairwise_map]
    exact μ.rowLens_sorted.pairwise.imp (fun h => Nat.mul_le_mul_left n h)

@[simp] theorem rowLen_stretch (n : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (stretch n μ).rowLen i = n * μ.rowLen i := by
  by_cases hi : i < μ.rowLens.length
  · have hiMap : i < (μ.rowLens.map (n * ·)).length := by simpa using hi
    rw [stretch, YoungDiagram.rowLen_ofRowLens (i := ⟨i, hiMap⟩)]
    simp [YoungDiagram.get_rowLens (h := hi)]
  · have hz : μ.rowLen i = 0 := by
      by_contra! hpos
      have hc : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
      exact hi (YoungDiagram.length_rowLens ▸ YoungDiagram.mem_iff_lt_colLen.mp hc)
    rw [hz, Nat.mul_zero]
    by_contra! hpos
    have hc : (i, 0) ∈ stretch n μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨hc, _⟩ := YoungDiagram.mem_ofRowLens.mp hc
    exact hi (by simpa using hc)

theorem mem_stretch_block_iff {n i j e : ℕ} {μ : YoungDiagram} (he : e < n) :
    (i, n * j + e) ∈ stretch n μ ↔ (i, j) ∈ μ := by
  simp only [YoungDiagram.mem_iff_lt_rowLen, rowLen_stretch]
  constructor
  · intro h
    by_contra! hj
    have hm := Nat.mul_le_mul_left n hj
    omega
  · intro h
    have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    omega

theorem colLen_stretch_block {n j e : ℕ} (μ : YoungDiagram) (he : e < n) :
    (stretch n μ).colLen (n * j + e) = μ.colLen j := by
  have h (i : ℕ) : i < (stretch n μ).colLen (n * j + e) ↔ i < μ.colLen j := by
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen]
    exact mem_stretch_block_iff he
  have h₁ := h ((stretch n μ).colLen (n * j + e))
  have h₂ := h (μ.colLen j)
  omega

theorem arm_stretch_block {n i j e : ℕ} {μ : YoungDiagram} (hc : (i, j) ∈ μ)
    (he : e < n) : arm (stretch n μ) (i, n * j + e) = n * arm μ (i, j) + (n - 1 - e) := by
  have h := congrArg (n * ·) (arm_add_column hc)
  simp only [Nat.mul_add, Nat.mul_one] at h
  unfold arm
  rw [rowLen_stretch]
  change n * μ.rowLen i - (n * j + e + 1) =
    n * (μ.rowLen i - (j + 1)) + (n - 1 - e)
  change n * (μ.rowLen i - (j + 1)) + (n * j + n) = n * μ.rowLen i at h
  omega

theorem leg_stretch_block {n i j e : ℕ} (μ : YoungDiagram) (he : e < n) :
    leg (stretch n μ) (i, n * j + e) = leg μ (i, j) := by
  exact congrArg (· - (i + 1)) (colLen_stretch_block μ he)

theorem mem_stretch_iff {n : ℕ} (hn : 0 < n) {μ : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ stretch n μ ↔ (i, j / n) ∈ μ := by
  simpa only [Nat.div_add_mod] using
    (mem_stretch_block_iff (μ := μ) (i := i) (j := j / n) (Nat.mod_lt j hn))

/-- A cell in a stretched diagram is an original cell and a position in its column block. -/
def stretchCellEquiv (μ : YoungDiagram) {n : ℕ} (hn : 0 < n) :
    ↥μ.cells × Fin n ≃ ↥(stretch n μ).cells where
  toFun x :=
    ⟨(x.1.val.1, n * x.1.val.2 + x.2), (mem_stretch_block_iff x.2.isLt).mpr x.1.property⟩
  invFun y :=
    (⟨(y.val.1, y.val.2 / n), (mem_stretch_iff hn).mp y.property⟩,
      ⟨y.val.2 % n, Nat.mod_lt _ hn⟩)
  left_inv := by
    rintro ⟨⟨⟨i, j⟩, _⟩, ⟨e, he⟩⟩
    apply Prod.ext
    · apply Subtype.ext
      change (i, (n * j + e) / n) = (i, j)
      simp [Nat.mul_add_div hn, Nat.div_eq_of_lt he]
    · apply Fin.ext
      change (n * j + e) % n = e
      simp [Nat.mod_eq_of_lt he]
  right_inv := by
    rintro ⟨⟨i, j⟩, _⟩
    apply Subtype.ext
    change (i, n * (j / n) + j % n) = (i, j)
    rw [Nat.div_add_mod]

@[simp] theorem card_stretch (n : ℕ) (μ : YoungDiagram) : (stretch n μ).card = n * μ.card := by
  by_cases hn : 0 < n
  · simpa [YoungDiagram.card, Nat.mul_comm] using (Fintype.card_congr (stretchCellEquiv μ hn)).symm
  · have hn' : n = 0 := by omega
    subst n
    simp only [Nat.zero_mul, YoungDiagram.card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨i, j⟩
    simp [YoungDiagram.mem_iff_lt_rowLen]

private theorem block_coordinates_injective {n a b e f : ℕ} (he : e < n) (hf : f < n)
    (h : n * a + e = n * b + f) : a = b ∧ e = f := by
  have hn : 0 < n := Nat.zero_le e |>.trans_lt he
  have hquot := congrArg (· / n) h
  have hab : a = b := by
    simpa only [Nat.mul_add_div hn, Nat.div_eq_of_lt he, Nat.div_eq_of_lt hf, Nat.add_zero]
      using hquot
  exact ⟨hab, by simpa only [hab, Nat.add_right_inj] using h⟩

/-- A subset of cells that is replicated blockwise has the same hook count
in each of the corresponding stretched arm lengths. -/
theorem filteredHookMultiplicity_stretch (μ : YoungDiagram) {n e : ℕ} (he : e < n)
    (a l : ℕ) (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ i j b, b < n → (Q (i, n * j + b) ↔ P (i, j))) :
    ((stretch n μ).cells.filter (fun c => Q c ∧ hook (stretch n μ) c = (n * a + e, l))).card =
      (μ.cells.filter (fun c => P c ∧ hook μ c = (a, l))).card := by
  have hn : 0 < n := Nat.zero_le e |>.trans_lt he
  let r := n - 1 - e
  have hr : r < n := by dsimp [r]; omega
  have hrev : n - 1 - r = e := by dsimp [r]; omega
  let original := μ.cells.filter fun c => P c ∧ hook μ c = (a, l)
  let expanded := (stretch n μ).cells.filter fun c => Q c ∧ hook (stretch n μ) c = (n * a + e, l)
  have inverse (i j : ℕ) (h : (i, j) ∈ expanded) :
      (i, j / n) ∈ original ∧ j % n = r := by
    have hs := Finset.mem_filter.mp h
    have hc : (i, j / n) ∈ μ := (mem_stretch_iff hn).mp hs.1
    have hmod := Nat.mod_lt j hn
    have harm := arm_stretch_block hc hmod
    have hleg := leg_stretch_block (i := i) (j := j / n) μ hmod
    rw [Nat.div_add_mod] at harm hleg
    have ha : arm (stretch n μ) (i, j) = n * a + e := congrArg Prod.fst hs.2.2
    have hl : leg (stretch n μ) (i, j) = l := congrArg Prod.snd hs.2.2
    rw [harm] at ha
    rw [hleg] at hl
    have hrem : n - 1 - j % n < n := by omega
    obtain ⟨ha', he'⟩ := block_coordinates_injective hrem he ha
    have hProcess := hPQ i (j / n) (j % n) hmod
    rw [Nat.div_add_mod] at hProcess
    refine ⟨Finset.mem_filter.mpr ⟨hc, hProcess.mp hs.2.1, Prod.ext ha' hl⟩, ?_⟩
    dsimp [r]
    omega
  change expanded.card = original.card
  symm
  refine Finset.card_nbij' (fun c => (c.1, n * c.2 + r)) (fun c => (c.1, c.2 / n))
    ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    have hs := Finset.mem_filter.mp h
    have hc : (i, j) ∈ μ := hs.1
    have ha : arm μ (i, j) = a := congrArg Prod.fst hs.2.2
    have hl : leg μ (i, j) = l := congrArg Prod.snd hs.2.2
    apply Finset.mem_filter.mpr
    refine ⟨(mem_stretch_block_iff hr).mpr hc, (hPQ i j r hr).mpr hs.2.1, Prod.ext ?_ ?_⟩
    · change arm (stretch n μ) (i, n * j + r) = n * a + e
      rw [arm_stretch_block hc hr, hrev, ha]
    · change leg (stretch n μ) (i, n * j + r) = l
      rwa [leg_stretch_block μ hr]
  · rintro ⟨i, j⟩ h
    exact (inverse i j h).1
  · rintro ⟨i, j⟩ _
    change (i, (n * j + r) / n) = (i, j)
    simp [Nat.mul_add_div hn, Nat.div_eq_of_lt hr]
  · rintro ⟨i, j⟩ h
    change (i, n * (j / n) + r) = (i, j)
    rw [← (inverse i j h).2, Nat.div_add_mod]

/-- Stretching a diagram horizontally by `n` replicates each hook multiplicity
at the arm lengths `n * a + e` with `e < n`. -/
theorem hookMultiplicity_stretch (μ : YoungDiagram) {n e : ℕ} (he : e < n) (a l : ℕ) :
    hookMultiplicity (stretch n μ) (n * a + e) l = hookMultiplicity μ a l := by
  simpa [hookMultiplicity] using
    filteredHookMultiplicity_stretch μ he a l (fun _ ↦ True) (fun _ ↦ True)
      (fun _ _ _ _ ↦ Iff.rfl)

end QtSelection
