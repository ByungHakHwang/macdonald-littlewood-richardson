import QtSelection.ContentRule.Readings
import QtSelection.Geometry.MonomialTangent.HorizontalReading

/-!
# Row spaces

We fix a leg `l` and a subspace `V` of the tangent families of a triple. If `V` is stable
under multiplication by `x`, then the row spaces form a decreasing chain. The dimension
of a row space is the dimension of the lower sector of `V` plus the number of arbitrary
coordinates, and the dimension of the space of readings is that of the lower sector.

For the degree `(-a-1,l)`, the rows with `a < η_i - η_{i+l+1}` divide the rows of each
diagram into intervals and a tail. The row space consists of the vectors that are
constant on each interval, vanish on the tails, and have values at the rows of the cells
of hook `(a,l)` in the space of readings.
-/

noncomputable section

namespace QtSelection.ContentRule

open Geometry Geometry.MonomialTangent Geometry.Replication Matrix

section Flag

variable (K : Type*) [Field K] {T : DiagramTriple}
  (V : Submodule K (DiagramTangentFamily K T.diagram))

private theorem eligible_iff (μ : YoungDiagram) (j l i : ℕ) :
    Eligible μ j l i ↔ j ≤ μ.rowLen i ∧ μ.rowLen i - μ.rowLen (i + l) < j := by
  have h := μ.rowLen_anti i (i + l) (Nat.le_add_right _ _)
  unfold Eligible
  omega

variable {K} in
private theorem mem_lowerSector {j l : ℕ} {φ : DiagramTangentFamily K T.diagram}
    (hφ : φ ∈ tangentFamilySector K T.diagram (-(j : ℤ)) l) (r : Role) :
    φ r ∈ lowerSector K (T.diagram r) j l := by
  rw [lowerSector_eq_homogeneousSector]
  exact (mem_tangentFamilySector K T.diagram _ _ _).mp hφ r

/-- A tangent family of a lower sector is determined by its readings at the sites. -/
private theorem eq_of_readings {j l : ℕ} {φ ψ : DiagramTangentFamily K T.diagram}
    (hφ : φ ∈ tangentFamilySector K T.diagram (-(j : ℤ)) l)
    (hψ : ψ ∈ tangentFamilySector K T.diagram (-(j : ℤ)) l)
    (h : ∀ r i, Site (T.diagram r) j l i →
      rowReading K (T.diagram r) j l (φ r) i = rowReading K (T.diagram r) j l (ψ r) i) :
    φ = ψ := by
  funext r
  have he : lowerSectorEquivSites K (T.diagram r) j l ⟨φ r, mem_lowerSector hφ r⟩ =
      lowerSectorEquivSites K (T.diagram r) j l ⟨ψ r, mem_lowerSector hψ r⟩ :=
    funext fun i ↦ h r i.1 i.2
  exact congrArg Subtype.val ((lowerSectorEquivSites K (T.diagram r) j l).injective he)

/-- The space `W_0` contains all vectors. -/
theorem rowSpace_zero (N l : ℕ) : rowSpace K T V N l 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ ⟨0, zero_mem _, fun _ hp ↦ absurd hp (Nat.not_lt_zero _)⟩

/-- The row spaces decrease with the degree if `V` is stable under multiplication by `x`. -/
theorem rowSpace_succ_le {l j : ℕ}
    (hV : ∀ φ ∈ V ⊓ tangentFamilySector K T.diagram (-((j + 1 : ℕ) : ℤ)) l,
      (MvPolynomial.X 0 : Plane K) • φ ∈ V) (N : ℕ) :
    rowSpace K T V N l (j + 1) ≤ rowSpace K T V N l j := by
  rintro w ⟨φ, hφ, hw⟩
  have hx (r : Role) := mem_lowerSector hφ.2 r
  refine ⟨(MvPolynomial.X 0 : Plane K) • φ, ⟨hV φ hφ, (mem_tangentFamilySector ..).mpr
    fun r ↦ ?_⟩, fun p hp ↦ ?_⟩
  · rw [← lowerSector_eq_homogeneousSector]
    simpa only [Pi.smul_apply, pow_one] using
      horizontal_smul_mem_lowerSector K (T.diagram r) j 1 l (hx r)
  · rw [hw p (hp.trans (Nat.lt_succ_self j)), Pi.smul_apply]
    by_cases he : Eligible (T.diagram p.1) j l p.2
    · simpa only [pow_one] using
        (rowReading_horizontal_smul_of_eligible K (T.diagram p.1) j 1 l (hx p.1) he).symm
    · rw [rowReading_of_not_eligible _ _ _ _ _ he, rowReading_of_not_eligible]
      rw [eligible_iff] at he ⊢
      omega

/-- The vector with the given readings and the given arbitrary coordinates. -/
private def rowVector (N l j : ℕ) :
    ((V ⊓ tangentFamilySector K T.diagram (-(j : ℤ)) l : Submodule K _) ×
      ({p : Role × Fin N // j ≤ (T.diagram p.1).rowLen p.2 -
        (T.diagram p.1).rowLen (p.2 + l)} → K)) →ₗ[K] (Role × Fin N → K) where
  toFun f p := if h : _ then f.2 ⟨p, h⟩ else rowReading K (T.diagram p.1) j l (f.1.1 p.1) p.2
  map_add' f g := by
    funext p
    by_cases h : j ≤ (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) <;> simp [h]
  map_smul' c f := by
    funext p
    by_cases h : j ≤ (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) <;> simp [h]

private theorem range_rowVector (N l j : ℕ) :
    LinearMap.range (rowVector K V N l j) = rowSpace K T V N l j := by
  ext w
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.1.1, f.1.2, fun p hp ↦ dite_eq_right (not_le_of_gt hp)⟩
  · rintro ⟨φ, hφ, hw⟩
    refine ⟨(⟨φ, hφ⟩, fun p ↦ w p), funext fun p ↦ ?_⟩
    change (if h : _ then w p else _) = w p
    split_ifs with h
    · rfl
    · exact (hw p (lt_of_not_ge h)).symm

private theorem rowVector_injective {N : ℕ} (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (l j : ℕ) :
    Function.Injective (rowVector K V N l j) := by
  intro f g h
  refine Prod.ext (Subtype.ext (eq_of_readings K f.1.2.2 g.1.2.2 fun r i hi ↦ ?_))
    (funext fun p ↦ ?_)
  · have hp := congrFun h (r, ⟨i, hi.1.lt_height.trans_le (hN r)⟩)
    have hn := not_le_of_gt ((eligible_iff _ _ _ _).mp hi.1).2
    exact (dite_eq_right hn).symm.trans (hp.trans (dite_eq_right hn))
  · have hp := congrFun h p.1
    exact (dite_eq_left p.2).symm.trans (hp.trans (dite_eq_left p.2))

private theorem finrank_prod_pi (W : Submodule K (DiagramTangentFamily K T.diagram))
    (ι : Type*) [Fintype ι] :
    Module.finrank K (W × (ι → K)) = Module.finrank K W + Fintype.card ι := by
  have (r : Role) := finiteDimensional_monomialTangent K (T.diagram r)
  have h : Module.Finite K (DiagramTangentFamily K T.diagram) := Module.Finite.pi
  let _ : Module.Finite K W :=
    @FiniteDimensional.finiteDimensional_submodule K (DiagramTangentFamily K T.diagram) _ _ _ h W
  let _ : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  let _ : Module.Free K W := Module.Free.of_divisionRing K W
  rw [Module.finrank_prod, Module.finrank_pi]

/-- The dimension of a row space is the dimension of the sector plus the number of
arbitrary coordinates. -/
theorem finrank_rowSpace {N : ℕ} (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (a l : ℕ) :
    Module.finrank K (rowSpace K T V N l (a + 1)) = lowerHookSectorRank K T.diagram V a l +
      (Finset.univ.filter fun p : Role × Fin N ↦
        a + 1 ≤ (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l)).card := by
  rw [← range_rowVector, LinearMap.finrank_range_of_inj (rowVector_injective K V hN l (a + 1)),
    finrank_prod_pi, Fintype.card_subtype]
  rfl

private theorem site_of_mem_hookCells {a l : ℕ} {s : Cell} (hs : s ∈ hookCells T a l) :
    Site (T.diagram s.1) (a + 1) l s.2.1 := by
  obtain ⟨r, i, c⟩ := s
  obtain ⟨hc, hh⟩ := mem_hookCells.mp hs
  have h₁ : arm (T.diagram r) (i, c) + (c + 1) = (T.diagram r).rowLen i := arm_add_column hc
  have h₂ : arm (T.diagram r) (i, c) = a := congrArg Prod.fst hh
  obtain rfl : c = (T.diagram r).rowLen i - (a + 1) := by omega
  exact (site_iff_hook_cell _ (Nat.succ_pos a)).mpr ⟨hc, hh⟩

private theorem mem_hookCells_of_site {a l i : ℕ} {r : Role} (h : Site (T.diagram r) (a + 1) l i) :
    ((r, i, (T.diagram r).rowLen i - (a + 1)) : Cell) ∈ hookCells T a l :=
  mem_hookCells.mpr ((site_iff_hook_cell _ (Nat.succ_pos a)).mp h)

/-- The dimension of the space of readings is the dimension of the sector. -/
theorem finrank_readingSpace (a l : ℕ) :
    Module.finrank K (readingSpace K T V a l) = lowerHookSectorRank K T.diagram V a l := by
  rw [readingSpace, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  · rfl
  · intro φ ψ h
    exact Subtype.ext (eq_of_readings K φ.2.2 ψ.2.2 fun r i hi ↦
      congrFun h ⟨_, mem_hookCells_of_site hi⟩)

end Flag

section Intervals

variable (T : DiagramTriple) {N : ℕ} (a l : ℕ)

/-- A row is an end if `a < η_i - η_{i+l+1}`. -/
def IsEnd (p : Role × Fin N) : Prop :=
  a < (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l + 1)

/-- The row `e` is the end of the interval that contains the row `p`. -/
def IsEndOf (e p : Role × Fin N) : Prop :=
  IsEnd T a l e ∧ e.1 = p.1 ∧ p.2 ≤ e.2 ∧ ∀ i, p.2 ≤ i → i < e.2 → ¬ IsEnd T a l (p.1, i)

/-- The row `p` lies in the tail of its diagram, which consists of the rows after the
last end. -/
def InTail (p : Role × Fin N) : Prop := ∀ i, p.2 ≤ i → ¬ IsEnd T a l (p.1, i)

instance (p : Role × Fin N) : Decidable (IsEnd T a l p) := by unfold IsEnd; infer_instance

instance (e p : Role × Fin N) : Decidable (IsEndOf T a l e p) := by
  unfold IsEndOf; infer_instance

instance (p : Role × Fin N) : Decidable (InTail T a l p) := by unfold InTail; infer_instance

variable {T a l}

/-- The first row with a given property. -/
theorem exists_first {Q : Fin N → Prop} (h : ∃ i, Q i) : ∃ i, Q i ∧ ∀ k < i, ¬ Q k := by
  obtain ⟨i, hi, hm⟩ := wellFounded_lt.has_min {i | Q i} h
  exact ⟨i, hi, fun k hk hQ ↦ hm k hQ hk⟩

theorem inTail_or_isEndOf (p : Role × Fin N) : InTail T a l p ∨ ∃ e, IsEndOf T a l e p := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  simp only [InTail, not_forall, not_not] at h
  obtain ⟨i, hi, hE⟩ := h
  obtain ⟨e, he, hm⟩ := exists_first (Q := fun i ↦ p.2 ≤ i ∧ IsEnd T a l (p.1, i)) ⟨i, hi, hE⟩
  exact ⟨(p.1, e), he.2, rfl, he.1, fun k hk hke hE ↦ hm k hke ⟨hk, hE⟩⟩

theorem IsEndOf.unique {e e' p : Role × Fin N} (h : IsEndOf T a l e p)
    (h' : IsEndOf T a l e' p) : e = e' := by
  obtain ⟨r, e⟩ := e
  obtain ⟨r', e'⟩ := e'
  obtain ⟨hE, rfl, hle, hn⟩ := h
  obtain ⟨hE', rfl, hle', hn'⟩ := h'
  rcases lt_trichotomy e e' with hlt | rfl | hlt
  · exact absurd hE (hn' e hle hlt)
  · rfl
  · exact absurd hE' (hn e' hle' hlt)

theorem IsEndOf.not_inTail {e p : Role × Fin N} (h : IsEndOf T a l e p) : ¬ InTail T a l p :=
  fun ht ↦ ht e.2 h.2.2.1 (by rw [← h.2.1]; exact h.1)

theorem IsEnd.isEndOf_self {e : Role × Fin N} (h : IsEnd T a l e) : IsEndOf T a l e e :=
  ⟨h, rfl, le_rfl, fun _ hi hi' ↦ absurd hi' (not_lt_of_ge hi)⟩

variable (K : Type*) [Field K]

variable (T N a l) in
/-- The space `X` of the vectors that are constant on each interval and vanish on the
tails. -/
def intervalSpace : Submodule K (Role × Fin N → K) where
  carrier := {w | (∀ e p, IsEndOf T a l e p → w p = w e) ∧ ∀ p, InTail T a l p → w p = 0}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' h h' := ⟨fun e p he ↦ congrArg₂ (· + ·) (h.1 e p he) (h'.1 e p he),
    fun p hp ↦ by simp [h.2 p hp, h'.2 p hp]⟩
  smul_mem' c _ h := ⟨fun e p he ↦ congrArg (c * ·) (h.1 e p he), fun p hp ↦ by simp [h.2 p hp]⟩

/-- A vector of `X` has equal values at a row that is not an end and at the next row,
where the value after the last row is zero. -/
private theorem mem_intervalSpace_iff {w : Role × Fin N → K} :
    w ∈ intervalSpace T N a l K ↔ ∀ p, ¬ IsEnd T a l p →
      w p = if h : p.2.1 + 1 < N then w (p.1, ⟨p.2 + 1, h⟩) else 0 := by
  constructor
  · rintro ⟨h₁, h₂⟩ p hp
    split_ifs with h
    · rcases inTail_or_isEndOf (T := T) (a := a) (l := l) p with ht | ⟨e, he⟩
      · rw [h₂ p ht, h₂]
        exact fun i hi ↦ ht i (Fin.le_def.mpr ((Nat.le_succ _).trans (Fin.le_def.mp hi)))
      · refine (h₁ e p he).trans
          (h₁ e (p.1, ⟨p.2 + 1, h⟩) ⟨he.1, he.2.1, ?_, fun i hi ↦ he.2.2.2 i ?_⟩).symm
        · refine Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_le_of_ne he.2.2.1 ?_)))
          exact fun hpe ↦ hp ((Prod.ext he.2.1.symm hpe : p = e) ▸ he.1)
        · exact Fin.le_def.mpr ((Nat.le_succ _).trans (Fin.le_def.mp hi))
    · refine h₂ p fun i hi ↦ ?_
      obtain rfl : p.2 = i := Fin.ext (by have := Fin.le_def.mp hi; omega)
      exact hp
  · intro h
    refine ⟨fun e p he ↦ ?_, fun p ht ↦ ?_⟩
    · obtain ⟨r, i⟩ := p
      obtain ⟨r', e⟩ := e
      obtain ⟨hE, rfl, hle, hn⟩ := he
      replace hle : i ≤ e := hle
      replace hn : ∀ k, i ≤ k → k < e → ¬ IsEnd T a l (r', k) := hn
      induction hk : e.1 - i.1 generalizing i with
      | zero =>
        obtain rfl : i = e := le_antisymm hle (Fin.le_def.mpr (by omega))
        rfl
      | succ k ih =>
        have hi : i.1 + 1 < N := by omega
        rw [h _ (hn i le_rfl (Fin.lt_def.mpr (by omega))), dite_eq_left hi]
        refine ih ⟨i + 1, hi⟩ (Fin.le_def.mpr (by simp only; omega)) (fun k hk ↦ hn k ?_)
          (by simp only; omega)
        exact Fin.le_def.mpr ((Nat.le_succ _).trans (Fin.le_def.mp hk))
    · obtain ⟨r, i⟩ := p
      induction hk : N - i.1 generalizing i with
      | zero => omega
      | succ k ih =>
        rw [h _ (ht i le_rfl)]
        split_ifs with hi
        · refine ih ⟨i + 1, hi⟩ (fun k hk ↦ ht k ?_) (by simp only; omega)
          exact Fin.le_def.mpr ((Nat.le_succ _).trans (Fin.le_def.mp hk))
        · rfl

/-- The row of a cell of hook `(a,l)`. -/
def cellRow (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (s : hookCells T a l) : Role × Fin N :=
  (s.1.1, ⟨s.1.2.1, (site_of_mem_hookCells s.2).1.lt_height.trans_le (hN _)⟩)

/-- The rows of the cells of hook `(a,l)` are the ends with `η_i - η_{i+l} ≤ a`. -/
theorem exists_cellRow_iff (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) (p : Role × Fin N) :
    (∃ s : hookCells T a l, cellRow hN s = p) ↔ IsEnd T a l p ∧
      (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) ≤ a := by
  have key : Site (T.diagram p.1) (a + 1) l p.2 ↔ IsEnd T a l p ∧
      (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) ≤ a := by
    have := (T.diagram p.1).rowLen_anti (p.2 + l) (p.2 + l + 1) (Nat.le_succ _)
    unfold Site Eligible Link IsEnd
    omega
  rw [← key]
  constructor
  · rintro ⟨s, rfl⟩
    exact site_of_mem_hookCells s.2
  · exact fun h ↦ ⟨⟨_, mem_hookCells_of_site h⟩, rfl⟩

private theorem reading_eq_next_row {φ : DiagramTangentFamily K T.diagram}
    (hφ : φ ∈ tangentFamilySector K T.diagram (-((a + 1 : ℕ) : ℤ)) l) {p : Role × Fin N}
    (hp : ¬ IsEnd T a l p) :
    rowReading K (T.diagram p.1) (a + 1) l (φ p.1) p.2 =
      rowReading K (T.diagram p.1) (a + 1) l (φ p.1) (p.2 + 1) := by
  by_cases hj : a + 1 ≤ (T.diagram p.1).rowLen p.2
  · refine lowerSector_reading_eq_next K _ (a + 1) l ⟨φ p.1, mem_lowerSector hφ p.1⟩ p.2 ⟨hj, ?_⟩
    unfold IsEnd at hp
    omega
  · have := (T.diagram p.1).rowLen_anti p.2 (p.2 + 1) (Nat.le_succ _)
    rw [rowReading_of_not_eligible _ _ _ _ _ fun h ↦ hj h.1,
      rowReading_of_not_eligible _ _ _ _ _ fun h ↦ hj (h.1.trans this)]

private theorem reading_eq_zero {μ : YoungDiagram} {j i : ℕ} (φ) (hi : μ.colLen 0 ≤ i) :
    rowReading K μ j l φ i = 0 :=
  rowReading_of_not_eligible _ _ _ _ _ fun h ↦ absurd h.lt_height (not_lt_of_ge hi)

/-- The space `W_{a+1}` consists of the vectors that are constant on each interval, vanish
on the tails, and have values at the rows of the cells of hook `(a,l)` in the space of
readings. -/
theorem mem_rowSpace_iff (V : Submodule K (DiagramTangentFamily K T.diagram))
    (hN : ∀ r, (T.diagram r).colLen 0 ≤ N) {w : Role × Fin N → K} :
    w ∈ rowSpace K T V N l (a + 1) ↔
      w ∈ intervalSpace T N a l K ∧ w ∘ cellRow hN ∈ readingSpace K T V a l := by
  have next {p : Role × Fin N} (hp : ¬ IsEnd T a l p) :
      (T.diagram p.1).rowLen (p.2 + 1) - (T.diagram p.1).rowLen (p.2 + 1 + l) < a + 1 := by
    have := (T.diagram p.1).rowLen_anti p.2 (p.2 + 1) (Nat.le_succ _)
    rw [Nat.add_right_comm]
    unfold IsEnd at hp
    omega
  rw [mem_intervalSpace_iff]
  constructor
  · rintro ⟨φ, hφ, hw⟩
    refine ⟨fun p hp ↦ ?_, φ, hφ, funext fun s ↦ ?_⟩
    · have := (T.diagram p.1).rowLen_anti (p.2 + l) (p.2 + l + 1) (Nat.le_succ _)
      rw [hw p (by unfold IsEnd at hp; omega), reading_eq_next_row K hφ.2 hp]
      split_ifs with h
      · exact (hw (p.1, ⟨p.2 + 1, h⟩) (next hp)).symm
      · exact reading_eq_zero K _ ((hN p.1).trans (not_lt.mp h))
    · exact (hw (cellRow hN s) ((eligible_iff _ _ _ _).mp (site_of_mem_hookCells s.2).1).2).symm
  · rintro ⟨hX, φ, hφ, hv⟩
    refine ⟨φ, hφ, fun ⟨r, i⟩ hp ↦ ?_⟩
    induction hk : N - i.1 generalizing i with
    | zero => omega
    | succ k ih =>
      by_cases hE : IsEnd T a l (r, i)
      · obtain ⟨s, hs⟩ := (exists_cellRow_iff hN (r, i)).mpr ⟨hE, Nat.le_of_lt_succ hp⟩
        rw [← hs]
        exact (congrFun hv s).symm
      · rw [hX _ hE, reading_eq_next_row K hφ.2 hE]
        split_ifs with h
        · exact ih ⟨i + 1, h⟩ (next hE) (by simp only; omega)
        · exact (reading_eq_zero K _ ((hN r).trans (not_lt.mp h))).symm

end Intervals

end QtSelection.ContentRule
