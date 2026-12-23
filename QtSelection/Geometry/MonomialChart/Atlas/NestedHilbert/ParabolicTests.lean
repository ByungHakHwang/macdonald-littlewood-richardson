import QtSelection.Algebra.MatrixResidualImage
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicRank
import QtSelection.Geometry.MonomialChart.Atlas.NestedHilbert.ParabolicSquareZero
import QtSelection.Geometry.MonomialTangent.TraceBridge.CommutingObstruction

/-!
# Split commutator tests for matrices preserving a line
-/

noncomputable section

open scoped Matrix

namespace QtSelection.Geometry.NestedCommutator

open Matrix TraceBridge

set_option backward.isDefEq.respectTransparency false

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (Option ι) (Option ι) R
local notation "Par" => linePreserving (R := R) (ι := ι)
local notation "Tests" => (ι → R) × (Option ι → R)

/-- The column entries that must vanish for a matrix to preserve the line. -/
def lineExcludedColumn : Mat →ₗ[R] (ι → R) :=
  LinearMap.pi fun i ↦ Matrix.entryLinearMap R R (some i) none

/-- Place entries in the forbidden part of the distinguished column. -/
def lineExcludedSection : (ι → R) →ₗ[R] Mat where
  toFun b := fun
    | some i, none => b i
    | _, _ => 0
  map_add' a b := by
    ext i j
    cases i <;> cases j <;> simp
  map_smul' r a := by
    ext i j
    cases i <;> cases j <;> simp

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem lineExcludedColumn_section (b : ι → R) :
    lineExcludedColumn (lineExcludedSection b) = b := rfl

@[simp] theorem lineExcludedColumn_val (C : Par) : lineExcludedColumn C.val = 0 :=
  funext C.property

/-- Project onto the line-preserving matrices by removing the forbidden
entries. -/
def linePreservingMask : Mat →ₗ[R] Par :=
  LinearMap.codRestrict (Par).toSubmodule (LinearMap.id - lineExcludedSection.comp lineExcludedColumn)
    (fun C i ↦ sub_self (C (some i) none))

@[simp] theorem linePreservingMask_val_apply (C : Mat) :
    (linePreservingMask C).val = C - lineExcludedSection (lineExcludedColumn C) := rfl

@[simp] theorem linePreservingMask_val (C : Par) : linePreservingMask C.val = C := by
  apply Subtype.ext
  rw [linePreservingMask_val_apply, lineExcludedColumn_val, map_zero, sub_zero]

@[simp] theorem linePreservingMask_section (b : ι → R) :
    linePreservingMask (lineExcludedSection b) = 0 := by
  apply Subtype.ext
  rw [linePreservingMask_val_apply, lineExcludedColumn_section, sub_self]
  rfl

/-- The complete test on the ambient matrix module, including the forbidden
entries, the line scalar and the ordinary cyclic trace tests. -/
def lineMomentFullTest (X Y : Par) (e : Option ι → ℕ × ℕ) : Mat →ₗ[R] Tests :=
  lineExcludedColumn.prod ((lineMomentTest X Y e).comp linePreservingMask)

/-- The full test section adds the excluded-column section and the section
of the line-preserving tests. -/
def lineMomentFullSection (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ) : Tests →ₗ[R] Mat :=
  lineExcludedSection.comp (LinearMap.fst R _ _) +
    ((Par).toSubmodule.subtype.comp (lineMomentSection X Y v e)).comp (LinearMap.snd R _ _)

theorem lineMomentFullTest_comp_section (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    (hv : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1) :
    (lineMomentFullTest X Y e).comp (lineMomentFullSection X Y v e) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨a, b⟩
  let D := lineMomentSection X Y v e b
  change lineMomentFullTest X Y e (lineExcludedSection a + D.val) = (a, b)
  apply Prod.ext
  · change lineExcludedColumn (lineExcludedSection a + D.val) = a
    rw [map_add, lineExcludedColumn_section, lineExcludedColumn_val, add_zero]
  · change lineMomentTest X Y e (linePreservingMask (lineExcludedSection a + D.val)) = b
    rw [map_add, linePreservingMask_section, linePreservingMask_val, zero_add]
    exact LinearMap.congr_fun (lineMomentTest_comp_lineMomentSection X Y v e hv) b

theorem mem_ker_lineMomentFullTest_iff (X Y : Par) (e : Option ι → ℕ × ℕ) (C : Mat) :
    C ∈ LinearMap.ker (lineMomentFullTest X Y e) ↔
      C ∈ Par ∧ C none none = 0 ∧ ∀ i : ι, ((word X Y (e (some i))).val * C).trace = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have hf : lineExcludedColumn C = 0 := congrArg (fun a : Tests ↦ a.1) h
    have hp : C ∈ Par := fun i ↦ congrFun hf i
    have hs : lineMomentTest X Y e (linePreservingMask C) = 0 := congrArg (fun a : Tests ↦ a.2) h
    rw [show linePreservingMask C = (⟨C, hp⟩ : Par) from linePreservingMask_val ⟨C, hp⟩] at hs
    exact ⟨hp, congrFun hs none, fun i ↦ congrFun hs (some i)⟩
  · rintro ⟨hp, hq, ht⟩
    apply Prod.ext
    · exact lineExcludedColumn_val (⟨C, hp⟩ : Par)
    · change lineMomentTest X Y e (linePreservingMask C) = 0
      rw [show linePreservingMask C = (⟨C, hp⟩ : Par) from linePreservingMask_val ⟨C, hp⟩]
      funext i
      cases i with
      | none => exact hq
      | some i => exact ht i

/-- The projection onto the simultaneous kernel of the full test. -/
def lineMomentFullProjection (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ) : Mat →ₗ[R] Mat :=
  LinearMap.id - (lineMomentFullSection X Y v e).comp (lineMomentFullTest X Y e)

theorem lineMomentFullProjection_fix (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    {C : Mat} (hC : C ∈ LinearMap.ker (lineMomentFullTest X Y e)) :
    lineMomentFullProjection X Y v e C = C := by
  change C - lineMomentFullSection X Y v e (lineMomentFullTest X Y e C) = C
  rw [LinearMap.mem_ker.mp hC, map_zero, sub_zero]

theorem lineMomentFullProjection_mem_ker (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    (hv : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1) (C : Mat) :
    lineMomentFullProjection X Y v e C ∈ LinearMap.ker (lineMomentFullTest X Y e) := by
  rw [LinearMap.mem_ker]
  change lineMomentFullTest X Y e
    (C - lineMomentFullSection X Y v e (lineMomentFullTest X Y e C)) = 0
  rw [map_sub, ← LinearMap.comp_apply, lineMomentFullTest_comp_section X Y v e hv,
    LinearMap.id_apply, sub_self]

section Map

variable (f : R →+* S)

@[simp] theorem linePreservingMap_lineProjector :
    linePreservingMap f (lineProjector (R := R) (ι := ι)) = lineProjector := by
  apply Subtype.ext
  change (Matrix.single none none (1 : R)).map f = Matrix.single none none (1 : S)
  rw [Matrix.map_single, map_one]

theorem linePreservingMap_word (X Y : Par) (w : ℕ × ℕ) :
    linePreservingMap f (word X Y w) = word (linePreservingMap f X) (linePreservingMap f Y) w := by
  simp only [word, map_mul, map_pow]

theorem word_mulVec_map (X Y : Par) (v : Option ι → R) (w : ℕ × ℕ) :
    (word (linePreservingMap f X) (linePreservingMap f Y) w).val *ᵥ (f ∘ v) =
      f ∘ ((word X Y w).val *ᵥ v) := by
  rw [← linePreservingMap_word, linePreservingMap_val]
  funext i
  exact (f.map_mulVec (word X Y w).val v i).symm

omit [Fintype ι] [DecidableEq ι] in
theorem lineExcludedSection_map (a : ι → R) :
    (lineExcludedSection a).map f = lineExcludedSection (f ∘ a) := by
  ext i j
  cases i <;> cases j <;> simp [lineExcludedSection]

theorem linePreservingMask_map (C : Mat) :
    linePreservingMask (C.map f) = linePreservingMap f (linePreservingMask C) := by
  apply Subtype.ext
  simp only [linePreservingMask_val_apply, linePreservingMap_val]
  change C.map f - lineExcludedSection (f ∘ lineExcludedColumn C) =
    f.mapMatrix (C - lineExcludedSection (lineExcludedColumn C))
  rw [map_sub]
  exact congrArg (fun D ↦ C.map f - D) (lineExcludedSection_map f _).symm

theorem lineMomentTest_map (X Y C : Par) (e : Option ι → ℕ × ℕ) :
    lineMomentTest (linePreservingMap f X) (linePreservingMap f Y) e (linePreservingMap f C) =
      f ∘ lineMomentTest X Y e C := by
  funext i
  cases i with
  | none => rfl
  | some i => exact (map_wordTraceTest f X.val Y.val C.val e (some i)).symm

theorem lineMomentSectionRow_map (X Y : Par) (e : Option ι → ℕ × ℕ) (b : Option ι → R) :
    lineMomentSectionRow (linePreservingMap f X) (linePreservingMap f Y) e (f ∘ b) =
      f ∘ lineMomentSectionRow X Y e b := by
  funext i
  cases i with
  | none => exact (map_zero f).symm
  | some i =>
    simp only [lineMomentSectionRow_some, Function.comp_apply, map_sub, map_mul]
    have h := congrFun (lineMomentTest_map f X Y lineProjector e) (some i)
    rw [linePreservingMap_lineProjector] at h
    rw [h]
    rfl

theorem lineMomentSection_map (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ) (b : Option ι → R) :
    linePreservingMap f (lineMomentSection X Y v e b) =
      lineMomentSection (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e (f ∘ b) := by
  apply Subtype.ext
  ext i j
  simp only [lineMomentSection_val, linePreservingMap_val, Matrix.map_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Function.comp_apply]
  have hRow := congrFun (lineMomentSectionRow_map f X Y e b) j
  have hE := congrArg (fun C : linePreserving (R := S) (ι := ι) ↦ C.val i j)
    (linePreservingMap_lineProjector (ι := ι) f)
  change f ((lineProjector (R := R) (ι := ι)).val i j) =
    (lineProjector (R := S) (ι := ι)).val i j at hE
  rw [hRow, hE]
  rfl

theorem lineMomentFullTest_map (X Y : Par) (e : Option ι → ℕ × ℕ) (C : Mat) :
    lineMomentFullTest (linePreservingMap f X) (linePreservingMap f Y) e (C.map f) =
      (f ∘ (lineMomentFullTest X Y e C).1, f ∘ (lineMomentFullTest X Y e C).2) := by
  apply Prod.ext
  · rfl
  · change lineMomentTest (linePreservingMap f X) (linePreservingMap f Y) e
      (linePreservingMask (C.map f)) = f ∘ lineMomentTest X Y e (linePreservingMask C)
    rw [linePreservingMask_map, lineMomentTest_map]

theorem lineMomentFullSection_map (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ) (b : Tests) :
    (lineMomentFullSection X Y v e b).map f =
      lineMomentFullSection (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e
        (f ∘ b.1, f ∘ b.2) := by
  change f.mapMatrix (lineExcludedSection b.1 + (lineMomentSection X Y v e b.2).val) =
    lineExcludedSection (f ∘ b.1) +
      (lineMomentSection (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e (f ∘ b.2)).val
  rw [map_add]
  change (lineExcludedSection b.1).map f + (linePreservingMap f (lineMomentSection X Y v e b.2)).val = _
  rw [lineExcludedSection_map, lineMomentSection_map]

theorem lineMomentFullProjection_map (X Y : Par) (v : Option ι → R) (e : Option ι → ℕ × ℕ) (C : Mat) :
    (lineMomentFullProjection X Y v e C).map f =
      lineMomentFullProjection (linePreservingMap f X) (linePreservingMap f Y) (f ∘ v) e (C.map f) := by
  change f.mapMatrix (C - lineMomentFullSection X Y v e (lineMomentFullTest X Y e C)) = _
  rw [map_sub]
  change C.map f - (lineMomentFullSection X Y v e (lineMomentFullTest X Y e C)).map f = _
  rw [lineMomentFullSection_map, ← lineMomentFullTest_map]
  rfl

end Map

/-- For an adapted cyclic pair, the full test describes the image of the
linearized commutator over every coefficient ring. -/
theorem range_lineMoment_eq_ker_fullTest (X Y : Par) (hXY : Commute X.val Y.val)
    (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    (hs : ∀ i : ι, (word X Y (e (some i))).val *ᵥ v = Pi.single (some i) 1)
    (hn : ((word X Y (e none)).val *ᵥ v) none = 1) :
    LinearMap.range (lineMoment X Y) = LinearMap.ker (lineMomentFullTest X Y e) := by
  apply range_eq_ker_of_split_matrixTest_of_residualLift _ _ (lineMomentFullSection X Y v e)
    (lineMomentFullTest_comp_section X Y v e hs)
  · rintro C ⟨p, rfl⟩
    apply (mem_ker_lineMomentFullTest_iff X Y e _).mpr
    let d := p.1 * Y - Y * p.1 + (X * p.2 - p.2 * X)
    have hd : lineMoment X Y p = d.val := rfl
    refine ⟨hd.symm ▸ d.property, ?_, ?_⟩
    · rw [hd]
      change lineScalar d = 0
      simp only [d, map_add, map_sub, map_mul]
      ring
    · intro i
      have hp := range_commutatorLinearization_le_ker_wordTraceTest X.val Y.val hXY e
        (LinearMap.mem_range_self _ (p.1.val, p.2.val))
      exact congrFun (LinearMap.mem_ker.mp hp) (some i)
  · intro m hm C hC
    let : m.IsMaximal := hm
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    let q := Ideal.Quotient.mk m
    let X' := linePreservingMap q X
    let Y' := linePreservingMap q Y
    let v' := q ∘ v
    have hXY' : Commute X'.val Y'.val := hXY.map q.mapMatrix
    have hs' (i : ι) : (word X' Y' (e (some i))).val *ᵥ v' = Pi.single (some i) 1 := by
      change (word (linePreservingMap q X) (linePreservingMap q Y) (e (some i))).val *ᵥ
        (q ∘ v) = _
      rw [word_mulVec_map, hs i]
      funext j
      simp [Function.comp_apply, Pi.single_apply, apply_ite]
    have hn' : ((word X' Y' (e none)).val *ᵥ v') none = 1 := by
      change ((word (linePreservingMap q X) (linePreservingMap q Y) (e none)).val *ᵥ
        (q ∘ v)) none = 1
      rw [word_mulVec_map, Function.comp_apply, hn, map_one]
    have hC' : C.map q ∈ LinearMap.ker (lineMomentFullTest X' Y' e) := by
      rw [LinearMap.mem_ker]
      change lineMomentFullTest (linePreservingMap q X) (linePreservingMap q Y) e (C.map q) = 0
      rw [lineMomentFullTest_map, LinearMap.mem_ker.mp hC]
      exact Prod.ext (funext fun _ ↦ map_zero q) (funext fun _ ↦ map_zero q)
    obtain ⟨p, hp⟩ := (mem_range_lineMoment_iff_adapted X' Y' hXY' v' e hs' hn' _).mpr
      ((mem_ker_lineMomentFullTest_iff X' Y' e _).mp hC')
    obtain ⟨P, hP⟩ := linePreservingPairMap_surjective q Ideal.Quotient.mk_surjective p
    refine ⟨P, ?_⟩
    rw [lineMoment_map, hP]
    exact hp

/-- An adapted cyclic pair over a square-zero quotient admits commuting
lifts that still preserve the distinguished line. -/
theorem exists_commuting_linePreserving_lifts_adapted (f : R →+* S) (hf : Function.Surjective f)
    (hSq : ∀ a b : R, f a = 0 → f b = 0 → a * b = 0)
    (hUnit : ∀ b : ℕ, IsUnit (b + 1 : R))
    (X Y : Par) (hXY : Commute (linePreservingMap f X).val (linePreservingMap f Y).val)
    (v : Option ι → R) (e : Option ι → ℕ × ℕ)
    (hs : ∀ i : ι, (word (linePreservingMap f X) (linePreservingMap f Y) (e (some i))).val *ᵥ
      (f ∘ v) = Pi.single (some i) 1)
    (hn : ((word (linePreservingMap f X) (linePreservingMap f Y) (e none)).val *ᵥ (f ∘ v)) none = 1) :
    ∃ X' Y' : Par, linePreservingMap f X' = linePreservingMap f X ∧
      linePreservingMap f Y' = linePreservingMap f Y ∧ Commute X'.val Y'.val := by
  let X₀ := linePreservingMap f X
  let Y₀ := linePreservingMap f Y
  let v₀ := f ∘ v
  let T := lineMomentFullProjection X Y v e
  let T₀ := lineMomentFullProjection X₀ Y₀ v₀ e
  have hImage (D : Matrix (Option ι) (Option ι) S) : T₀ D ∈ LinearMap.range (lineMoment X₀ Y₀) := by
    rw [range_lineMoment_eq_ker_fullTest X₀ Y₀ hXY v₀ e hs hn]
    exact lineMomentFullProjection_mem_ker X₀ Y₀ v₀ e hs D
  let C := X.val * Y.val - Y.val * X.val
  have hC : C ∈ LinearMap.ker (lineMomentFullTest X Y e) := by
    apply (mem_ker_lineMomentFullTest_iff X Y e C).mpr
    let d := X * Y - Y * X
    have hd : d.val = C := rfl
    refine ⟨hd ▸ d.property, ?_, ?_⟩
    · rw [← hd]
      change lineScalar d = 0
      simp only [d, map_sub, map_mul]
      ring
    · intro i
      exact trace_word_mul_commutator_eq_zero f hSq hXY (e (some i)).1 (e (some i)).2 (hUnit _)
  exact exists_commuting_linePreserving_lifts f hf hSq X Y hXY T T₀
    (lineMomentFullProjection_map f X Y v e) hImage (lineMomentFullProjection_fix X Y v e hC)

end QtSelection.Geometry.NestedCommutator
