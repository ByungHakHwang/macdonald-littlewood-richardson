import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic

/-!
# Extremal rays of a subspace intersected with a finite orthant

An extremal nonnegative vector is characterized by the line of vectors
with support contained in its support. Every nonnegative vector is a
finite sum of extremal vectors supported on that same coordinate set.
-/

namespace QtSelection.LR.Hive.Measure.Orthant

variable {I : Type*} (S : Submodule ℝ (I → ℝ))

/-- The intersection of the linear subspace and the nonnegative orthant. -/
def Nonnegative (x : I → ℝ) : Prop := x ∈ S ∧ 0 ≤ x

/-- The order characterization of an extreme ray of the orthant section. -/
def Extremal (x : I → ℝ) : Prop := Nonnegative S x ∧ x ≠ 0 ∧
  ∀ y, Nonnegative S y → y ≤ x → ∃ c : ℝ, 0 ≤ c ∧ y = c • x

/-- The supports of extreme rays contained in a fixed support. -/
abbrev ExtremalSupports (A : Set I) :=
  {B : Set I // B ⊆ A ∧ ∃ x, Extremal S x ∧ Function.support x = B}

noncomputable instance [Finite I] (A : Set I) : Fintype (ExtremalSupports S A) := Fintype.ofFinite _

/-- A choice of nonzero vector on the extremal ray with the given support. -/
noncomputable def extremalRepresentative {A : Set I} (B : ExtremalSupports S A) : I → ℝ :=
  Classical.choose B.property.2

theorem extremal_extremalRepresentative {A : Set I} (B : ExtremalSupports S A) :
    Extremal S (extremalRepresentative S B) := (Classical.choose_spec B.property.2).1

@[simp] theorem support_extremalRepresentative {A : Set I} (B : ExtremalSupports S A) :
    Function.support (extremalRepresentative S B) = (B : Set I) := (Classical.choose_spec B.property.2).2

theorem support_extremalRepresentative_injective (A : Set I) :
    Function.Injective (fun B : ExtremalSupports S A ↦ Function.support (extremalRepresentative S B)) := by
  intro B C hEq
  exact Subtype.ext (by simpa only [support_extremalRepresentative] using hEq)

/-- The subspace obtained by requiring zero in every coordinate outside `A`. -/
def supportedSubmodule (A : Set I) : Submodule ℝ (I → ℝ) where
  carrier := {y | y ∈ S ∧ Function.support y ⊆ A}
  zero_mem' := ⟨S.zero_mem, by simp⟩
  add_mem' hx hy := ⟨S.add_mem hx.1 hy.1,
    (Function.support_add _ _).trans (Set.union_subset hx.2 hy.2)⟩
  smul_mem' c x hx := ⟨S.smul_mem c hx.1, (Function.support_const_smul_subset c x).trans hx.2⟩

@[simp] theorem mem_supportedSubmodule {A : Set I} {y : I → ℝ} :
    y ∈ supportedSubmodule S A ↔ y ∈ S ∧ Function.support y ⊆ A := Iff.rfl

private theorem nonnegative_smul {x : I → ℝ} (hx : Nonnegative S x) {c : ℝ} (hc : 0 ≤ c) :
    Nonnegative S (c • x) :=
  ⟨S.smul_mem _ hx.1, fun i ↦ mul_nonneg hc (hx.2 i)⟩

private theorem support_subset_of_le {y x : I → ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    Function.support y ⊆ Function.support x := by
  intro i hi hzero
  have h := hyx i
  change y i ≤ x i at h
  rw [hzero] at h
  exact hi (le_antisymm h (hy i))

/-- Positive scalar multiples preserve the extreme ray condition. -/
theorem extremal_smul {x : I → ℝ} (hx : Extremal S x) {c : ℝ} (hc : 0 < c) :
    Extremal S (c • x) := by
  have hInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  refine ⟨nonnegative_smul S hx.1 hc.le, smul_ne_zero hc.ne' hx.2.1, ?_⟩
  intro y hy hyx
  have hBound : c⁻¹ • y ≤ x := fun i ↦ by
    change c⁻¹ * y i ≤ x i
    have h := mul_le_mul_of_nonneg_left (hyx i) hInv
    change c⁻¹ * y i ≤ c⁻¹ * (c * x i) at h
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  obtain ⟨a, ha, hEq⟩ := hx.2.2 (c⁻¹ • y) (nonnegative_smul S hy hInv) hBound
  refine ⟨a, ha, ?_⟩
  have h := congrArg (fun z : I → ℝ ↦ c • z) hEq
  change c • (c⁻¹ • y) = c • (a • x) at h
  simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, mul_comm c a] using h

section Finite

variable [Fintype I]

/-- A signed vector supported on a nonnegative vector is bounded in
absolute value by a single nonnegative multiple of that vector. -/
theorem exists_abs_le_smul {x y : I → ℝ} (hx : 0 ≤ x)
    (hSupp : Function.support y ⊆ Function.support x) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, |y i| ≤ c * x i := by
  let c : ℝ := ∑ i, |y i| / x i
  have hNonneg (i : I) : 0 ≤ |y i| / x i := div_nonneg (abs_nonneg _) (hx i)
  refine ⟨c, Finset.sum_nonneg fun i _ ↦ hNonneg i, fun i ↦ ?_⟩
  by_cases hi : x i = 0
  · have hyi : y i = 0 := not_not.mp fun h ↦ (hSupp h) hi
    simp [hi, hyi]
  · have hPos : 0 < x i := lt_of_le_of_ne (hx i) (Ne.symm hi)
    apply (div_le_iff₀ hPos).mp
    exact Finset.single_le_sum (fun i _ ↦ hNonneg i) (Finset.mem_univ i)

/-- A vector supported on a nonnegative vector can be scaled by a
positive scalar to fit below it. -/
theorem exists_pos_smul_le_of_support {x y : I → ℝ} (hx : 0 ≤ x)
    (hSupp : Function.support y ⊆ Function.support x) : ∃ c : ℝ, 0 < c ∧ c • y ≤ x := by
  obtain ⟨d, hd, hBound⟩ := exists_abs_le_smul hx hSupp
  have hPos : 0 < d + 1 := by linarith
  have hInv : 0 < (d + 1)⁻¹ := inv_pos.mpr hPos
  refine ⟨(d + 1)⁻¹, hInv, fun i ↦ ?_⟩
  change (d + 1)⁻¹ * y i ≤ x i
  have hY : y i ≤ (d + 1) * x i := calc
    y i ≤ |y i| := le_abs_self _
    _ ≤ d * x i := hBound i
    _ ≤ (d + 1) * x i := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hx i)
  have h := mul_le_mul_of_nonneg_left hY hInv.le
  simpa only [← mul_assoc, inv_mul_cancel₀ hPos.ne', one_mul] using h

/-- Nonnegative vectors with support contained in that of `x` span every
signed vector of the subspace supported there. -/
theorem span_nonnegative_support_eq {x : I → ℝ} (hx : Nonnegative S x) :
    Submodule.span ℝ {y | Nonnegative S y ∧ Function.support y ⊆ Function.support x} =
      supportedSubmodule S (Function.support x) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h ↦ ⟨h.1.1, h.2⟩
  · intro y hy
    obtain ⟨c, hc, hBound⟩ := exists_abs_le_smul hx.2 hy.2
    let A := supportedSubmodule S (Function.support x)
    have hxA : x ∈ A := ⟨hx.1, Set.Subset.rfl⟩
    have hcx := A.smul_mem c hxA
    have hSum := A.add_mem hy hcx
    have hPos : 0 ≤ y + c • x := fun i ↦ by
      change 0 ≤ y i + c * x i
      linarith only [hBound i, neg_le_abs (y i)]
    have hA := Submodule.subset_span (R := ℝ) (s := {y | Nonnegative S y ∧ Function.support y ⊆ Function.support x})
    have hY := hA (show y + c • x ∈ _ from ⟨⟨hSum.1, hPos⟩, hSum.2⟩)
    have hX := hA (show c • x ∈ _ from ⟨nonnegative_smul S hx hc, hcx.2⟩)
    simpa only [add_sub_cancel_right] using (Submodule.span ℝ _).sub_mem hY hX

private theorem supported_nonnegative_mem_span_singleton_of_extremal {x y : I → ℝ}
    (hx : Extremal S x) (hy : Nonnegative S y) (hSupp : Function.support y ⊆ Function.support x) :
    y ∈ Submodule.span ℝ {x} := by
  obtain ⟨c, hc, hLe⟩ := exists_pos_smul_le_of_support hx.1.2 hSupp
  obtain ⟨a, _, hEq⟩ := hx.2.2 (c • y) (nonnegative_smul S hy hc.le) hLe
  apply Submodule.mem_span_singleton.mpr
  refine ⟨c⁻¹ * a, ?_⟩
  have h := congrArg (fun z : I → ℝ ↦ c⁻¹ • z) hEq.symm
  change c⁻¹ • (a • x) = c⁻¹ • (c • y) at h
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h

/-- A nonzero nonnegative vector supported on an extremal vector is a
positive multiple of it. -/
theorem exists_pos_eq_smul_of_extremal {x y : I → ℝ} (hx : Extremal S x)
    (hy : Nonnegative S y) (hy0 : y ≠ 0) (hSupp : Function.support y ⊆ Function.support x) :
    ∃ c : ℝ, 0 < c ∧ y = c • x := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! hn
    exact hy0 (funext hn)
  have hyi : 0 < y i := lt_of_le_of_ne (hy.2 i) hi.symm
  have hxi : 0 < x i := lt_of_le_of_ne (hx.1.2 i) (Ne.symm (hSupp hi))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (supported_nonnegative_mem_span_singleton_of_extremal S hx hy hSupp)
  have hAt := congrFun hc i
  change c * x i = y i at hAt
  exact ⟨c, pos_of_mul_pos_left (hAt ▸ hyi) hxi.le, hc.symm⟩

/-- Every supported extremal vector lies on exactly one ray of the
family indexed by extremal supports. -/
theorem extremalRepresentative_complete {A : Set I} {y : I → ℝ} (hy : Extremal S y)
    (hSupp : Function.support y ⊆ A) :
    ∃! B : ExtremalSupports S A, ∃ c : ℝ, 0 < c ∧ y = c • extremalRepresentative S B := by
  let B : ExtremalSupports S A := ⟨Function.support y, hSupp, y, hy, rfl⟩
  have hB : Function.support (extremalRepresentative S B) = Function.support y :=
    support_extremalRepresentative S B
  obtain ⟨c, hc, hEq⟩ := exists_pos_eq_smul_of_extremal S (extremal_extremalRepresentative S B)
    hy.1 hy.2.1 hB.symm.subset
  refine ⟨B, ⟨c, hc, hEq⟩, ?_⟩
  rintro C ⟨d, hd, hD⟩
  apply support_extremalRepresentative_injective S A
  change Function.support (extremalRepresentative S C) = Function.support (extremalRepresentative S B)
  rw [hB, hD, Function.support_const_smul_of_ne_zero _ _ hd.ne']

private noncomputable def supportIndices (x : I → ℝ) : Finset I := by
  classical
  exact Finset.univ.filter fun i ↦ x i ≠ 0

private theorem mem_supportIndices {x : I → ℝ} {i : I} :
    i ∈ supportIndices x ↔ i ∈ Function.support x := by
  classical
  simp [supportIndices, Function.mem_support]

private theorem support_card_lt {x y : I → ℝ} (h : Function.support y ⊂ Function.support x) :
    (supportIndices y).card < (supportIndices x).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset fun i hi ↦ mem_supportIndices.mpr
    (h.le (mem_supportIndices.mp hi))).mpr
  obtain ⟨i, hi, hn⟩ := Set.exists_of_ssubset h
  exact ⟨i, mem_supportIndices.mpr hi, fun hn' ↦ hn (mem_supportIndices.mp hn')⟩

/-- Subtracting the largest feasible multiple of a nonzero nonnegative
supported vector makes at least one positive coordinate vanish. -/
theorem exists_sub_nonnegative_support_ssubset {x y : I → ℝ} (hx : Nonnegative S x)
    (hy : Nonnegative S y) (hy0 : y ≠ 0) (hSupp : Function.support y ⊆ Function.support x) :
    ∃ c : ℝ, 0 < c ∧ Nonnegative S (x - c • y) ∧
      Function.support (x - c • y) ⊂ Function.support x := by
  have hIndex : (supportIndices y).Nonempty := by
    by_contra h
    apply hy0
    funext i
    by_contra hi
    exact h ⟨i, mem_supportIndices.mpr hi⟩
  obtain ⟨i, hi, hMin⟩ := Finset.exists_min_image (supportIndices y) (fun j ↦ x j / y j) hIndex
  let c := x i / y i
  have hyi : 0 < y i := lt_of_le_of_ne (hy.2 i) (Ne.symm (mem_supportIndices.mp hi))
  have hxi : 0 < x i := lt_of_le_of_ne (hx.2 i) (Ne.symm (hSupp (mem_supportIndices.mp hi)))
  have hc : 0 < c := div_pos hxi hyi
  refine ⟨c, hc, ⟨S.sub_mem hx.1 (S.smul_mem c hy.1), fun j ↦ ?_⟩, ?_⟩
  · change 0 ≤ x j - c * y j
    apply sub_nonneg.mpr
    by_cases hj : y j = 0
    · rw [hj, mul_zero]
      exact hx.2 j
    · exact (le_div_iff₀ (lt_of_le_of_ne (hy.2 j) (Ne.symm hj))).mp (hMin j (mem_supportIndices.mpr hj))
  · have hSub : Function.support (x - c • y) ⊆ Function.support x :=
      (Function.support_sub _ _).trans
        (Set.union_subset subset_rfl ((Function.support_const_smul_subset c y).trans hSupp))
    refine (Set.ssubset_iff_of_subset hSub).mpr ⟨i, hxi.ne', ?_⟩
    intro hi'
    apply hi'
    change x i - (x i / y i) * y i = 0
    rw [div_mul_cancel₀ _ hyi.ne', sub_self]

/-- Extremality is equivalent to minimal support among the nonzero
nonnegative vectors of the subspace. -/
theorem extremal_iff_no_strictly_smaller_support {x : I → ℝ} (hx : Nonnegative S x) (h0 : x ≠ 0) :
    Extremal S x ↔ ∀ y, Nonnegative S y → y ≠ 0 → ¬ Function.support y ⊂ Function.support x := by
  constructor
  · intro hExt y hy hy0 hSupp
    obtain ⟨c, hc, he⟩ := exists_pos_eq_smul_of_extremal S hExt hy hy0 hSupp.le
    rw [he, Function.support_const_smul_of_ne_zero _ _ hc.ne'] at hSupp
    exact lt_irrefl _ hSupp
  · intro hMin
    refine ⟨hx, h0, fun y hy hLe ↦ ?_⟩
    by_cases hy0 : y = 0
    · exact ⟨0, le_rfl, by rw [hy0, zero_smul]⟩
    obtain ⟨c, hc, hr, hrSupp⟩ := exists_sub_nonnegative_support_ssubset S hx hy hy0
      (support_subset_of_le hy.2 hLe)
    have hEq : x - c • y = 0 := not_not.mp fun hr0 ↦ hMin _ hr hr0 hrSupp
    refine ⟨c⁻¹, inv_nonneg.mpr hc.le, ?_⟩
    have he := congrArg (fun a : I → ℝ ↦ c⁻¹ • a) (sub_eq_zero.mp hEq).symm
    change c⁻¹ • (c • y) = c⁻¹ • x at he
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using he

/-- Every nonzero nonnegative vector supports at least one extreme ray. -/
theorem exists_extremal_support_subset {x : I → ℝ} (hx : Nonnegative S x) (h0 : x ≠ 0) :
    ∃ y, Extremal S y ∧ Function.support y ⊆ Function.support x := by
  classical
  let P (k : ℕ) := ∃ y, Nonnegative S y ∧ y ≠ 0 ∧
    Function.support y ⊆ Function.support x ∧ (supportIndices y).card = k
  have hP : ∃ k, P k := ⟨_, x, hx, h0, Set.Subset.rfl, rfl⟩
  obtain ⟨y, hy, hy0, hySupp, hyCard⟩ := Nat.find_spec hP
  refine ⟨y, (extremal_iff_no_strictly_smaller_support S hy hy0).mpr ?_, hySupp⟩
  intro z hz hz0 hzSupp
  have hCandidate : P (supportIndices z).card := ⟨z, hz, hz0, hzSupp.le.trans hySupp, rfl⟩
  exact (not_lt_of_ge (Nat.find_min' hP hCandidate)) ((support_card_lt hzSupp).trans_eq hyCard)

/-- Every nonnegative vector is a finite sum of linearly independent
extremal nonnegative vectors, each supported on the same coordinate set. -/
theorem exists_list_independent_extremal_sum {x : I → ℝ} (hx : Nonnegative S x) :
    ∃ L : List (I → ℝ), L.sum = x ∧ LinearIndependent ℝ (fun i : Fin L.length ↦ L[i]) ∧
      ∀ y ∈ L, Extremal S y ∧ Function.support y ⊆ Function.support x := by
  let P (k : ℕ) := ∀ x, Nonnegative S x → (supportIndices x).card = k →
    ∃ L : List (I → ℝ), L.sum = x ∧ LinearIndependent ℝ (fun i : Fin L.length ↦ L[i]) ∧
      ∀ y ∈ L, Extremal S y ∧ Function.support y ⊆ Function.support x
  have hInd (k : ℕ) : P k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x hx hCard
      by_cases h0 : x = 0
      · refine ⟨[], h0.symm, ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩
        let : IsEmpty (Fin ([] : List (I → ℝ)).length) := ⟨fun i ↦ Fin.elim0 i⟩
        exact linearIndependent_empty_type
      obtain ⟨y, hy, hySupp⟩ := exists_extremal_support_subset S hx h0
      obtain ⟨c, hc, hr, hrSupp⟩ := exists_sub_nonnegative_support_ssubset S hx hy.1 hy.2.1 hySupp
      obtain ⟨L, hSum, hIndep, hL⟩ := ih _ ((support_card_lt hrSupp).trans_eq hCard) _ hr rfl
      refine ⟨c • y :: L, ?_, ?_, ?_⟩
      · rw [List.sum_cons, hSum, add_sub_cancel]
      · let v : Fin L.length → I → ℝ := fun j ↦ L[j]
        have hSpan : Submodule.span ℝ (Set.range v) ≤
            supportedSubmodule S (Function.support (x - c • y)) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          have h := hL L[j] (List.getElem_mem j.isLt)
          exact ⟨h.1.1.1, h.2⟩
        obtain ⟨i, hiX, hiR⟩ := Set.exists_of_ssubset hrSupp
        have hiR0 : (x - c • y) i = 0 := not_not.mp hiR
        have hiCy : (c • y) i ≠ 0 := by
          intro h
          change x i - (c • y) i = 0 at hiR0
          rw [h, sub_zero] at hiR0
          exact hiX hiR0
        have hNew : c • y ∉ Submodule.span ℝ (Set.range v) := fun h ↦ hiR ((hSpan h).2 hiCy)
        have hEq : (fun j : Fin (c • y :: L).length ↦ (c • y :: L)[j]) = Fin.cons (c • y) v := by
          funext j
          refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [v]
        rw [hEq]
        exact hIndep.finCons hNew
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨extremal_smul S hy hc, (Function.support_const_smul_of_ne_zero _ _ hc.ne').subset.trans hySupp⟩
        · have h := hL z hz
          exact ⟨h.1, h.2.trans hrSupp.le⟩
  exact hInd _ x hx rfl

/-- Every nonnegative vector has a finite decomposition into extreme
rays with support contained in the original support. -/
theorem exists_list_extremal_sum {x : I → ℝ} (hx : Nonnegative S x) :
    ∃ L : List (I → ℝ), L.sum = x ∧
      ∀ y ∈ L, Extremal S y ∧ Function.support y ⊆ Function.support x := by
  obtain ⟨L, hSum, _, hL⟩ := exists_list_independent_extremal_sum S hx
  exact ⟨L, hSum, hL⟩

/-- The extremal rays supported on the support of `x` span the entire
supported subspace. -/
theorem span_extremal_support_eq {x : I → ℝ} (hx : Nonnegative S x) :
    Submodule.span ℝ {y | Extremal S y ∧ Function.support y ⊆ Function.support x} =
      supportedSubmodule S (Function.support x) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h ↦ ⟨h.1.1.1, h.2⟩
  · rw [← span_nonnegative_support_eq S hx]
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨L, hSum, hL⟩ := exists_list_extremal_sum S hy.1
    rw [← hSum]
    exact (Submodule.span ℝ _).list_sum_mem (fun z hz ↦
      Submodule.subset_span ⟨(hL z hz).1, (hL z hz).2.trans hy.2⟩)

variable {J : Type*}

/-- A family representing every supported extreme ray spans the supported
subspace as soon as it lies in that subspace. -/
theorem span_range_eq_of_complete {x : I → ℝ} {v : J → I → ℝ} (hx : Nonnegative S x)
    (hv : ∀ j, v j ∈ supportedSubmodule S (Function.support x))
    (hComplete : ∀ z, Extremal S z → Function.support z ⊆ Function.support x →
      ∃ (j : J) (c : ℝ), 0 < c ∧ z = c • v j) :
    Submodule.span ℝ (Set.range v) = supportedSubmodule S (Function.support x) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hv j)
  · rw [← span_extremal_support_eq S hx]
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨j, c, _, rfl⟩ := hComplete z hz.1 hz.2
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable [Fintype J]

/-- A finite family containing a positive multiple of every extremal ray
in the given support generates the corresponding nonnegative face. -/
theorem exists_nonnegative_coefficients_of_complete {x y : I → ℝ} {v : J → I → ℝ}
    (hy : Nonnegative S y) (hSupp : Function.support y ⊆ Function.support x)
    (hComplete : ∀ z, Extremal S z → Function.support z ⊆ Function.support x →
      ∃ (j : J) (c : ℝ), 0 < c ∧ z = c • v j) :
    ∃ a : J → ℝ, 0 ≤ a ∧ y = ∑ j, a j • v j := by
  classical
  have hList (L : List (I → ℝ)) (hL : ∀ z ∈ L, Extremal S z ∧ Function.support z ⊆ Function.support x) :
      ∃ a : J → ℝ, 0 ≤ a ∧ L.sum = Fintype.linearCombination ℝ v a := by
    induction L with
    | nil => exact ⟨0, le_rfl, (map_zero _).symm⟩
    | cons z L ih =>
      have hz := hL z (List.mem_cons_self ..)
      obtain ⟨j, c, hc, hEq⟩ := hComplete z hz.1 hz.2
      obtain ⟨a, ha, hSum⟩ := ih fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)
      refine ⟨Pi.single j c + a, fun i ↦ add_nonneg ?_ (ha i), ?_⟩
      · by_cases hi : i = j <;> simp [hi, hc.le]
      · rw [List.sum_cons, hEq, hSum, map_add, Fintype.linearCombination_apply_single]
  obtain ⟨L, hSum, hL⟩ := exists_list_extremal_sum S hy
  obtain ⟨a, ha, hEq⟩ := hList L (fun z hz ↦ ⟨(hL z hz).1, (hL z hz).2.trans hSupp⟩)
  exact ⟨a, ha, hSum.symm.trans hEq⟩

/-- In an independent complete family, a nonnegative vector of the
full support has strictly positive coefficients at every extreme ray. -/
theorem exists_positive_coefficients_of_complete {x y : I → ℝ} {v : J → I → ℝ}
    (hy : Nonnegative S y) (hSame : Function.support y = Function.support x)
    (hv : ∀ j, Nonnegative S (v j) ∧ Function.support (v j) ⊆ Function.support x)
    (hIndep : LinearIndependent ℝ v)
    (hComplete : ∀ z, Extremal S z → Function.support z ⊆ Function.support x →
      ∃ (j : J) (c : ℝ), 0 < c ∧ z = c • v j) :
    ∃ a : J → ℝ, (∀ j, 0 < a j) ∧ y = ∑ j, a j • v j := by
  classical
  obtain ⟨a, _, hEq⟩ := exists_nonnegative_coefficients_of_complete S hy hSame.subset hComplete
  refine ⟨a, fun j ↦ ?_, hEq⟩
  obtain ⟨c, hc, hLe⟩ := exists_pos_smul_le_of_support hy.2 ((hv j).2.trans hSame.symm.subset)
  let W := supportedSubmodule S (Function.support x)
  have hyW : y ∈ W := ⟨hy.1, hSame.subset⟩
  have hvW : v j ∈ W := ⟨(hv j).1.1, (hv j).2⟩
  have hRest := W.sub_mem hyW (W.smul_mem c hvW)
  have hRestPos : Nonnegative S (y - c • v j) := ⟨hRest.1, fun i ↦ sub_nonneg.mpr (hLe i)⟩
  obtain ⟨b, hb, hB⟩ := exists_nonnegative_coefficients_of_complete S hRestPos hRest.2 hComplete
  have hOther : y = Fintype.linearCombination ℝ v (Pi.single j c + b) := by
    rw [map_add, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply, ← hB, add_sub_cancel]
  have hA : y = Fintype.linearCombination ℝ v a := hEq
  have hSameCoeffs := hIndep.fintypeLinearCombination_injective (hA.symm.trans hOther)
  rw [hSameCoeffs]
  change 0 < (Pi.single j c : J → ℝ) j + b j
  rw [Pi.single_eq_same]
  exact add_pos_of_pos_of_nonneg hc (hb j)

/-- The nonnegative vectors with the full support are exactly the
strictly positive combinations of an independent complete family. -/
theorem nonnegative_same_support_iff_exists_positive_coefficients_of_complete
    {x y : I → ℝ} {v : J → I → ℝ} (hx : Nonnegative S x)
    (hv : ∀ j, Nonnegative S (v j) ∧ Function.support (v j) ⊆ Function.support x)
    (hIndep : LinearIndependent ℝ v)
    (hComplete : ∀ z, Extremal S z → Function.support z ⊆ Function.support x →
      ∃ (j : J) (c : ℝ), 0 < c ∧ z = c • v j) :
    (Nonnegative S y ∧ Function.support y = Function.support x) ↔
      ∃ a : J → ℝ, (∀ j, 0 < a j) ∧ y = ∑ j, a j • v j := by
  constructor
  · rintro ⟨hy, hSame⟩
    exact exists_positive_coefficients_of_complete S hy hSame hv hIndep hComplete
  · rintro ⟨a, ha, rfl⟩
    let W := supportedSubmodule S (Function.support x)
    have hMem : (∑ j, a j • v j) ∈ W := W.sum_mem fun j _ ↦
      W.smul_mem (a j) ⟨(hv j).1.1, (hv j).2⟩
    have hPos (i : I) (j : J) : 0 ≤ a j * v j i := mul_nonneg (ha j).le ((hv j).1.2 i)
    refine ⟨⟨hMem.1, fun i ↦ ?_⟩, le_antisymm hMem.2 ?_⟩
    · change 0 ≤ (∑ j, a j • v j) i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        Finset.sum_nonneg (fun j _ ↦ hPos i j)
    · intro i hi hZero
      have hZero' : ∑ j, a j * v j i = 0 := by
        simpa only [Function.mem_support, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hZero
      have hv0 (j : J) : v j i = 0 := by
        have hLe := Finset.single_le_sum (fun j _ ↦ hPos i j) (Finset.mem_univ j)
        rw [hZero'] at hLe
        exact (mul_eq_zero.mp (le_antisymm hLe (hPos i j))).resolve_left (ha j).ne'
      obtain ⟨b, _, hX⟩ := exists_nonnegative_coefficients_of_complete S hx Set.Subset.rfl hComplete
      apply hi
      simpa only [Finset.sum_apply, Pi.smul_apply, hv0, smul_zero, Finset.sum_const_zero] using congrFun hX i

end Finite

end QtSelection.LR.Hive.Measure.Orthant
