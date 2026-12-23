import QtSelection.Geometry.Character.KoszulAugmentation
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Splitting off the last Koszul generator

The degree `p + 1` subset basis splits according to whether the last index
is present. The differential on the second summand has an extra deletion
term with sign `(-1)^(p + 1)` in degree `p + 2`.
-/

noncomputable section

namespace QtSelection.Geometry.Koszul

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

local instance (priority := high) orderDecidableEq {α : Type*} [LinearOrder α] : DecidableEq α :=
  LinearOrder.toDecidableEq

/-- The finite index type for a Koszul complex, lifted to the coefficient universe. -/
abbrev KoszulFin (n : ℕ) := ULift.{u} (Fin n)

/-- A finite list of equations reindexed to the coefficient universe. -/
abbrev finEquations (a : Fin n → R) : KoszulFin.{u} n → R := fun i ↦ a i.down

private abbrev prefixEmbedding : KoszulFin.{u} n ↪ KoszulFin.{u} (n + 1) :=
  Equiv.ulift.toEmbedding.trans (Fin.castSuccEmb.trans Equiv.ulift.symm.toEmbedding)

private abbrev lastIndex (n : ℕ) : KoszulFin.{u} (n + 1) := ULift.up (Fin.last n)

@[simp] private theorem prefixEmbedding_up (i : Fin n) :
    prefixEmbedding (ULift.up i : KoszulFin.{u} n) = ULift.up i.castSucc := rfl

@[simp] private theorem prefixEmbedding_ne_last (i : KoszulFin.{u} n) :
    prefixEmbedding i ≠ lastIndex n := by
  rcases i with ⟨i⟩
  exact fun h ↦ i.castSucc_ne_last (congrArg ULift.down h)

private abbrev prefixSubset (s : Finset (KoszulFin.{u} n)) : Finset (KoszulFin.{u} (n + 1)) :=
  s.map prefixEmbedding

private abbrev lastSubset (s : Finset (KoszulFin.{u} n)) : Finset (KoszulFin.{u} (n + 1)) :=
  insert (lastIndex n) (prefixSubset s)

@[simp] private theorem last_notMem_prefix (s : Finset (KoszulFin.{u} n)) : lastIndex n ∉ prefixSubset s := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact prefixEmbedding_ne_last i hi

@[simp] private theorem card_lastSubset (s : Finset (KoszulFin.{u} n)) : (lastSubset s).card = s.card + 1 := by
  rw [Finset.card_insert_of_notMem (last_notMem_prefix s), Finset.card_map]

@[simp] private theorem erase_lastSubset_last (s : Finset (KoszulFin.{u} n)) :
    (lastSubset s).erase (lastIndex n) = prefixSubset s :=
  Finset.erase_insert (last_notMem_prefix s)

private theorem erase_lastSubset_prefix (s : Finset (KoszulFin.{u} n)) (i : KoszulFin.{u} n) :
    (lastSubset s).erase (prefixEmbedding i) = lastSubset (s.erase i) := by
  rw [lastSubset, Finset.erase_insert_of_ne (prefixEmbedding_ne_last i).symm]
  exact congrArg (insert (lastIndex n)) (Finset.map_erase prefixEmbedding s i).symm

private def prefixPreimage (s : Finset (KoszulFin.{u} (n + 1))) : Finset (KoszulFin.{u} n) :=
  s.preimage prefixEmbedding prefixEmbedding.injective.injOn

private theorem prefixSubset_preimage (s : Finset (KoszulFin.{u} (n + 1))) :
    prefixSubset (prefixPreimage s) = s.erase (lastIndex n) := by
  ext i
  rcases i with ⟨i⟩
  induction i using Fin.lastCases with
  | last => simp
  | cast j =>
    change prefixEmbedding (ULift.up j) ∈ prefixSubset (prefixPreimage s) ↔
      prefixEmbedding (ULift.up j) ∈ s.erase (lastIndex n)
    simp [prefixPreimage, Finset.mem_erase]

private abbrev GradeIndex (n p : ℕ) := {s : Finset (KoszulFin.{u} n) // s.card = p}

private def splitIndex (n p : ℕ) : GradeIndex n (p + 1) ⊕ GradeIndex n p ≃ GradeIndex (n + 1) (p + 1) :=
  Equiv.ofBijective
    (Sum.elim (fun s ↦ ⟨prefixSubset s.val, (Finset.card_map _).trans s.property⟩)
      (fun s ↦ ⟨lastSubset s.val, (card_lastSubset _).trans (congrArg (· + 1) s.property)⟩)) (by
    constructor
    · intro s t h
      have he := congrArg Subtype.val h
      cases s with
      | inl s =>
        cases t with
        | inl t =>
          exact congrArg Sum.inl (Subtype.ext (Finset.map_injective _ he))
        | inr t =>
          change prefixSubset s.val = lastSubset t.val at he
          exact False.elim (last_notMem_prefix s.val (he.symm ▸ Finset.mem_insert_self _ _))
      | inr s =>
        cases t with
        | inl t =>
          change lastSubset s.val = prefixSubset t.val at he
          exact False.elim (last_notMem_prefix t.val (he ▸ Finset.mem_insert_self _ _))
        | inr t =>
          have hErase := congrArg (fun v : Finset (KoszulFin.{u} (n + 1)) ↦ v.erase (lastIndex n)) he
          simp only [Sum.elim_inr, Finset.erase_insert (last_notMem_prefix _)] at hErase
          exact congrArg Sum.inr (Subtype.ext (Finset.map_injective _ hErase))
    · intro s
      let t := prefixPreimage s.val
      have ht : prefixSubset t = s.val.erase (lastIndex n) := prefixSubset_preimage s.val
      by_cases h : lastIndex n ∈ s.val
      · have hcard : t.card = p := by
          rw [← Finset.card_map prefixEmbedding]
          change (prefixSubset t).card = p
          rw [ht, Finset.card_erase_of_mem h, s.property, Nat.add_sub_cancel]
        exact ⟨Sum.inr ⟨t, hcard⟩, Subtype.ext (by
          change insert (lastIndex n) (prefixSubset t) = s.val
          rw [ht, Finset.insert_erase h])⟩
      · have hmap : prefixSubset t = s.val := ht.trans (Finset.erase_eq_of_notMem h)
        have hcard : t.card = p + 1 := (Finset.card_map prefixEmbedding).symm.trans
          ((congrArg Finset.card hmap).trans s.property)
        exact ⟨Sum.inl ⟨t, hcard⟩, Subtype.ext hmap⟩)

private def mapGrade {p q : ℕ} (f : Finset (KoszulFin.{u} n) → Finset (KoszulFin.{u} (n + 1)))
    (hf : ∀ s, s.card = p → (f s).card = q) : grade R (KoszulFin.{u} n) p →ₗ[R] grade R (KoszulFin.{u} (n + 1)) q :=
  ((Finsupp.lmapDomain R R f).domRestrict (grade R (KoszulFin.{u} n) p)).codRestrict _ (by
    intro z
    have hz := Submodule.mem_map_of_mem (f := Finsupp.lmapDomain R R f) z.property
    change _ ∈ (Finsupp.supported R R {s : Finset (KoszulFin.{u} n) | s.card = p}).map _ at hz
    rw [Finsupp.lmapDomain_supported] at hz
    apply Finsupp.supported_mono _ hz
    rintro _ ⟨s, hs, rfl⟩
    exact hf s hs)

/-- Embed a Koszul grade without the last index. -/
def gradePrefix (p : ℕ) : grade R (KoszulFin.{u} n) p →ₗ[R] grade R (KoszulFin.{u} (n + 1)) p :=
  mapGrade prefixSubset (fun _ hs ↦ (Finset.card_map _).trans hs)

/-- Embed a Koszul grade by adjoining the last index to each basis subset. -/
def gradeLast (p : ℕ) : grade R (KoszulFin.{u} n) p →ₗ[R] grade R (KoszulFin.{u} (n + 1)) (p + 1) :=
  mapGrade lastSubset (fun s hs ↦ (card_lastSubset s).trans (congrArg (· + 1) hs))

@[simp] private theorem gradePrefix_val {p : ℕ} (z : grade R (KoszulFin.{u} n) p) :
    (gradePrefix p z).val = Finsupp.lmapDomain R R prefixSubset z.val := rfl

@[simp] private theorem gradeLast_val {p : ℕ} (z : grade R (KoszulFin.{u} n) p) :
    (gradeLast p z).val = Finsupp.lmapDomain R R lastSubset z.val := rfl

theorem gradePrefix_injective (p : ℕ) : Function.Injective (gradePrefix (R := R) (n := n) p) := by
  intro x y h
  apply Subtype.ext
  exact Finsupp.mapDomain_injective (Finset.map_injective _)
    (congrArg Subtype.val h)

private theorem gradeZeroEquiv_gradePrefix (z : grade R (KoszulFin.{u} n) 0) :
    gradeZeroEquiv (gradePrefix 0 z) = gradeZeroEquiv z := by
  simp only [gradeZeroEquiv_apply, gradePrefix_val, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply_of_injective (Finset.map_injective prefixEmbedding) z.val ∅

/-- In degree zero no subset contains the last index, so the prefix inclusion is an equivalence. -/
def gradePrefixZeroEquiv (R : Type u) [CommRing R] (n : ℕ) :
    grade R (KoszulFin.{u} n) 0 ≃ₗ[R] grade R (KoszulFin.{u} (n + 1)) 0 :=
  LinearEquiv.ofBijective (gradePrefix 0) ⟨gradePrefix_injective 0, by
    intro z
    refine ⟨gradeZeroEquiv.symm (gradeZeroEquiv z), gradeZeroEquiv.injective ?_⟩
    rw [gradeZeroEquiv_gradePrefix, LinearEquiv.apply_symm_apply]⟩

@[simp]
theorem gradePrefixZeroEquiv_apply (z : grade R (KoszulFin.{u} n) 0) :
    gradePrefixZeroEquiv R n z = gradePrefix 0 z := rfl

/-- A positive Koszul grade splits into the grades with and without the last index. -/
def gradeSplitLast (R : Type u) [CommRing R] (n p : ℕ) :
    grade R (KoszulFin.{u} (n + 1)) (p + 1) ≃ₗ[R] grade R (KoszulFin.{u} n) (p + 1) × grade R (KoszulFin.{u} n) p :=
  ((gradeBasis R (KoszulFin.{u} n) (p + 1)).prod (gradeBasis R (KoszulFin.{u} n) p) |>.equiv
    (gradeBasis R (KoszulFin.{u} (n + 1)) (p + 1)) (splitIndex n p)).symm

theorem gradeSplitLast_symm_apply {p : ℕ} (x : grade R (KoszulFin.{u} n) (p + 1)) (y : grade R (KoszulFin.{u} n) p) :
    (gradeSplitLast R n p).symm (x, y) = gradePrefix (p + 1) x + gradeLast p y := by
  let b := (gradeBasis R (KoszulFin.{u} n) (p + 1)).prod (gradeBasis R (KoszulFin.{u} n) p)
  have h : (gradeSplitLast R n p).symm.toLinearMap = (gradePrefix (p + 1)).coprod (gradeLast p) := by
    apply b.ext
    intro i
    change b.equiv (gradeBasis R (KoszulFin.{u} (n + 1)) (p + 1)) (splitIndex n p) (b i) = _
    rw [Module.Basis.equiv_apply]
    apply Subtype.ext
    cases i with
    | inl i =>
      change (gradeBasis R (KoszulFin.{u} (n + 1)) (p + 1) (splitIndex n p (.inl i))).val =
        (((gradePrefix (p + 1)).coprod (gradeLast p)) (b (.inl i))).val
      simp only [gradeBasis_val, LinearMap.coprod_apply, b, Module.Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply, map_zero, add_zero, gradePrefix_val,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
    | inr i =>
      change (gradeBasis R (KoszulFin.{u} (n + 1)) (p + 1) (splitIndex n p (.inr i))).val =
        (((gradePrefix (p + 1)).coprod (gradeLast p)) (b (.inr i))).val
      simp only [gradeBasis_val, LinearMap.coprod_apply, b, Module.Basis.prod_apply, Sum.elim_inr,
        Function.comp_apply, LinearMap.inr_apply, map_zero, zero_add, gradeLast_val,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rfl
  exact DFunLike.congr_fun h (x, y)

private theorem prefixEmbedding_lt_iff (i j : KoszulFin.{u} n) :
    prefixEmbedding i < prefixEmbedding j ↔ i < j :=
  Fin.castSucc_lt_castSucc_iff

private theorem prefixEmbedding_lt_last (i : KoszulFin.{u} n) : prefixEmbedding i < lastIndex n :=
  i.down.castSucc_lt_last

private theorem lowerCard_prefix (s : Finset (KoszulFin.{u} n)) (i : KoszulFin.{u} n) :
    lowerCard (prefixSubset s) (prefixEmbedding i) = lowerCard s i := by
  simp only [lowerCard, Finset.filter_map, Finset.card_map, Function.comp_def, prefixEmbedding_lt_iff]

private theorem lowerCard_last_prefix (s : Finset (KoszulFin.{u} n)) (i : KoszulFin.{u} n) :
    lowerCard (lastSubset s) (prefixEmbedding i) = lowerCard s i := by
  rw [lowerCard, Finset.filter_insert, ite_eq_right (not_lt_of_ge (prefixEmbedding_lt_last i).le)]
  exact lowerCard_prefix s i

private theorem lowerCard_last (s : Finset (KoszulFin.{u} n)) :
    lowerCard (lastSubset s) (lastIndex n) = s.card := by
  have h : (prefixSubset s).filter (· < lastIndex n) = prefixSubset s := by
    apply Finset.filter_true_of_mem
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact prefixEmbedding_lt_last i
  simp only [lowerCard, Finset.filter_insert, lt_self_iff_false, ite_false, h, Finset.card_map]

omit [CommRing R] in
private theorem finEquations_prefix (a : Fin (n + 1) → R) (i : KoszulFin.{u} n) :
    finEquations a (prefixEmbedding i) = finEquations (a ∘ Fin.castSucc) i := by
  rcases i with ⟨i⟩
  rfl

private theorem basisBoundary_prefix (a : Fin (n + 1) → R) (s : Finset (KoszulFin.{u} n)) :
    basisBoundary (finEquations a) (prefixSubset s) =
      Finsupp.lmapDomain R R prefixSubset (basisBoundary (finEquations (a ∘ Fin.castSucc)) s) := by
  simp only [basisBoundary, Finset.sum_map, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, deleteCoefficient,
    lowerCard_prefix, ← Finset.map_erase]
  exact congrArg (fun r : R ↦ Finsupp.single (prefixSubset (s.erase i)) ((-1) ^ lowerCard s i * r))
    (finEquations_prefix a i)

private theorem basisBoundary_last (a : Fin (n + 1) → R) (s : Finset (KoszulFin.{u} n)) :
    basisBoundary (finEquations a) (lastSubset s) =
      Finsupp.lmapDomain R R lastSubset (basisBoundary (finEquations (a ∘ Fin.castSucc)) s) +
        Finsupp.single (prefixSubset s) ((-1) ^ s.card * a (Fin.last n)) := by
  simp only [basisBoundary, Finset.sum_insert (last_notMem_prefix s),
    erase_lastSubset_last, Finset.sum_map, map_sum, deleteCoefficient,
    lowerCard_last]
  rw [add_comm (Finsupp.single (prefixSubset s) ((-1) ^ s.card * finEquations a (lastIndex n)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    lowerCard_last_prefix, erase_lastSubset_prefix]
  exact congrArg (fun r : R ↦ Finsupp.single (lastSubset (s.erase i)) ((-1) ^ lowerCard s i * r))
    (finEquations_prefix a i)

private theorem gradeBoundary_prefix (a : Fin (n + 1) → R) (p : ℕ) (x : grade R (KoszulFin.{u} n) (p + 1)) :
    gradeBoundary (finEquations a) p (gradePrefix (p + 1) x) =
      gradePrefix p (gradeBoundary (finEquations (a ∘ Fin.castSucc)) p x) := by
  have h : (gradeBoundary (finEquations a) p).comp (gradePrefix (p + 1)) =
      (gradePrefix p).comp (gradeBoundary (finEquations (a ∘ Fin.castSucc)) p) := by
    apply (gradeBasis R (KoszulFin.{u} n) (p + 1)).ext
    intro s
    apply Subtype.ext
    simp only [LinearMap.comp_apply, gradePrefix_val, gradeBoundary_coe, gradeBasis_val,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary_single, one_smul]
    exact basisBoundary_prefix a s.val
  exact DFunLike.congr_fun h x

private theorem gradeBoundary_last (a : Fin (n + 1) → R) (p : ℕ) (y : grade R (KoszulFin.{u} n) (p + 1)) :
    gradeBoundary (finEquations a) (p + 1) (gradeLast (p + 1) y) =
      gradeLast p (gradeBoundary (finEquations (a ∘ Fin.castSucc)) p y) +
        ((-1 : R) ^ (p + 1) * a (Fin.last n)) • gradePrefix (p + 1) y := by
  have h : (gradeBoundary (finEquations a) (p + 1)).comp (gradeLast (p + 1)) =
      (gradeLast p).comp (gradeBoundary (finEquations (a ∘ Fin.castSucc)) p) +
        ((-1 : R) ^ (p + 1) * a (Fin.last n)) • gradePrefix (p + 1) := by
    apply (gradeBasis R (KoszulFin.{u} n) (p + 1)).ext
    intro s
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Submodule.coe_add, Submodule.coe_smul, gradePrefix_val, gradeLast_val, gradeBoundary_coe,
      gradeBasis_val, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary_single, one_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    simpa only [s.property, Finsupp.lmapDomain_apply] using basisBoundary_last a s.val
  exact DFunLike.congr_fun h y

private theorem gradeBoundary_last_zero (a : Fin (n + 1) → R) (y : grade R (KoszulFin.{u} n) 0) :
    gradeBoundary (finEquations a) 0 (gradeLast 0 y) = a (Fin.last n) • gradePrefix 0 y := by
  have h : (gradeBoundary (finEquations a) 0).comp (gradeLast 0) = a (Fin.last n) • gradePrefix 0 := by
    apply (gradeBasis R (KoszulFin.{u} n) 0).ext
    intro s
    apply Subtype.ext
    have hs : s.val = ∅ := Finset.card_eq_zero.mp s.property
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.coe_smul, gradeLast_val,
      gradePrefix_val, gradeBoundary_coe, gradeBasis_val, hs, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, boundary_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [basisBoundary_last]
    simp [basisBoundary]
  exact DFunLike.congr_fun h y

/-- In positive output degree, the last-generator decomposition gives the signed differential. -/
theorem gradeBoundary_splitLast_succ (a : Fin (n + 1) → R) (p : ℕ)
    (x : grade R (KoszulFin.{u} n) (p + 2)) (y : grade R (KoszulFin.{u} n) (p + 1)) :
    gradeSplitLast R n p (gradeBoundary (finEquations a) (p + 1)
      ((gradeSplitLast R n (p + 1)).symm (x, y))) =
      (gradeBoundary (finEquations (a ∘ Fin.castSucc)) (p + 1) x +
        ((-1 : R) ^ (p + 1) * a (Fin.last n)) • y,
        gradeBoundary (finEquations (a ∘ Fin.castSucc)) p y) := by
  apply (gradeSplitLast R n p).symm.injective
  rw [LinearEquiv.symm_apply_apply, gradeSplitLast_symm_apply, gradeSplitLast_symm_apply,
    map_add, gradeBoundary_prefix, gradeBoundary_last, map_add, map_smul]
  ac_rfl

/-- The degree-one boundary has the same split, with the last term in degree zero. -/
theorem gradeBoundary_splitLast_zero (a : Fin (n + 1) → R)
    (x : grade R (KoszulFin.{u} n) 1) (y : grade R (KoszulFin.{u} n) 0) :
    gradeBoundary (finEquations a) 0 ((gradeSplitLast R n 0).symm (x, y)) =
      gradePrefix 0 (gradeBoundary (finEquations (a ∘ Fin.castSucc)) 0 x + a (Fin.last n) • y) := by
  rw [gradeSplitLast_symm_apply, map_add, gradeBoundary_prefix, gradeBoundary_last_zero, map_add, map_smul]

end QtSelection.Geometry.Koszul
