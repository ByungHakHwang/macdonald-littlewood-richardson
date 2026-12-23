import QtSelection.Geometry.Polygraph.ArrangementPoints
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Field-valued loci of polygraph arrangements
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

/-- A prime containing a finite intersection contains one entire member. -/
theorem iInf_le_prime_iff_exists_le {R ι : Type*} [CommSemiring R] [Finite ι]
    (I : ι → Ideal R) {P : Ideal R} (hp : P.IsPrime) : (⨅ i, I i) ≤ P ↔ ∃ i, I i ≤ P := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Finset.inf_univ_eq_iInf]
  simpa only [Finset.mem_univ, true_and] using
    (hp.inf_le' (s := Finset.univ) (f := I))

/-- A field-valued zero of a finite intersection of kernels is a zero of one
of the kernels. -/
theorem iInf_ker_le_ker_iff_exists {R A L ι : Type*} [CommSemiring R] [CommSemiring A]
    [CommSemiring L] [IsDomain L] [Finite ι] (e : ι → R →+* A) (x : R →+* L) :
    (⨅ i, RingHom.ker (e i)) ≤ RingHom.ker x ↔ ∃ i, RingHom.ker (e i) ≤ RingHom.ker x :=
  iInf_le_prime_iff_exists_le _ (RingHom.ker_isPrime x)

section Coordinates

variable {ι κ L : Type*}

/-- Convert two lists of plane points to the coordinate function of the
ambient affine space. -/
def pointCoordinates (p : ι → L × L) (q : κ → L × L) : (ι × Bool) ⊕ (κ × Bool) → L
  | .inl (i, false) => (p i).1
  | .inl (i, true) => (p i).2
  | .inr (j, false) => (q j).1
  | .inr (j, true) => (q j).2

/-- Read the plane points on the two blocks of ambient coordinate labels. -/
theorem pointCoordinates_reconstruct (c : (ι × Bool) ⊕ (κ × Bool) → L) :
    pointCoordinates (fun i ↦ (c (.inl (i, false)), c (.inl (i, true))))
      (fun j ↦ (c (.inr (j, false)), c (.inr (j, true)))) = c := by
  funext v
  rcases v with ⟨i, b⟩ | ⟨j, b⟩ <;> cases b <;> rfl

variable {k : Type*} [Field k] [Field L] [Algebra k L] [DecidableEq ι]

local notation "A" => AmbientRing k ι κ
local notation "B" => OrderedRing k ι

/-- Restriction of an ambient polynomial to an assignment with prescribed
horizontal zero coordinates. -/
def arrangementComponentEval (f : κ → ι) (T : Finset ι) : A →ₐ[k] B :=
  (eraseHorizontal k ι T).comp (sectionEval k ι κ f)

@[simp] theorem arrangementComponentEval_original_x (f : κ → ι) (T : Finset ι) (i : ι) :
    arrangementComponentEval (k := k) f T (X (.inl (i, false))) =
      if i ∈ T then 0 else X (i, false) := by
  simp [arrangementComponentEval]

@[simp] theorem arrangementComponentEval_original_y (f : κ → ι) (T : Finset ι) (i : ι) :
    arrangementComponentEval (k := k) f T (X (.inl (i, true))) = X (i, true) := by
  simp [arrangementComponentEval]

@[simp] theorem arrangementComponentEval_additional (f : κ → ι) (T : Finset ι) (j : κ) (b : Bool) :
    arrangementComponentEval (k := k) f T (X (.inr (j, b))) =
      arrangementComponentEval (k := k) f T (X (.inl (f j, b))) := by
  simp [arrangementComponentEval]

/-- The equations of one arrangement component express precisely its assignment
and its specified horizontal zero coordinates. -/
theorem arrangementComponent_ker_le_ker_aeval_iff (p : ι → L × L) (q : κ → L × L)
    (f : κ → ι) (T : Finset ι) :
    RingHom.ker (arrangementComponentEval (k := k) f T).toRingHom ≤
      RingHom.ker (aeval (R := k) (pointCoordinates p q)).toRingHom ↔
        AssignmentMatches p q f ∧ ∀ i ∈ T, (p i).1 = 0 := by
  constructor
  · intro h
    constructor
    · intro j
      have he (b : Bool) : pointCoordinates p q (.inl (f j, b)) = pointCoordinates p q (.inr (j, b)) := by
        let r : A := X (.inl (f j, b)) - X (.inr (j, b))
        have hr : r ∈ RingHom.ker (arrangementComponentEval (k := k) f T).toRingHom := by
          change arrangementComponentEval (k := k) f T r = 0
          simp [r]
        have h' : aeval (R := k) (pointCoordinates p q) r = 0 := h hr
        simpa [r, sub_eq_zero] using h'
      exact Prod.ext (he false) (he true)
    · intro i hi
      have hmem : X (.inl (i, false)) ∈ RingHom.ker (arrangementComponentEval (k := k) f T).toRingHom := by
        change arrangementComponentEval (k := k) f T (X (.inl (i, false))) = 0
        simp [hi]
      have hz : aeval (R := k) (pointCoordinates p q) (X (.inl (i, false))) = 0 := h hmem
      simpa [pointCoordinates] using hz
  · rintro ⟨hf, hz⟩
    let pe : B →ₐ[k] L := aeval fun v ↦ pointCoordinates p q (.inl v)
    have hLeft (i : ι) (b : Bool) : pe (arrangementComponentEval (k := k) f T (X (.inl (i, b)))) =
        pointCoordinates p q (.inl (i, b)) := by
      cases b
      · rw [arrangementComponentEval_original_x]
        by_cases hi : i ∈ T
        · simpa [hi, pointCoordinates] using (hz i hi).symm
        · simp [hi, pe]
      · simp [pe]
    have he : pe.comp (arrangementComponentEval (k := k) f T) = aeval (pointCoordinates p q) := by
      apply MvPolynomial.algHom_ext
      rintro (⟨i, b⟩ | ⟨j, b⟩)
      · simpa only [AlgHom.comp_apply, aeval_X] using hLeft i b
      · rw [AlgHom.comp_apply, arrangementComponentEval_additional, hLeft, aeval_X]
        cases b
        · exact congrArg Prod.fst (hf j)
        · exact congrArg Prod.snd (hf j)
    intro x hx
    change aeval (R := k) (pointCoordinates p q) x = 0
    change arrangementComponentEval (k := k) f T x = 0 at hx
    rw [← he, AlgHom.comp_apply, hx, map_zero]

end Coordinates

section CommonArrangement

variable {ι κ : Type*} [DecidableEq ι]
variable (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)

/-- Two admissible sections of the arranged unions using one common assignment. -/
def CommonArrangementSection :=
  {s : ArrangementSection ι κ m₁ original₁ added₁ × ArrangementSection ι κ m₂ original₂ added₂ //
    s.1.val.1 = s.2.val.1}

variable (R : Type*) [CommRing R]

/-- On a common section both sets of horizontal coordinates are set to zero. -/
def commonArrangementSectionEval
    (s : CommonArrangementSection m₁ m₂ original₁ original₂ added₁ added₂) :
    CoordinateRing R ι κ →ₐ[R] OrderedRing R ι :=
  (eraseHorizontal R ι (s.val.1.val.2 ∪ s.val.2.val.2)).comp (restrict R ι κ s.val.1.val.1)

/-- The reduced union of all common components. -/
def commonArrangementIdeal : Ideal (CoordinateRing R ι κ) :=
  ⨅ s : CommonArrangementSection m₁ m₂ original₁ original₂ added₁ added₂,
    RingHom.ker (commonArrangementSectionEval m₁ m₂ original₁ original₂ added₁ added₂ R s).toRingHom

end CommonArrangement

section Loci

variable {k L ι κ : Type*} [Field k] [Field L] [Algebra k L]
variable [Fintype ι] [Finite κ] [LinearOrder ι]

local notation "A" => CoordinateRing k ι κ
local notation "B" => OrderedRing k ι
local notation "π" => Ideal.Quotient.mk (relations k ι κ)

private instance finite_arrangementSection (m : ℕ) (original : Finset ι) (added : Finset κ) :
    Finite (ArrangementSection ι κ m original added) := by
  unfold ArrangementSection
  infer_instance

private instance finite_commonArrangementSection (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι)
    (added₁ added₂ : Finset κ) :
    Finite (CommonArrangementSection m₁ m₂ original₁ original₂ added₁ added₂) := by
  unfold CommonArrangementSection
  infer_instance

omit [Fintype ι] [Finite κ] [LinearOrder ι] in
private theorem mem_zeroLocus_comap_iInf_iff {σ : Type*} [Finite σ] (e : σ → A →ₐ[k] B)
    (c : (ι × Bool) ⊕ (κ × Bool) → L) :
    c ∈ zeroLocus L ((⨅ i, RingHom.ker (e i).toRingHom).comap π) ↔
      ∃ i, RingHom.ker ((e i).toRingHom.comp (π)) ≤ RingHom.ker (aeval (R := k) c).toRingHom := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  change ((⨅ i, RingHom.ker (e i).toRingHom).comap π ≤
    RingHom.ker (aeval (R := k) c).toRingHom) ↔ _
  rw [Ideal.comap_iInf]
  simp_rw [RingHom.comap_ker]
  exact iInf_ker_le_ker_iff_exists (fun i ↦ (e i).toRingHom.comp (π)) (aeval (R := k) c).toRingHom

/-- The field-valued locus of the actual arrangement ideal is precisely the
coordinate criterion of `ArrangementPoints`. -/
theorem mem_zeroLocus_arrangement_iff (p : ι → L × L) (q : κ → L × L)
    (m : ℕ) (original : Finset ι) (added : Finset κ) :
    pointCoordinates p q ∈ zeroLocus L ((arrangementIdeal k ι κ m original added).comap π) ↔
      IsArrangementPoint p q m original added := by
  unfold arrangementIdeal IsArrangementPoint
  rw [mem_zeroLocus_comap_iInf_iff]
  exact exists_congr fun s ↦
    arrangementComponent_ker_le_ker_aeval_iff (k := k) p q s.val.1 s.val.2

omit [Fintype ι] [Finite κ] in
private theorem commonArrangementSection_of_card (p : ι → L × L)
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)
    (f : κ → ι)
    (h₁ : m₁ ≤ (horizontalZeroLabels p original₁ \ added₁.image f).card)
    (h₂ : m₂ ≤ (horizontalZeroLabels p original₂ \ added₂.image f).card) :
    ∃ s : CommonArrangementSection m₁ m₂ original₁ original₂ added₁ added₂,
      s.val.1.val.1 = f ∧ ∀ i ∈ s.val.1.val.2 ∪ s.val.2.val.2, (p i).1 = 0 := by
  let make (m : ℕ) (original : Finset ι) (added : Finset κ)
      (hm : m ≤ (horizontalZeroLabels p original \ added.image f).card) :
      ArrangementSection ι κ m original added :=
    ⟨(f, horizontalZeroLabels p original \ added.image f),
      fun i hi ↦ ((mem_horizontalZeroLabels p original i).mp (Finset.mem_sdiff.mp hi).1).1,
      Finset.disjoint_left.mpr (fun _ hi ↦ (Finset.mem_sdiff.mp hi).2), hm⟩
  refine ⟨⟨(make m₁ original₁ added₁ h₁, make m₂ original₂ added₂ h₂), rfl⟩, rfl, ?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact ((mem_horizontalZeroLabels p original₁ i).mp (Finset.mem_sdiff.mp h).1).2
  · exact ((mem_horizontalZeroLabels p original₂ i).mp (Finset.mem_sdiff.mp h).1).2

/-- A point is a zero of the common arrangement precisely when one compatible
assignment satisfies both of the bounds for unused horizontal zeros. -/
theorem mem_zeroLocus_commonArrangement_iff (p : ι → L × L) (q : κ → L × L)
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ) :
    pointCoordinates p q ∈ zeroLocus L
        ((commonArrangementIdeal m₁ m₂ original₁ original₂ added₁ added₂ k).comap π) ↔
      ∃ f : κ → ι, AssignmentMatches p q f ∧
        m₁ ≤ (horizontalZeroLabels p original₁ \ added₁.image f).card ∧
        m₂ ≤ (horizontalZeroLabels p original₂ \ added₂.image f).card := by
  unfold commonArrangementIdeal
  rw [mem_zeroLocus_comap_iInf_iff]
  constructor
  · rintro ⟨s, hs⟩
    have ho := (arrangementComponent_ker_le_ker_aeval_iff (k := k)
      p q s.val.1.val.1 (s.val.1.val.2 ∪ s.val.2.val.2)).mp hs
    refine ⟨s.val.1.val.1, ho.1, ?_, ?_⟩
    · refine s.val.1.property.2.2.trans (Finset.card_le_card fun i hi ↦ ?_)
      exact Finset.mem_sdiff.mpr
        ⟨(mem_horizontalZeroLabels p original₁ i).mpr
            ⟨s.val.1.property.1 hi, ho.2 i (Finset.mem_union.mpr (Or.inl hi))⟩,
          Finset.disjoint_left.mp s.val.1.property.2.1 hi⟩
    · refine s.val.2.property.2.2.trans (Finset.card_le_card fun i hi ↦ ?_)
      exact Finset.mem_sdiff.mpr
        ⟨(mem_horizontalZeroLabels p original₂ i).mpr
            ⟨s.val.2.property.1 hi, ho.2 i (Finset.mem_union.mpr (Or.inr hi))⟩,
          s.property ▸ Finset.disjoint_left.mp s.val.2.property.2.1 hi⟩
  · rintro ⟨f, hf, h₁, h₂⟩
    obtain ⟨s, hfs, hz⟩ := commonArrangementSection_of_card p m₁ m₂ original₁ original₂ added₁ added₂ f h₁ h₂
    exact ⟨s, (arrangementComponent_ker_le_ker_aeval_iff (k := k)
      p q s.val.1.val.1 (s.val.1.val.2 ∪ s.val.2.val.2)).mpr ⟨hfs ▸ hf, hz⟩⟩

/-- The intersection of the two field-valued loci admits a common
assignment when the original labels are initial segments. -/
theorem zeroLocus_arrangement_inter_eq_commonArrangement
    (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)
    (h₁ : ∀ ⦃i j⦄, i ≤ j → j ∈ original₁ → i ∈ original₁)
    (h₂ : ∀ ⦃i j⦄, i ≤ j → j ∈ original₂ → i ∈ original₂) :
    zeroLocus L ((arrangementIdeal k ι κ m₁ original₁ added₁).comap π) ∩
      zeroLocus L ((arrangementIdeal k ι κ m₂ original₂ added₂).comap π) =
    zeroLocus L ((commonArrangementIdeal m₁ m₂ original₁ original₂ added₁ added₂ k).comap π) := by
  ext c
  let p (i : ι) := (c (.inl (i, false)), c (.inl (i, true)))
  let q (j : κ) := (c (.inr (j, false)), c (.inr (j, true)))
  have hc : pointCoordinates p q = c := pointCoordinates_reconstruct c
  rw [← hc, Set.mem_inter_iff, mem_zeroLocus_arrangement_iff, mem_zeroLocus_arrangement_iff,
    mem_zeroLocus_commonArrangement_iff]
  exact and_isArrangementPoint_iff_exists_sharedAssignment p q m₁ m₂ original₁ original₂ added₁ added₂ h₁ h₂

end Loci

section Radical

variable {k ι κ : Type*} [Field k] [Fintype ι] [Finite κ] [LinearOrder ι]
variable (m₁ m₂ : ℕ) (original₁ original₂ : Finset ι) (added₁ added₂ : Finset κ)

local notation "A" => CoordinateRing k ι κ
local notation "π" => Ideal.Quotient.mk (relations k ι κ)
local notation "I₁" => arrangementIdeal k ι κ m₁ original₁ added₁
local notation "I₂" => arrangementIdeal k ι κ m₂ original₂ added₂
local notation "J" => commonArrangementIdeal m₁ m₂ original₁ original₂ added₁ added₂ k

omit [Fintype ι] [Finite κ] [LinearOrder ι] in
private theorem comap_sup_quotient (I K : Ideal A) : (I ⊔ K).comap π = I.comap π ⊔ K.comap π := by
  let U := I.comap π ⊔ K.comap π
  have hs : Function.Surjective (π) := Ideal.Quotient.mk_surjective
  calc
    _ = (U.map π).comap π := congrArg (Ideal.comap (π)) (Ideal.map_sup_comap_of_surjective (π) hs I K).symm
    _ = U ⊔ Ideal.comap (π) ⊥ := Ideal.comap_map_of_surjective (π) hs U
    _ = U := sup_eq_left.mpr ((Ideal.comap_mono bot_le).trans le_sup_left)

omit [Fintype ι] [Finite κ] in
/-- The common arrangement ideal is radical because its component rings are reduced. -/
theorem commonArrangementIdeal_isRadical : (J).IsRadical := by
  intro a ha
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp ha
  apply Ideal.mem_iInf.mpr
  intro s
  let e := commonArrangementSectionEval m₁ m₂ original₁ original₂ added₁ added₂ k s
  change e a = 0
  apply IsNilpotent.eq_zero
  refine ⟨m, ?_⟩
  rw [← map_pow]
  exact (Ideal.mem_iInf.mp hm) s

/-- The radical of the sum of the two arrangement ideals is the common
arrangement ideal. Algebraic closure is used only for testing zero loci. -/
theorem radical_sup_arrangementIdeal_eq_commonArrangementIdeal
    (h₁ : ∀ ⦃i j⦄, i ≤ j → j ∈ original₁ → i ∈ original₁)
    (h₂ : ∀ ⦃i j⦄, i ≤ j → j ∈ original₂ → i ∈ original₂) :
    (I₁ ⊔ I₂).radical = J := by
  let L := AlgebraicClosure k
  have hl : zeroLocus L ((I₁ ⊔ I₂).comap π) = zeroLocus L ((J).comap π) := by
    rw [comap_sup_quotient]
    calc
      _ = zeroLocus L ((I₁).comap π) ∩ zeroLocus L ((I₂).comap π) := by
        ext x
        change ((I₁).comap π ⊔ (I₂).comap π ≤ RingHom.ker (aeval (R := k) x).toRingHom) ↔
          ((I₁).comap π ≤ RingHom.ker (aeval (R := k) x).toRingHom ∧
            (I₂).comap π ≤ RingHom.ker (aeval (R := k) x).toRingHom)
        exact sup_le_iff
      _ = _ := zeroLocus_arrangement_inter_eq_commonArrangement (k := k) (L := L)
        m₁ m₂ original₁ original₂ added₁ added₂ h₁ h₂
  apply Ideal.comap_injective_of_surjective (π) Ideal.Quotient.mk_surjective
  calc
    _ = ((I₁ ⊔ I₂).comap π).radical := Ideal.comap_radical (π) _
    _ = vanishingIdeal k (zeroLocus L ((I₁ ⊔ I₂).comap π)) :=
      (vanishingIdeal_zeroLocus_eq_radical _).symm
    _ = vanishingIdeal k (zeroLocus L ((J).comap π)) := congrArg (vanishingIdeal k) hl
    _ = ((J).comap π).radical := vanishingIdeal_zeroLocus_eq_radical _
    _ = (J).radical.comap π := (Ideal.comap_radical (π) _).symm
    _ = _ := congrArg (Ideal.comap (π))
      (commonArrangementIdeal_isRadical (k := k) m₁ m₂ original₁ original₂ added₁ added₂).radical

end Radical

end QtSelection.Geometry.Polygraph
