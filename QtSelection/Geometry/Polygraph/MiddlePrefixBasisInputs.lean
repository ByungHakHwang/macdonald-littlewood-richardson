import QtSelection.Geometry.Polygraph.CommonBasisAssembly
import QtSelection.Geometry.Polygraph.MiddlePrefixFreeFromCommonBasis
import QtSelection.Geometry.Polygraph.MiddlePrefixGroundRelabel

/-!
# Basis inputs for the middle prefix step

A common basis on the polygraph with one fewer added label supplies all
ground selections. Together with the later quotient basis it gives the
free earlier quotient and the projective kernel used by the comparison.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix mem_labelPrefix prefixArrangementIdeal)

universe u

section GroundSelections

variable (K : Type u) [Field K] (n l : ℕ)

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin l
local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "I" => prefixArrangementIdeal K (n + 1) l
local notation "H" => horizontalDegreeModule K ι κ
local notation "Key" => Fin (n + 2) × Fin (n + 2) × Fin (l + 1)

/-- A common selection for every prefix arrangement on the ground polygraph. -/
def hasPrefixGroundSelections {β : Type*} (ground : Module.Basis β V A) : Prop :=
  ∀ m r k : ℕ, ∃ s : Set β,
    (I m r k).restrictScalars V = Submodule.span V (ground '' s)

private theorem labelPrefix_min_eq (m k : ℕ) :
    labelPrefix m (min k m) = labelPrefix m k := by
  ext i
  simp only [mem_labelPrefix, lt_min_iff, i.isLt, and_true]

/-- The bounded prefix selections of a common basis extend to every count
and prefix size. Counts larger than the rank give the whole ideal. -/
theorem hasPrefixGroundSelections_of_boundedSelections {β : Type*} (ground : Module.Basis β V A)
    (h : ∀ key : Key, ∃ s : Set β,
      (I key.1.val key.2.1.val key.2.2.val).restrictScalars V = Submodule.span V (ground '' s)) :
    hasPrefixGroundSelections K n l ground := by
  intro m r k
  by_cases hm : m ≤ n + 1
  · let key : Key :=
      (⟨m, Nat.lt_succ_of_le hm⟩, ⟨min r (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩,
        ⟨min k l, Nat.lt_succ_of_le (min_le_right _ _)⟩)
    obtain ⟨s, hs⟩ := h key
    change (I m (min r (n + 1)) (min k l)).restrictScalars V = _ at hs
    unfold prefixArrangementIdeal at hs
    rw [labelPrefix_min_eq, labelPrefix_min_eq] at hs
    exact ⟨s, hs⟩
  · have hc : (labelPrefix (n + 1) r).card ≤ n + 1 := by
      simpa using Finset.card_le_univ (labelPrefix (n + 1) r)
    have ht : I m r k = ⊤ := arrangementIdeal_eq_top_of_card_lt K ι κ m _ _
      (hc.trans_lt (Nat.lt_of_not_ge hm))
    refine ⟨Set.univ, ?_⟩
    rw [ht, Set.image_univ, ground.span_eq]
    rfl

/-- Extract a ground basis with all its homogeneous degrees and prefix
selections from the induction hypothesis. -/
theorem exists_homogeneousGroundBasis_of_prefixBasis (h : HasHomogeneousPrefixBasis K n l) :
    ∃ (β : Type u) (ground : Module.Basis β V A) (degree : β → ℕ),
      (∀ i, ground i ∈ H (degree i)) ∧ hasPrefixGroundSelections K n l ground := by
  obtain ⟨β, ground, degree, hDegree, hGround⟩ := h
  exact ⟨β, ground, degree, hDegree,
    hasPrefixGroundSelections_of_boundedSelections K n l ground hGround⟩

/-- A common ground basis supplies the cutoff selection of every special
arrangement on two prefix sets. -/
theorem hasSpecialArrangementGroundBasis_of_prefixSelections {β : Type*} (ground : Module.Basis β V A)
    (h : hasPrefixGroundSelections K n l ground) (r k : ℕ) :
    hasSpecialArrangementGroundBasis K ι κ ground (labelPrefix (n + 1) r) (labelPrefix l k) :=
  fun d ↦ h (d + 1) r k

end GroundSelections

section EarlierQuotient

variable (K : Type u) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin (l + 1)
local notation "V" => VerticalRing K ι
local notation "A" => CoordinateRing K ι κ
local notation "D" => CoordinateRing K ι (Fin l)
local notation "I" => prefixArrangementIdeal K (n + 1) (l + 1)
local notation "earlier" => labelPrefix (l + 1) t.val
local notation "I₀" => arrangementIdeal K ι κ 1 (Singleton.singleton 0 : Finset ι) earlier
local notation "I₁" => arrangementIdeal K ι κ 1 (Singleton.singleton 0 : Finset ι) (insert t earlier)

theorem middlePrefix_earlierArrangement_eq_prefix : I₀ = I 1 1 t.val := by
  unfold prefixArrangementIdeal
  rw [labelPrefix_one_eq_zero]

theorem middlePrefix_laterArrangement_eq_prefix : I₁ = I 1 1 (t.val + 1) := by
  unfold prefixArrangementIdeal
  rw [labelPrefix_one_eq_zero, middlePrefix_insert_earlier_eq]

/-- Positive predecessor rank supplies two ordered original labels. -/
theorem middlePrefix_exists_originalPair {n : ℕ} (hn : 0 < n) :
    ∃ a b : Fin (n + 1), a < b := by
  let b : Fin (n + 1) := ⟨1, by omega⟩
  exact ⟨0, b, Nat.zero_lt_one⟩

/-- A smaller common ground basis and the later common quotient basis give
a free earlier quotient and the projective actual middle kernel. -/
theorem middlePrefix_basisInputs_of_commonGroundBasis {β : Type*} (hn : 0 < n)
    (ground : Module.Basis β V D) (hGround : hasPrefixGroundSelections K n l ground)
    (hLater : HasHomogeneousPrefixQuotientBasis K n (l + 1) (I 1 1 (t.val + 1))) :
    Module.Free V (A ⧸ I₀) ∧
      Module.Projective V ↥(((I₁).map (Ideal.Quotient.mk I₀)).restrictScalars V) := by
  classical
  obtain ⟨a, b, hab⟩ := middlePrefix_exists_originalPair hn
  let : Nontrivial ι := ⟨a, b, ne_of_lt hab⟩
  have hFreeLater : Module.Free V (A ⧸ I₁) := by
    rw [middlePrefix_laterArrangement_eq_prefix K n l t]
    change Module.Free V (A ⧸ (I 1 1 (t.val + 1)).restrictScalars V)
    obtain ⟨_, basis, _, _, _⟩ := hLater
    exact Module.Free.of_basis basis
  have hUniv : labelPrefix (n + 1) (n + 1) = (Finset.univ : Finset ι) := by
    ext i
    simp [i.isLt]
  have hEmpty : labelPrefix l 0 = (∅ : Finset (Fin l)) := by
    ext i
    simp
  have hSpecial : hasSpecialArrangementGroundBasis K ι (Fin l) ground Finset.univ ∅ := by
    rw [← hUniv, ← hEmpty]
    exact hasSpecialArrangementGroundBasis_of_prefixSelections K n l ground hGround (n + 1) 0
  obtain ⟨s, hs⟩ := hGround 1 1 t.val
  unfold prefixArrangementIdeal at hs
  rw [labelPrefix_one_eq_zero] at hs
  let e := (middlePrefixAddedEquiv t).symm
  have hRest : (earlier).map e.toEmbedding =
      (labelPrefix l t.val).map Function.Embedding.inr := by
    ext i
    rw [Finset.mem_map_equiv, ← map_deletedEarlierPrefix t, Finset.mem_map_equiv]
    simp [e]
  have hEarlier := middlePrefix_quotient_free_of_commonGroundBasis K ι κ (Fin l) 0 earlier t
    (middlePrefix_not_mem_earlier t) (labelPrefix l t.val) e (middlePrefixAddedEquiv_symm_t t)
    hRest ground hSpecial s hs hFreeLater
  exact ⟨hEarlier, middlePrefix_kernel_projective K ι κ 0 earlier t hEarlier hFreeLater⟩

end EarlierQuotient

end QtSelection.Geometry.Polygraph
