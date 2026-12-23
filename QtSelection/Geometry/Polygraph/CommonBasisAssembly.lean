import QtSelection.Geometry.Polygraph.FinalHomogeneousBasis
import QtSelection.Geometry.Polygraph.ZeroAddedBasis

/-!
# Restricting homogeneous common bases to each quotient degree

The two quotient maps identify a basis vector in a degree with its original
homogeneous vector. This lets the common-basis step use an ordinary common
basis of the arranged quotient.
-/

noncomputable section

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix prefixArrangementIdeal)

universe u

section QuotientDegree

variable (K : Type u) [Field K] (ι κ : Type*) (J : Ideal (CoordinateRing K ι κ))

local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => horizontalDegreeModule K ι κ
local notation "proj" => horizontalDegreeProjection K ι κ
local notation "J₀" => J.restrictScalars V
local notation "Q" => (A ⧸ J₀)
local notation "q" => Submodule.mkQ J₀

/-- A homogeneous common basis of the quotient restricts to a common basis
in each degree, with the same ideal membership on the retained indices. -/
theorem exists_quotientDegreeBasis_of_homogeneousBasis
    {η β : Type*} (F : η → Ideal A) (hContains : ∀ i, J ≤ F i)
    (hProj : ∀ d a, a ∈ J → proj d a ∈ J)
    (B : Module.Basis β V Q) (degree : β → ℕ)
    (hDegree : ∀ i, ∃ a : H (degree i), q a.val = B i)
    (s : η → Set β)
    (hB : ∀ i, ((F i).restrictScalars V).map q = Submodule.span V (B '' s i))
    (d : ℕ) :
    ∃ B' : Module.Basis {i // degree i = d} V ((H d) ⧸ idealDegreePart (H d) J),
      ∀ i, (idealDegreePart (H d) (F i)).map (idealDegreePart (H d) J).mkQ =
        Submodule.span V (B' '' {j | j.val ∈ s i}) := by
  let D := H d
  let U := idealDegreePart D J
  let π := (proj d).codRestrict D (horizontalDegreeProjection_mem K ι κ d)
  have hπ (x : D) : π x.val = x :=
    Subtype.ext ((mem_horizontalDegreeModule K ι κ d x.val).mp x.property)
  let f : Q →ₗ[V] D ⧸ U := (J₀).liftQ (U.mkQ.comp π) (by
    intro a ha
    exact (Submodule.Quotient.mk_eq_zero (p := U)).mpr (hProj d a ha))
  let g : (D ⧸ U) →ₗ[V] Q := U.liftQ ((q).comp D.subtype) (by
    intro a ha
    exact (Submodule.Quotient.mk_eq_zero (p := J₀)).mpr ha)
  have hf (a : A) : f (q a) = U.mkQ (π a) := rfl
  have hg (a : D) : g (U.mkQ a) = q a.val := rfl
  have hfg (v : D ⧸ U) : f (g v) = v := by
    obtain ⟨x, rfl⟩ := U.mkQ_surjective v
    rw [hg, hf, hπ]
  have hgood (i : β) (hi : degree i = d) : g (f (B i)) = B i := by
    obtain ⟨a, ha⟩ := hDegree i
    let x : D := ⟨a.val, hi ▸ a.property⟩
    change q x.val = B i at ha
    rw [← ha, hf, hπ, hg]
  have hzero (i : β) (hi : degree i ≠ d) : f (B i) = 0 := by
    obtain ⟨a, ha⟩ := hDegree i
    have h0 : proj d a.val = 0 := by
      have he := (mem_horizontalDegreeModule K ι κ (degree i) a.val).mp a.property
      rw [← he, horizontalDegreeProjection_projection, ite_eq_right (Ne.symm hi)]
    have hπ0 : π a.val = 0 := Subtype.ext h0
    rw [← ha, hf, hπ0, map_zero]
  let b : {i // degree i = d} → D ⧸ U := fun i ↦ f (B i.val)
  have hSpanMap (T : Set β) : (Submodule.span V (B '' T)).map f =
      Submodule.span V (b '' {i | i.val ∈ T}) := by
    rw [Submodule.map_span]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      by_cases hd : degree i = d
      · exact Submodule.subset_span ⟨⟨i, hd⟩, hi, rfl⟩
      · rw [hzero i hd]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.subset_span ⟨B i.val, ⟨i.val, hi, rfl⟩, rfl⟩
  have hgf : (g ∘ b) = B ∘ Subtype.val := funext fun i ↦ hgood i.val i.property
  have hInd : LinearIndependent V b :=
    LinearIndependent.of_comp g (hgf.symm ▸ B.linearIndependent.comp _ Subtype.val_injective)
  have hSpan : Submodule.span V (Set.range b) = ⊤ := by
    have hAll := hSpanMap Set.univ
    have hSurj : Function.Surjective f := fun x ↦ ⟨g x, hfg x⟩
    simpa only [Set.image_univ, Set.mem_univ, Set.ofPred_true, B.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hSurj] using hAll.symm
  let B' := Module.Basis.mk hInd hSpan.ge
  refine ⟨B', ?_⟩
  intro i
  have hb' : (B' : {j // degree j = d} → D ⧸ U) = b := funext fun j ↦ Module.Basis.mk_apply _ _ j
  rw [hb']
  apply le_antisymm
  · rw [← hSpanMap, ← hB]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨q x.val, ⟨x.val, hx, rfl⟩, ?_⟩
    rw [hf, hπ]
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have hj' : B j.val ∈ ((F i).restrictScalars V).map q := by
      rw [hB]
      exact Submodule.subset_span ⟨j.val, hj, rfl⟩
    obtain ⟨y, hy, hqy⟩ := Submodule.mem_map.mp hj'
    obtain ⟨a, ha⟩ := hDegree j.val
    let x : D := ⟨a.val, (congrArg (fun e ↦ a.val ∈ H e) j.property).mp a.property⟩
    have hx : q x.val = B j.val := ha
    have hdiff : x.val - y ∈ J := (Submodule.Quotient.eq J₀).mp (hx.trans hqy.symm)
    have hxF : x.val ∈ F i := by
      have hSum := (F i).add_mem (hContains i hdiff) hy
      rwa [sub_add_cancel] at hSum
    refine ⟨x, hxF, ?_⟩
    change U.mkQ x = f (B j.val)
    rw [← hx, hf, hπ]

end QuotientDegree

section Final

variable (K : Type u) [Field K] (n l : ℕ)

local notation "ι" => Fin (n + 1)
local notation "κ" => Fin l
local notation "A" => CoordinateRing K ι κ
local notation "V" => VerticalRing K ι
local notation "H" => horizontalDegreeModule K ι κ
local notation "I" => prefixArrangementIdeal K (n + 1) l
local notation "J" => (Ideal.span {originalHorizontalCoordinate K ι κ 0} : Ideal A)
local notation "JS" => Submodule.restrictScalars V (J : Submodule A A)
local notation "Key" => Fin (n + 2) × Fin (n + 2) × Fin (l + 1)

variable {β : Type u}

/-- A homogeneous common basis in one of the actual quotients by a prefix
cut. The reduced arrangement ideals are indexed by the remaining prefixes. -/
def HasHomogeneousPrefixQuotientBasis (L : Ideal A) : Prop :=
  ∃ (α : Type u) (B : Module.Basis α V (A ⧸ L.restrictScalars V)) (degrees : α → ℕ),
    (∀ i, ∃ a : H (degrees i), (L.restrictScalars V).mkQ a.val = B i) ∧
    ∀ key : Key, ∃ s : Set α,
      ((I key.1.val key.2.1.val key.2.2.val ⊔ L).radical.restrictScalars V).map
        (L.restrictScalars V).mkQ = Submodule.span V (B '' s)

/-- Haiman's last step from a homogeneous common basis in the actual
last quotient to one in the whole polygraph. -/
theorem exists_finalHomogeneousPrefixBasis (hn : 0 < n)
    (B : Module.Basis β V (A ⧸ JS)) (degree : β → ℕ)
    (hDegree : ∀ i, ∃ a : H (degree i), (JS).mkQ a.val = B i)
    (hB : ∀ key : Key, ∃ s : Set β,
      ((I key.1.val key.2.1.val key.2.2.val ⊔ J).radical.restrictScalars V).map
        (JS).mkQ = Submodule.span V (B '' s)) :
    HasHomogeneousPrefixBasis K n l := by
  classical
  choose s hs using hB
  apply exists_finalHomogeneousPrefixBasis_of_degreeBases K n l hn
  intro d
  let F : Key → Ideal A := fun key ↦ (I key.1.val key.2.1.val key.2.2.val ⊔ J).radical
  obtain ⟨B', hB'⟩ := exists_quotientDegreeBasis_of_homogeneousBasis K ι κ J F
    (fun _ ↦ le_sup_right.trans Ideal.le_radical)
    (fun e a ha ↦ horizontalDegreeProjection_mem_principalArrangement K ι κ 0 e a ha)
    B degree hDegree s hs d
  exact ⟨_, B', fun i ↦ ⟨_, hB' i⟩⟩

/-- The last quotient common basis suffices for the original polygraph. -/
theorem hasHomogeneousPrefixBasis_of_lastPrefixQuotient (hn : 0 < n)
    (h : HasHomogeneousPrefixQuotientBasis K n l J) : HasHomogeneousPrefixBasis K n l := by
  obtain ⟨α, B, degrees, hDegree, hB⟩ := h
  exact exists_finalHomogeneousPrefixBasis K n l hn B degrees hDegree hB

end Final

section OneSection

open MvPolynomial

variable (K : Type u) [Field K] (ι κ : Type*) [Unique (κ → ι)]

private theorem uniqueSectionHorizontalBasis_mem_degree (e : ι →₀ ℕ) :
    uniqueSectionHorizontalBasis K ι κ e ∈ horizontalDegreeModule K ι κ e.degree := by
  rw [mem_horizontalDegreeModule, horizontalDegreeProjection_apply]
  apply evalHorizontalSections_injective K ι κ
  funext f
  rw [evalHorizontalSections_component, Unique.eq_default f]
  let g := uniqueSectionCoordinateAxesEquiv K ι κ
  have he : g (uniqueSectionHorizontalBasis K ι κ e) = monomial e 1 := by
    rw [uniqueSectionHorizontalBasis, Module.Basis.map_apply]
    change g (g.symm ((basisMonomials ι (VerticalRing K ι)) e)) = monomial e 1
    rw [g.apply_symm_apply]
    rfl
  have hf : evalHorizontalSections K ι κ (uniqueSectionHorizontalBasis K ι κ e) default =
      monomial e 1 := by
    change MvPolynomial.map (algebraMap (VerticalRing K ι) (FractionRing (VerticalRing K ι)))
      (g (uniqueSectionHorizontalBasis K ι κ e)) = _
    rw [he, map_monomial, map_one]
  rw [hf]
  exact homogeneousComponent_eq_self (isHomogeneous_monomial _ rfl)

end OneSection

section Base

variable (K : Type u) [Field K]

private theorem hasHomogeneousPrefixBasis_of_smallIndex (n l : ℕ) {β : Type}
    (B : Module.Basis β (VerticalRing K (Fin (n + 1))) (CoordinateRing K (Fin (n + 1)) (Fin l)))
    (degrees : β → ℕ)
    (hDegree : ∀ i, B i ∈ horizontalDegreeModule K (Fin (n + 1)) (Fin l) (degrees i))
    (hB : ∀ key : Fin (n + 2) × Fin (n + 2) × Fin (l + 1), ∃ s : Set β,
      (prefixArrangementIdeal K (n + 1) l key.1.val key.2.1.val key.2.2.val).restrictScalars
        (VerticalRing K (Fin (n + 1))) = Submodule.span _ (B '' s)) :
    HasHomogeneousPrefixBasis K n l := by
  let e : β ≃ ULift.{u} β := Equiv.ulift.symm
  refine ⟨ULift.{u} β, B.reindex e, degrees ∘ ULift.down, ?_, ?_⟩
  · intro i
    rw [Module.Basis.reindex_apply]
    exact hDegree i.down
  · intro key
    obtain ⟨s, hs⟩ := hB key
    refine ⟨e '' s, ?_⟩
    rw [hs, Set.image_image]
    congr 1
    apply Set.image_congr
    intro i _
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]

/-- The induction starts with the horizontal monomial basis when there are
no additional labels. -/
theorem hasHomogeneousPrefixBasis_noAdded (n : ℕ) :
    HasHomogeneousPrefixBasis K n 0 := by
  let : Unique (Fin 0 → Fin (n + 1)) :=
    { default := fun i ↦ i.elim0
      uniq := fun _ ↦ funext (fun i ↦ i.elim0) }
  refine hasHomogeneousPrefixBasis_of_smallIndex K n 0
    (uniqueSectionHorizontalBasis K (Fin (n + 1)) (Fin 0)) Finsupp.degree
    (uniqueSectionHorizontalBasis_mem_degree K (Fin (n + 1)) (Fin 0)) ?_
  rintro ⟨m, r, k⟩
  have hk : labelPrefix 0 k.val = ∅ := Finset.eq_empty_of_forall_notMem fun i ↦ i.elim0
  change ∃ s : Set (Fin (n + 1) →₀ ℕ),
    (arrangementIdeal K (Fin (n + 1)) (Fin 0) m.val (labelPrefix (n + 1) r.val)
      (labelPrefix 0 k.val)).restrictScalars _ =
        Submodule.span _ (uniqueSectionHorizontalBasis K (Fin (n + 1)) (Fin 0) '' s)
  rw [hk]
  exact ⟨_, arrangementIdeal_empty_added_common_basis K (Fin (n + 1)) (Fin 0) m.val (labelPrefix (n + 1) r.val)⟩

/-- A polygraph with one original label is one section even when additional
labels are present. Its horizontal monomials also form a common basis. -/
theorem hasHomogeneousPrefixBasis_oneOriginal (l : ℕ) :
    HasHomogeneousPrefixBasis K 0 l := by
  let : Unique (Fin l → Fin 1) :=
    { default := fun _ ↦ 0
      uniq := fun _ ↦ funext (fun _ ↦ Subsingleton.elim _ _) }
  let b := uniqueSectionHorizontalBasis K (Fin 1) (Fin l)
  refine hasHomogeneousPrefixBasis_of_smallIndex K 0 l b Finsupp.degree
    (uniqueSectionHorizontalBasis_mem_degree K (Fin 1) (Fin l)) ?_
  rintro ⟨m, r, k⟩
  let o := labelPrefix 1 r.val
  let a := labelPrefix l k.val
  change ∃ s : Set (Fin 1 →₀ ℕ),
    (arrangementIdeal K (Fin 1) (Fin l) m.val o a).restrictScalars _ = Submodule.span _ (b '' s)
  by_cases ha : a = ∅
  · rw [ha]
    exact ⟨_, arrangementIdeal_empty_added_common_basis K (Fin 1) (Fin l) m.val o⟩
  by_cases hm : m.val = 0
  · refine ⟨∅, ?_⟩
    simp [hm, arrangementIdeal_zero]
  have hTop : arrangementIdeal K (Fin 1) (Fin l) m.val o a = ⊤ := by
    apply top_unique
    intro p _
    rw [mem_arrangementIdeal_iff]
    intro s
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    have hEmpty : s.val.2 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      exact Finset.disjoint_left.mp s.property.2.1 hi
        (Finset.mem_image.mpr ⟨j, hj, Subsingleton.elim _ _⟩)
    have hCard := s.property.2.2
    exact (hm (by simpa [hEmpty] using hCard)).elim
  refine ⟨Set.univ, ?_⟩
  rw [hTop, Set.image_univ, b.span_eq]
  rfl

end Base

end QtSelection.Geometry.Polygraph
