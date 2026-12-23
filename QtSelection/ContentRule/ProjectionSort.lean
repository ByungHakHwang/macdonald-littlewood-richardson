import QtSelection.ContentRule.RightProjections

/-!
# Computing right projections by insertion

The right projections onto the members of a chain of subspaces are computed from a list of right
projections by comparisons that replace two operators `R` and `Q` by
`1 - ((1 - R) * (1 - Q)) ^ m` and `(Q * R) ^ m`. This file proves the linear algebra of this
computation. Right projections in a compatible order are upper triangular in a common basis in which
their images are spanned by basis vectors, and one comparison replaces the images by their sum and
their intersection. Hence the insertion gives the right projections onto the members of the sorted
flag, for every order of insertion, and the power `m = 1` suffices for the reverse of a compatible
order. The last theorems apply this to the chains of subspaces that belong to the pieces of a
tableau. Here it is a hypothesis that the rank of the form on a member of the chain of a piece and a
member of the chain of a later, different piece is at most the dimension of their intersection.
-/

noncomputable section

namespace QtSelection.ContentRule

open Module

universe u

variable {K : Type*} {U : Type u} [Field K] [AddCommGroup U] [Module K U] {ι : Type*}
  {b : Basis ι K U} {X Y : Submodule K U}

section Triangular

/-- The ring of endomorphisms that are upper triangular in the basis `b`. -/
def triangularMaps [LinearOrder ι] [Fintype ι] (b : Basis ι K U) : Subring (Module.End K U) :=
  (Matrix.blockTriangularSubalgebra K K (id : ι → ι)).toSubring.comap
    (LinearMap.toMatrixAlgEquiv b).toRingHom

theorem mem_triangularMaps [LinearOrder ι] [Fintype ι] {Q : Module.End K U} :
    Q ∈ triangularMaps b ↔ ∀ i j, b.repr (Q (b j)) i ≠ 0 → i ≤ j := by
  change (∀ i j, j < i → LinearMap.toMatrixAlgEquiv b Q i j = 0) ↔ _
  simp only [LinearMap.toMatrixAlgEquiv_apply, ne_eq, ← not_lt, not_imp_not]

/-- The diagonal block of `A` on the image of the idempotent `E`. -/
private def block (E A : Module.End K U) : Module.End K (LinearMap.range E) :=
  E.rangeRestrict ∘ₗ A ∘ₗ (LinearMap.range E).subtype

private theorem block_apply (E A : Module.End K U) (x : LinearMap.range E) :
    (block E A x : U) = E (A x) := rfl

private theorem apply_self {E : Module.End K U} (hE : IsIdempotentElem E)
    (x : LinearMap.range E) : E x = x :=
  (LinearMap.IsIdempotentElem.mem_range_iff hE).mp x.2

/-- The splitting of the space into kernel and image of an idempotent. -/
private def split {E : Module.End K U} (hE : IsIdempotentElem E) :
    U ≃ₗ[K] LinearMap.range (1 - E) × LinearMap.range E :=
  .ofLinearMap ((1 - E).rangeRestrict.prod E.rangeRestrict)
    ((LinearMap.range (1 - E)).subtype.coprod (LinearMap.range E).subtype)
    (by
      have h (x : LinearMap.range (1 - E)) : E x = 0 := by
        simpa using apply_self hE.one_sub x
      ext x <;> simp [h, apply_self hE])
    (by ext x; simp)

variable {ι₀ ι₁ : Type} [Fintype ι₀] [Fintype ι₁] [LinearOrder ι₀] [LinearOrder ι₁]

/-- The basis that consists of a basis of the kernel followed by a basis of the image. -/
private def splitBasis {E : Module.End K U} (hE : IsIdempotentElem E)
    (b₀ : Basis ι₀ K (LinearMap.range (1 - E))) (b₁ : Basis ι₁ K (LinearMap.range E)) :
    Basis (ι₀ ⊕ₗ ι₁) K U :=
  ((b₀.prod b₁).map (split hE).symm).reindex toLex

/-- If `A` maps the kernel of `E` into itself and its image is the sum of its intersections
with the kernel and the image of `E`, then `A` is adapted to a basis as soon as its two
diagonal blocks are. -/
private theorem adapted_of_blocks {E A : Module.End K U} (hE : IsIdempotentElem E)
    (hA : IsIdempotentElem A) (h₁ : A * E * A = E * A) (h₂ : E * A * E = E * A)
    (b₀ : Basis ι₀ K (LinearMap.range (1 - E))) (b₁ : Basis ι₁ K (LinearMap.range E))
    (h₀ : block (1 - E) A ∈ triangularMaps b₀ ∧ IsSpanned b₀ (LinearMap.range (block (1 - E) A)))
    (h₀' : block E A ∈ triangularMaps b₁ ∧ IsSpanned b₁ (LinearMap.range (block E A))) :
    A ∈ triangularMaps (splitBasis hE b₀ b₁) ∧
      IsSpanned (splitBasis hE b₀ b₁) (LinearMap.range A) := by
  set b := splitBasis hE b₀ b₁ with hb
  have hb₀ (i) : b (toLex (.inl i)) = b₀ i := by simp [b, splitBasis, split]
  have hb₁ (i) : b (toLex (.inr i)) = b₁ i := by simp [b, splitBasis, split]
  have hr₀ (x i) : b.repr x (toLex (.inl i)) = b₀.repr ((1 - E).rangeRestrict x) i := by
    simp [b, splitBasis, split]
  have hr₁ (x i) : b.repr x (toLex (.inr i)) = b₁.repr (E.rangeRestrict x) i := by
    simp [b, splitBasis, split]
  have h₁ (x) : A (E (A x)) = E (A x) := LinearMap.congr_fun h₁ x
  have h₂ (x) : E (A (E x)) = E (A x) := LinearMap.congr_fun h₂ x
  have hA (x) : A (A x) = A x := LinearMap.congr_fun hA x
  have hE₂ (x) : E (E x) = E x := LinearMap.congr_fun hE x
  have hE₀ (x : LinearMap.range (1 - E)) : E (A x) = 0 := by
    have : E x = 0 := by simpa using apply_self hE.one_sub x
    rw [← h₂, this, map_zero, map_zero]
  refine ⟨mem_triangularMaps.mpr ?_, isSpanned_iff.mpr ?_⟩
  · rintro (i | i) (j | j) h
    · change b.repr (A (b (toLex (.inl j)))) (toLex (.inl i)) ≠ 0 at h
      rw [hr₀, hb₀] at h
      exact Sum.Lex.inl_le_inl_iff.mpr (mem_triangularMaps.mp h₀.1 i j h)
    · exact Sum.Lex.inl_le_inr i j
    · change b.repr (A (b (toLex (.inl j)))) (toLex (.inr i)) ≠ 0 at h
      rw [hr₁, hb₀, show E.rangeRestrict (A (b₀ j)) = 0 from Subtype.ext (hE₀ _)] at h
      simp at h
    · change b.repr (A (b (toLex (.inr j)))) (toLex (.inr i)) ≠ 0 at h
      rw [hr₁, hb₁] at h
      exact Sum.Lex.inr_le_inr_iff.mpr (mem_triangularMaps.mp h₀'.1 i j h)
  · rintro _ ⟨x, rfl⟩ (i | i) h
    · change b.repr (A x) (toLex (.inl i)) ≠ 0 at h
      rw [hr₀] at h
      obtain ⟨y, hy⟩ := isSpanned_iff.mp h₀.2 _ ⟨(1 - E).rangeRestrict (A x), Subtype.ext <| by
        simp [block_apply, h₁, hE₂, hA]⟩ i h
      refine ⟨y, (?_ : _ = b (toLex (.inl i)))⟩
      rw [hb₀, ← hy, block_apply, LinearMap.sub_apply, hE₀, sub_zero, Module.End.one_apply]
    · change b.repr (A x) (toLex (.inr i)) ≠ 0 at h
      rw [hr₁] at h
      obtain ⟨y, hy⟩ := isSpanned_iff.mp h₀'.2 _ ⟨E.rangeRestrict (A x), Subtype.ext <| by
        simp [block_apply, h₂, hA]⟩ i h
      exact ⟨E (A y), (h₁ y).trans ((congrArg Subtype.val hy).trans (hb₁ i).symm)⟩

/-- Taking a diagonal block is multiplicative on the maps that preserve the kernel of `F`. -/
private theorem block_mul {E F A A' : Module.End K U} (hF : IsIdempotentElem F)
    (hE : E = F ∨ E = 1 - F) (h : F * A * F = F * A) (h' : F * A' * F = F * A') :
    block E (A * A') = block E A * block E A' := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have h (y) : F (A (F y)) = F (A y) := LinearMap.congr_fun h y
  have h' (y) : F (A' (F y)) = F (A' y) := LinearMap.congr_fun h' y
  simp only [Module.End.mul_apply, block_apply]
  obtain rfl | rfl := hE
  · rw [h]
  · have hx : F x = 0 := by simpa using apply_self hF.one_sub x
    have : F (A' x) = 0 := by rw [← h', hx, map_zero, map_zero]
    simp [this]

private theorem exists_basis_aux {U : Type u} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] (Qs : List (Module.End K U)) (hQ : ∀ Q ∈ Qs, IsIdempotentElem Q)
    (hc : Qs.Pairwise fun Q Q' ↦ Q' * Q * Q' = Q * Q' ∧ Q * Q' * Q = Q * Q') :
    ∃ (ι : Type) (_ : Fintype ι) (_ : LinearOrder ι) (b : Basis ι K U),
      ∀ Q ∈ Qs, Q ∈ triangularMaps b ∧ IsSpanned b (LinearMap.range Q) := by
  match Qs with
  | [] => exact ⟨Fin (finrank K U), inferInstance, inferInstance, finBasis K U, by simp⟩
  | F :: Qs =>
    obtain ⟨hF, hQ⟩ := List.forall_mem_cons.mp hQ
    obtain ⟨hFQ, hc⟩ := List.pairwise_cons.mp hc
    have hmul {E A A'} (hE : E = F ∨ E = 1 - F) (hA : A ∈ Qs) (hA' : A' ∈ Qs) :=
      block_mul hF hE (hFQ A hA).2 (hFQ A' hA').2
    have ih (E) (hE : E = F ∨ E = 1 - F) := exists_basis_aux (Qs.map (block E))
      (List.forall_mem_map.mpr fun A hA ↦ by
        rw [IsIdempotentElem, ← hmul hE hA hA, hQ A hA])
      (List.pairwise_map.mpr <| hc.imp_of_mem fun {A A'} hA hA' h ↦ by
        have h₁ : F * (A * A') * F = F * (A * A') := by
          rw [← mul_assoc, ← (hFQ A hA).2, mul_assoc _ A' F, mul_assoc _ F, ← mul_assoc F A' F,
            (hFQ A' hA').2, ← mul_assoc]
        have h₂ : F * (A' * A) * F = F * (A' * A) := by
          rw [← mul_assoc, ← (hFQ A' hA').2, mul_assoc _ A F, mul_assoc _ F, ← mul_assoc F A F,
            (hFQ A hA).2, ← mul_assoc]
        rw [← hmul hE hA' hA, ← hmul hE hA hA', ← block_mul hF hE h₂ (hFQ A' hA').2, h.1,
          ← block_mul hF hE h₁ (hFQ A hA).2, h.2]
        exact ⟨rfl, rfl⟩)
    obtain ⟨ι₀, _, _, b₀, h₀⟩ := ih (1 - F) (.inr rfl)
    obtain ⟨ι₁, _, _, b₁, h₁⟩ := ih F (.inl rfl)
    rw [List.forall_mem_map] at h₀ h₁
    refine ⟨ι₀ ⊕ₗ ι₁, inferInstance, inferInstance, splitBasis hF b₀ b₁,
      List.forall_mem_cons.mpr ⟨?_, fun A hA ↦ ?_⟩⟩
    · have h₀ : block (1 - F) F = 0 := by
        ext x
        have hx : F x = 0 := by simpa using apply_self hF.one_sub x
        simp [block_apply, hx]
      have h₁ : block F F = 1 := by
        ext x
        simp [block_apply, apply_self hF]
      refine adapted_of_blocks hF hF (by rw [hF.eq, hF.eq]) (by rw [hF.eq, hF.eq]) b₀ b₁ ?_ ?_
      · rw [h₀, LinearMap.range_zero]
        exact ⟨zero_mem _, isSpanned_bot _⟩
      · rw [h₁, Module.End.one_eq_id, LinearMap.range_id]
        exact ⟨one_mem _, isSpanned_top _⟩
    · exact adapted_of_blocks hF (hQ A hA) (hFQ A hA).1 (hFQ A hA).2 b₀ b₁ (h₀ A hA) (h₁ A hA)
termination_by Qs.length

/-- Idempotents with `Q' * Q * Q' = Q * Q'` and `Q * Q' * Q = Q * Q'` whenever `Q` comes before `Q'`
are upper triangular in a common basis in which their images are spanned by basis vectors. -/
theorem exists_basis_triangularMaps [FiniteDimensional K U] (Qs : List (Module.End K U))
    (hQ : ∀ Q ∈ Qs, IsIdempotentElem Q)
    (hc : Qs.Pairwise fun Q Q' ↦ Q' * Q * Q' = Q * Q' ∧ Q * Q' * Q = Q * Q') :
    ∃ b : Basis (Fin (finrank K U)) K U,
      ∀ Q ∈ Qs, Q ∈ triangularMaps b ∧ IsSpanned b (LinearMap.range Q) := by
  obtain ⟨ι, _, _, b, hb⟩ := exists_basis_aux Qs hQ hc
  let e := Fintype.orderIsoFinOfCardEq ι (finrank_eq_card_basis b).symm
  refine ⟨b.reindex e.symm.toEquiv, fun Q hQ ↦ ⟨mem_triangularMaps.mpr fun i j h ↦ ?_,
    isSpanned_iff.mpr fun x hx i h ↦ ?_⟩⟩
  · exact e.le_iff_le.mp (mem_triangularMaps.mp (hb Q hQ).1 _ _ (by simpa using h))
  · simpa using isSpanned_iff.mp (hb Q hQ).2 x hx (e i) (by simpa using h)

end Triangular

section Powers

variable {B : LinearMap.BilinForm K U} {n m : ℕ} {b : Basis (Fin n) K U} {Q R : Module.End K U}

/-- The operator `Q` is a right projection that is upper triangular in the basis `b`, and its
image is spanned by basis vectors. -/
structure IsAdapted (B : LinearMap.BilinForm K U) (b : Basis (Fin n) K U) (Q : Module.End K U) :
    Prop where
  right : IsRightProjection B (LinearMap.range Q) Q
  triangular : Q ∈ triangularMaps b
  spanned : IsSpanned b (LinearMap.range Q)

private theorem exists_repr_ne_zero {A : Module.End K U} {x : U} {j : Fin n}
    (h : b.repr (A x) j ≠ 0) : ∃ i, b.repr x i ≠ 0 ∧ b.repr (A (b i)) j ≠ 0 := by
  contrapose! h
  rw [← b.sum_repr x, map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hi : b.repr x i = 0
  · rw [hi, zero_mul]
  · rw [h i hi, mul_zero]

/-- The diagonal entry of a product of two upper triangular maps. -/
private theorem diagonal_mul {A A' : Module.End K U} (hA : A ∈ triangularMaps b)
    (hA' : A' ∈ triangularMaps b) {i : Fin n} (h : b.repr ((A * A') (b i)) i ≠ 0) :
    b.repr (A (b i)) i ≠ 0 ∧ b.repr (A' (b i)) i ≠ 0 := by
  obtain ⟨k, hk, hk'⟩ := exists_repr_ne_zero (A := A) (x := A' (b i)) h
  obtain rfl := le_antisymm (mem_triangularMaps.mp hA' k i hk) (mem_triangularMaps.mp hA i k hk')
  exact ⟨hk', hk⟩

private theorem IsAdapted.repr_self (h : IsAdapted B b Q) {i : Fin n}
    (hi : b.repr (Q (b i)) i ≠ 0) : b i ∈ LinearMap.range Q :=
  isSpanned_iff.mp h.spanned _ ⟨_, rfl⟩ i hi

private theorem IsAdapted.one_sub_repr_self (h : IsAdapted B b Q) {i : Fin n}
    (hi : b.repr ((1 - Q) (b i)) i ≠ 0) : b i ∉ LinearMap.range Q :=
  fun hQ ↦ hi (by simp [h.right.fixed _ hQ])

open Classical in
/-- The number of the basis vectors in `X` with an index less than `j`. -/
private def rankBelow (b : Basis (Fin n) K U) (X : Submodule K U) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i ↦ b i ∈ X ∧ i < j).card

private theorem rankBelow_lt {X : Submodule K U} {i j : Fin n} (hj : b j ∈ X) (h : j < i) :
    rankBelow b X j < rankBelow b X i := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk ↦ ?_) |>.mpr ⟨j, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hk.1, hk.2.trans h⟩
  · simpa using ⟨hj, h⟩
  · simp

private theorem rankBelow_lt_finrank {X : Submodule K U} (hX : IsSpanned b X) {j : Fin n}
    (hj : b j ∈ X) : rankBelow b X j < finrank K X := by
  classical
  rw [hX.finrank_eq]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk ↦ ?_) |>.mpr ⟨j, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1
  · simpa using hj
  · simp

/-- The operator `(Q * R) ^ m` is the right projection onto the intersection of the images if `m` is
positive and at least the dimension of the sum of the images. -/
theorem IsAdapted.mul_pow (h : IsAdapted B b Q) (h' : IsAdapted B b R)
    (hm : finrank K (LinearMap.range Q ⊔ LinearMap.range R : Submodule K U) ≤ m) (hm₀ : m ≠ 0) :
    IsRightProjection B (LinearMap.range Q ⊓ LinearMap.range R) ((Q * R) ^ m) := by
  set A := Q * R with hA
  set Z := LinearMap.range Q ⊓ LinearMap.range R with hZ
  set S := LinearMap.range Q ⊔ LinearMap.range R with hS
  have hSs : IsSpanned b S := h.spanned.sup h'.spanned
  have hfix {v} (hv : v ∈ Z) : A v = v := by
    rw [hA, Module.End.mul_apply, h'.right.fixed v hv.2, h.right.fixed v hv.1]
  have hmem {x j} (hj : b.repr (Q x) j ≠ 0) : b j ∈ LinearMap.range Q :=
    isSpanned_iff.mp h.spanned _ ⟨_, rfl⟩ j hj
  have hstep {i j} (hij : b.repr (A (b i)) j ≠ 0) : b j ∈ Z ∨ j < i := by
    obtain hlt | rfl := (mem_triangularMaps.mp (mul_mem h.triangular h'.triangular) j i
      hij).lt_or_eq
    · exact .inr hlt
    · have := diagonal_mul h.triangular h'.triangular hij
      exact .inl ⟨h.repr_self this.1, h'.repr_self this.2⟩
  have hpow (k : ℕ) (x j) (hj : b.repr ((A ^ (k + 1)) x) j ≠ 0) :
      b j ∈ Z ∨ rankBelow b S j + (k + 1) < finrank K S := by
    induction k generalizing j with
    | zero =>
      rw [zero_add, pow_one, hA, Module.End.mul_apply] at hj
      have hjQ := hmem hj
      obtain ⟨i, hi, hij⟩ := exists_repr_ne_zero (A := Q) (x := R x) hj
      have hiR := isSpanned_iff.mp h'.spanned _ ⟨_, rfl⟩ i hi
      obtain hlt | rfl := (mem_triangularMaps.mp h.triangular j i hij).lt_or_eq
      · have h₁ := rankBelow_lt (b := b) (X := S) (Submodule.mem_sup_left hjQ) hlt
        have h₂ := rankBelow_lt_finrank hSs (Submodule.mem_sup_right hiR)
        exact .inr (by omega)
      · exact .inl ⟨hjQ, hiR⟩
    | succ k ih =>
      rw [pow_succ'] at hj
      obtain ⟨i, hi, hij⟩ := exists_repr_ne_zero (A := A) (x := (A ^ (k + 1)) x) hj
      obtain hiZ | hi := ih i hi
      · rw [hfix hiZ, b.repr_self, Finsupp.single_apply_ne_zero] at hij
        exact .inl (hij.1 ▸ hiZ)
      · refine (hstep hij).imp_right fun hlt ↦ ?_
        have := rankBelow_lt (b := b) (X := S) (Submodule.mem_sup_left (hmem hij)) hlt
        omega
  refine ⟨fun x ↦ mem_of_repr (b := b) fun j hj ↦ ?_, fun v hv ↦ ?_, fun v hv w ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
    exact (hpow k x j hj).resolve_right (by omega)
  · rw [Module.End.pow_apply, Function.iterate_fixed (hfix hv)]
  · clear hm hm₀
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, hA, Module.End.mul_apply, h.right.adjoint v hv.1,
        h'.right.adjoint v hv.2, ih]

/-- The operator `1 - ((1 - R) * (1 - Q)) ^ m` is the right projection onto the sum of the images if
`m` is at least the dimension of this sum. -/
theorem IsAdapted.one_sub_pow [FiniteDimensional K U] (hB : B.Nondegenerate)
    (h : IsAdapted B b Q) (h' : IsAdapted B b R)
    (hm : finrank K (LinearMap.range Q ⊔ LinearMap.range R : Submodule K U) ≤ m) :
    IsRightProjection B (LinearMap.range Q ⊔ LinearMap.range R)
      (1 - ((1 - R) * (1 - Q)) ^ m : Module.End K U) := by
  set C := (1 - R) * (1 - Q) with hC
  set S := LinearMap.range Q ⊔ LinearMap.range R with hS
  have hQS : LinearMap.range Q ≤ S := le_sup_left
  have hRS : LinearMap.range R ≤ S := le_sup_right
  have hCS {v} (hv : v ∈ S) : C v ∈ S := by
    have h₁ : v - Q v ∈ S := S.sub_mem hv (hQS ⟨v, rfl⟩)
    exact S.sub_mem h₁ (hRS ⟨_, rfl⟩)
  have hstep {i j} (hi : b i ∈ S) (hij : b.repr (C (b i)) j ≠ 0) : j < i := by
    have hQ := sub_mem (one_mem _) h.triangular
    have hR := sub_mem (one_mem _) h'.triangular
    refine (mem_triangularMaps.mp (mul_mem hR hQ) j i hij).lt_of_ne ?_
    rintro rfl
    have := diagonal_mul hR hQ hij
    exact ((h.spanned.mem_sup_iff h'.spanned).mp hi).elim (h.one_sub_repr_self this.2)
      (h'.one_sub_repr_self this.1)
  have hpow (k : ℕ) {x} (hx : x ∈ S) :
      (C ^ k) x ∈ S ∧ ∀ j, b.repr ((C ^ k) x) j ≠ 0 → rankBelow b S j + k < finrank K S := by
    have hSs : IsSpanned b S := h.spanned.sup h'.spanned
    induction k with
    | zero => exact ⟨hx, fun j hj ↦ rankBelow_lt_finrank hSs (isSpanned_iff.mp hSs x hx j hj)⟩
    | succ k ih =>
      rw [pow_succ']
      refine ⟨hCS ih.1, fun j hj ↦ ?_⟩
      obtain ⟨i, hi, hij⟩ := exists_repr_ne_zero (A := C) (x := (C ^ k) x) hj
      have hiS := isSpanned_iff.mp hSs _ ih.1 i hi
      have h₁ := rankBelow_lt (b := b) (X := S) (isSpanned_iff.mp hSs _ (hCS hiS) j hij)
        (hstep hiS hij)
      have := ih.2 i hi
      omega
  have hzero {x} (hx : x ∈ S) : (C ^ m) x = 0 := by
    refine (Submodule.mem_bot K).mp (mem_of_repr (b := b) fun j hj ↦ ?_)
    have := (hpow m hx).2 j hj
    omega
  have hfix {x} (hx : x ∈ B.orthogonal S) : (C ^ m) x = x := by
    have hQ : Q x = 0 := by
      rw [← LinearMap.mem_ker, h.right.ker_eq hB]
      exact LinearMap.BilinForm.orthogonal_le hQS hx
    have hR : R x = 0 := by
      rw [← LinearMap.mem_ker, h'.right.ker_eq hB]
      exact LinearMap.BilinForm.orthogonal_le hRS hx
    rw [Module.End.pow_apply, Function.iterate_fixed (by simp [hC, hQ, hR])]
  obtain ⟨P, hP⟩ := (exists_isRightProjection_iff hB).mpr <|
    Submodule.disjoint_def.mpr fun x hx hx' ↦ (hfix hx').symm.trans (hzero hx)
  convert hP using 1
  ext x
  have hx : x - P x ∈ B.orthogonal S := by
    rw [← hP.ker_eq hB, LinearMap.mem_ker, map_sub, hP.fixed _ (hP.mem x), sub_self]
  have := hfix hx
  rw [map_sub, hzero (hP.mem x), sub_zero] at this
  simp [this]

end Powers

section Insertion

variable {B : LinearMap.BilinForm K U} {n m : ℕ} {Q R : Module.End K U}
  {Qs Rs : List (Module.End K U)}

/-- The insertion of an operator `Q` into a list. For each member `R` of the list in turn, `R` is
replaced by `1 - ((1 - R) * (1 - Q)) ^ m` and `Q` by `(Q * R) ^ m`. At the end `Q` is appended to
the list. -/
def insertProjection (m : ℕ) : Module.End K U → List (Module.End K U) → List (Module.End K U)
  | Q, [] => [Q]
  | Q, R :: Rs => (1 - ((1 - R) * (1 - Q)) ^ m) :: insertProjection m ((Q * R) ^ m) Rs

/-- The list obtained by inserting operators one after another into the empty list. -/
def insertProjections (m : ℕ) (Qs : List (Module.End K U)) : List (Module.End K U) :=
  Qs.foldl (fun Rs Q ↦ insertProjection m Q Rs) []

theorem insertProjections_concat (m : ℕ) (Qs : List (Module.End K U)) (Q : Module.End K U) :
    insertProjections m (Qs ++ [Q]) = insertProjection m Q (insertProjections m Qs) :=
  List.foldl_concat ..

@[simp] theorem length_insertProjection (m : ℕ) (Q : Module.End K U)
    (Rs : List (Module.End K U)) : (insertProjection m Q Rs).length = Rs.length + 1 := by
  induction Rs generalizing Q with
  | nil => rfl
  | cons R Rs ih => simp [insertProjection, ih]

@[simp] theorem length_insertProjections (m : ℕ) (Qs : List (Module.End K U)) :
    (insertProjections m Qs).length = Qs.length := by
  induction Qs using List.reverseRecOn with
  | nil => rfl
  | append_singleton Qs Q ih => simp [insertProjections_concat, ih]

/-- The operators stay in every ring that contains the inserted ones. This applies to the ring of
maps with integer matrices. -/
theorem insertProjections_mem (S : Subring (Module.End K U)) (m : ℕ) (hQ : ∀ Q ∈ Qs, Q ∈ S) :
    ∀ R ∈ insertProjections m Qs, R ∈ S := by
  have step (Q) (hQ : Q ∈ S) (Rs : List (Module.End K U)) (hRs : ∀ R ∈ Rs, R ∈ S) :
      ∀ R ∈ insertProjection m Q Rs, R ∈ S := by
    induction Rs generalizing Q with
    | nil => simpa [insertProjection] using hQ
    | cons R Rs ih =>
      obtain ⟨hR, hRs⟩ := List.forall_mem_cons.mp hRs
      exact List.forall_mem_cons.mpr ⟨sub_mem (one_mem _) (pow_mem (mul_mem
        (sub_mem (one_mem _) hR) (sub_mem (one_mem _) hQ)) m),
        ih _ (pow_mem (mul_mem hQ hR) m) hRs⟩
  induction Qs using List.reverseRecOn with
  | nil => simp [insertProjections]
  | append_singleton Qs Q ih =>
    rw [insertProjections_concat]
    exact step Q (hQ Q (by simp)) _ (ih fun R hR ↦ hQ R (by simp [hR]))

theorem IsIntegerMap.insertProjections {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Qs : List (Module.End K (κ → K))} (hQ : ∀ Q ∈ Qs, IsIntegerMap Q) (m : ℕ) :
    ∀ R ∈ insertProjections m Qs, IsIntegerMap R := fun R hR ↦
  mem_integerMaps.mp (insertProjections_mem _ m (fun Q h ↦ mem_integerMaps.mpr (hQ Q h)) R hR)

section Adapted

variable [FiniteDimensional K U] {b : Basis (Fin n) K U}

omit [FiniteDimensional K U] in
private theorem isAdapted_of_right (h : IsRightProjection B X Q) (ht : Q ∈ triangularMaps b)
    (hs : IsSpanned b X) : IsAdapted B b Q := by
  obtain rfl := h.range_eq
  exact ⟨h, ht, hs⟩

/-- One comparison sorts the two operators with respect to every basis vector. -/
private theorem IsAdapted.compare (hB : B.Nondegenerate)
    (hm : finrank K (LinearMap.range Q ⊔ LinearMap.range R : Submodule K U) ≤ m) (hm₀ : m ≠ 0)
    (h : IsAdapted B b Q) (h' : IsAdapted B b R) :
    IsAdapted B b (1 - ((1 - R) * (1 - Q)) ^ m) ∧ IsAdapted B b ((Q * R) ^ m) :=
  ⟨isAdapted_of_right (h.one_sub_pow hB h' hm)
    (sub_mem (one_mem _) (pow_mem (mul_mem (sub_mem (one_mem _) h'.triangular)
      (sub_mem (one_mem _) h.triangular)) m)) (h.spanned.sup h'.spanned),
    isAdapted_of_right (h.mul_pow h' hm hm₀) (pow_mem (mul_mem h.triangular h'.triangular) m)
      (h.spanned.inf h'.spanned)⟩

open Classical in
private theorem IsAdapted.insert (hB : B.Nondegenerate) {X : Submodule K U}
    (hm : finrank K X ≤ m) (hm₀ : m ≠ 0) (h : IsAdapted B b Q) (hQX : LinearMap.range Q ≤ X)
    (hRs : ∀ R ∈ Rs, IsAdapted B b R) (hRX : ∀ R ∈ Rs, LinearMap.range R ≤ X) :
    (∀ R ∈ insertProjection m Q Rs, IsAdapted B b R ∧ LinearMap.range R ≤ X) ∧
      ∀ i c, c ≤ Rs.length → (∀ a (ha : a < Rs.length), b i ∈ LinearMap.range Rs[a] ↔ a < c) →
        ∀ a (ha : a < (insertProjection m Q Rs).length),
          b i ∈ LinearMap.range (insertProjection m Q Rs)[a] ↔
            a < c + if b i ∈ LinearMap.range Q then 1 else 0 := by
  induction Rs generalizing Q with
  | nil =>
    refine ⟨by simpa [insertProjection] using ⟨h, hQX⟩, fun i c hc _ a ha ↦ ?_⟩
    obtain rfl : c = 0 := Nat.le_zero.mp hc
    obtain rfl : a = 0 := by simpa [insertProjection] using ha
    split_ifs with hi <;> simpa [insertProjection] using hi
  | cons R Rs ih =>
    obtain ⟨hR, hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hRX₀, hRX⟩ := List.forall_mem_cons.mp hRX
    have hm := (Submodule.finrank_mono (sup_le hQX hRX₀)).trans hm
    have hc := h.compare hB hm hm₀ hR
    obtain ⟨ih₁, ih₂⟩ := ih hc.2
      ((h.mul_pow hR hm hm₀).range_eq.trans_le (inf_le_left.trans hQX)) hRs hRX
    refine ⟨List.forall_mem_cons.mpr ⟨⟨hc.1, (h.one_sub_pow hB hR hm).range_eq.trans_le
      (sup_le hQX hRX₀)⟩, ih₁⟩, fun i c hcR hRc a ha ↦ ?_⟩
    have h₀ := hRc 0 (by simp)
    have hs := h.spanned.mem_sup_iff hR.spanned (i := i)
    rw [← (h.one_sub_pow hB hR hm).range_eq] at hs
    have hi := Submodule.mem_inf (p := LinearMap.range Q) (q := LinearMap.range R) (x := b i)
    rw [← (h.mul_pow hR hm hm₀).range_eq] at hi
    simp only [List.getElem_cons_zero] at h₀
    have ih := ih₂ i (c - 1) (by simp at hcR; omega) fun a ha ↦ by
      have := hRc (a + 1) (by simpa using ha)
      rw [List.getElem_cons_succ] at this
      rw [this]
      omega
    cases a with
    | zero =>
      simp only [insertProjection, List.getElem_cons_zero, hs, h₀]
      split_ifs with hQ <;> simp [hQ]
    | succ a =>
      have := ih a (by simpa [insertProjection] using ha)
      simp only [insertProjection, List.getElem_cons_succ, this, hi, h₀]
      by_cases hQ : b i ∈ LinearMap.range Q <;> by_cases hc : 0 < c <;>
        simp only [hQ, hc, and_true, and_false, ite_true, ite_false] <;> omega

open Classical in
/-- The insertion sorts the operators with respect to every basis vector. At the end, a basis vector
lies in the image of the operator with index `a` if and only if it lies in the images of more than
`a` of the inserted operators. The power is at least the dimension of a subspace that contains all
images. -/
theorem IsAdapted.insertProjections (hB : B.Nondegenerate) {X : Submodule K U}
    (hm : finrank K X ≤ m) (hm₀ : m ≠ 0) (hQs : ∀ Q ∈ Qs, IsAdapted B b Q)
    (hX : ∀ Q ∈ Qs, LinearMap.range Q ≤ X) :
    (∀ R ∈ insertProjections m Qs, IsAdapted B b R ∧ LinearMap.range R ≤ X) ∧
      ∀ i a (ha : a < (insertProjections m Qs).length),
        b i ∈ LinearMap.range (insertProjections m Qs)[a] ↔
          a < Qs.countP fun Q ↦ b i ∈ LinearMap.range Q := by
  induction Qs using List.reverseRecOn with
  | nil => simp [ContentRule.insertProjections]
  | append_singleton Qs Q ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun R hR ↦ hQs R (by simp [hR])) fun R hR ↦ hX R (by simp [hR])
    have := (hQs Q (by simp)).insert hB hm hm₀ (hX Q (by simp)) (fun R hR ↦ (ih₁ R hR).1)
      fun R hR ↦ (ih₁ R hR).2
    simp only [insertProjections_concat]
    refine ⟨this.1, fun i a ha ↦ ?_⟩
    rw [this.2 i _ (by simpa using List.countP_le_length) (ih₂ i) a ha]
    simp [List.countP_append, List.countP_cons]

end Adapted

end Insertion

section Flag

variable {B : LinearMap.BilinForm K U} {m : ℕ} {Qs Qs' : List (Module.End K U)}

/-- The order of a list of operators is compatible if `Q' * Q * Q' = Q * Q'` whenever `Q` comes
before `Q'`. -/
def IsCompatible (Qs : List (Module.End K U)) : Prop :=
  Qs.Pairwise fun Q Q' ↦ Q' * Q * Q' = Q * Q'

/-- The member with index `a` of the flag obtained by sorting a list of subspaces. It is the sum
of the intersections of any `a + 1` terms of the list. -/
def sortedFlag (Xs : List (Submodule K U)) (a : ℕ) : Submodule K U :=
  ⨆ (Ys : List (Submodule K U)) (_ : Ys.Sublist Xs ∧ Ys.length = a + 1), ⨅ X ∈ Ys, X

theorem isSpanned_sortedFlag {Xs : List (Submodule K U)} (hXs : ∀ X ∈ Xs, IsSpanned b X) (a : ℕ) :
    IsSpanned b (sortedFlag Xs a) :=
  .iSup fun _ ↦ .iSup fun h ↦ .iInf fun X ↦ .iInf fun hX ↦ hXs X (h.1.subset hX)

open Classical in
/-- A basis vector lies in the member with index `a` of the sorted flag if and only if it lies in
more than `a` terms of the list. -/
theorem mem_sortedFlag_iff {Xs : List (Submodule K U)} (hXs : ∀ X ∈ Xs, IsSpanned b X) {a : ℕ}
    {i : ι} : b i ∈ sortedFlag Xs a ↔ a < Xs.countP fun X ↦ b i ∈ X := by
  rw [sortedFlag, IsSpanned.mem_iSup_iff fun Ys ↦ .iSup fun h ↦ .iInf fun X ↦ .iInf fun hX ↦
    hXs X (h.1.subset hX)]
  refine ⟨fun ⟨Ys, h⟩ ↦ ?_, fun h ↦ ⟨(Xs.filter fun X ↦ b i ∈ X).take (a + 1), ?_⟩⟩
  · rw [IsSpanned.mem_iSup_iff fun h ↦ .iInf fun X ↦ .iInf fun hX ↦ hXs X (h.1.subset hX)] at h
    obtain ⟨⟨hs, hl⟩, h⟩ := h
    simp only [Submodule.mem_iInf] at h
    have := hs.countP_le (p := fun X ↦ decide (b i ∈ X))
    rw [List.countP_eq_length.mpr fun X hX ↦ decide_eq_true (h X hX)] at this
    omega
  · refine Submodule.mem_iSup_of_mem ⟨(List.take_sublist ..).trans List.filter_sublist, ?_⟩ ?_
    · rw [List.length_take, ← List.countP_eq_length_filter]
      omega
    · simp only [Submodule.mem_iInf]
      exact fun X hX ↦ by simpa using (List.mem_filter.mp (List.mem_of_mem_take hX)).2

variable [FiniteDimensional K U]

/-- Right projections in a compatible order are upper triangular in a common basis in which their
images are spanned by basis vectors. -/
theorem IsCompatible.exists_basis (hB : B.Nondegenerate) (hc : IsCompatible Qs)
    (hQ : ∀ Q ∈ Qs, IsRightProjection B (LinearMap.range Q) Q) :
    ∃ b : Basis (Fin (finrank K U)) K U, ∀ Q ∈ Qs, IsAdapted B b Q := by
  obtain ⟨b, hb⟩ := exists_basis_triangularMaps Qs (fun Q h ↦ (hQ Q h).isIdempotentElem)
    (hc.imp_of_mem fun {Q Q'} h h' hQQ ↦
      ⟨hQQ, (hQ Q h).mul_mul_self hB (hQ Q' h') ((hQ Q' h').mul_mul_eq_iff.mp hQQ)⟩)
  exact ⟨b, fun Q h ↦ ⟨hQ Q h, (hb Q h).1, (hb Q h).2⟩⟩

/-- If some order of the inserted right projections is compatible, then the insertion gives the
right projections onto the members of the sorted flag of their images. -/
theorem IsCompatible.isRightProjection (hB : B.Nondegenerate) (hc : IsCompatible Qs)
    (hQ : ∀ Q ∈ Qs, IsRightProjection B (LinearMap.range Q) Q) (hp : Qs'.Perm Qs)
    (hm : finrank K U ≤ m) (hm₀ : m ≠ 0) {a : ℕ} (ha : a < (insertProjections m Qs').length) :
    IsRightProjection B (sortedFlag (Qs'.map LinearMap.range) a) (insertProjections m Qs')[a] := by
  classical
  obtain ⟨b, hb⟩ := hc.exists_basis hB hQ
  obtain ⟨h₁, h₂⟩ := IsAdapted.insertProjections hB (finrank_top K U |>.trans_le hm) hm₀
    (fun Q h ↦ hb Q (hp.mem_iff.mp h)) fun _ _ ↦ le_top
  have hs : ∀ X ∈ Qs'.map LinearMap.range, IsSpanned b X :=
    List.forall_mem_map.mpr fun Q h ↦ (hb Q (hp.mem_iff.mp h)).spanned
  have h := (h₁ _ (List.getElem_mem ha)).1
  convert h.right using 1
  refine (isSpanned_sortedFlag hs a).ext h.spanned fun i ↦ ?_
  rw [mem_sortedFlag_iff hs, h₂ i a ha, List.countP_map]
  rfl

/-- If some order of the right projections is compatible, then the result does not depend on the
order of insertion. -/
theorem IsCompatible.insertProjections_perm (hB : B.Nondegenerate) (hc : IsCompatible Qs)
    (hQ : ∀ Q ∈ Qs, IsRightProjection B (LinearMap.range Q) Q) (hp : Qs'.Perm Qs)
    (hm : finrank K U ≤ m) (hm₀ : m ≠ 0) :
    insertProjections m Qs' = insertProjections m Qs := by
  classical
  obtain ⟨b, hb⟩ := hc.exists_basis hB hQ
  have hm := (finrank_top K U).trans_le hm
  obtain ⟨h₁, h₂⟩ := IsAdapted.insertProjections hB hm hm₀ (fun Q h ↦ hb Q (hp.mem_iff.mp h))
    fun _ _ ↦ le_top
  obtain ⟨h₁', h₂'⟩ := IsAdapted.insertProjections hB hm hm₀ hb fun _ _ ↦ le_top
  refine List.ext_getElem (by simp [hp.length_eq]) fun a ha ha' ↦ ?_
  have h := (h₁ _ (List.getElem_mem ha)).1
  have h' := (h₁' _ (List.getElem_mem ha')).1
  refine h.right.unique hB (h.spanned.ext h'.spanned (fun i ↦ ?_) ▸ h'.right)
  rw [h₂, h₂', hp.countP_eq]

/-- The insertion of `Q` into a decreasing list of right projections whose images are mapped into
themselves by `Q`. -/
private theorem insertProjection_of_map_le (hB : B.Nondegenerate) (hm : m ≠ 0)
    {Q : Module.End K U} {Rs : List (Module.End K U)}
    (hQ : IsRightProjection B (LinearMap.range Q) Q)
    (hRs : ∀ R ∈ Rs, IsRightProjection B (LinearMap.range R) R)
    (hd : Rs.Pairwise fun R R' ↦ LinearMap.range R' ≤ LinearMap.range R)
    (hQR : ∀ R ∈ Rs, (LinearMap.range R).map Q ≤ LinearMap.range R) :
    insertProjection m Q Rs = insertProjection 1 Q Rs ∧
      (∀ R ∈ insertProjection 1 Q Rs, IsRightProjection B (LinearMap.range R) R) ∧
      ((insertProjection 1 Q Rs).Pairwise fun R R' ↦ LinearMap.range R' ≤ LinearMap.range R) ∧
      ∀ p : Submodule K U → Prop, (∀ X Y, p X → p Y → p (X ⊔ Y)) → (∀ X Y, p X → p Y → p (X ⊓ Y)) →
        p (LinearMap.range Q) → (∀ R ∈ Rs, p (LinearMap.range R)) →
          ∀ R ∈ insertProjection 1 Q Rs, p (LinearMap.range R) := by
  induction Rs generalizing Q with
  | nil => simpa [insertProjection] using hQ
  | cons R Rs ih =>
    obtain ⟨hR, hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨hdR, hd⟩ := List.pairwise_cons.mp hd
    obtain ⟨hQR, hQRs⟩ := List.forall_mem_cons.mp hQR
    have hi := (isRightProjection_mul_iff hQ hR).mpr hQR
    have hs := (isRightProjection_sup_iff hB hQ hR).mpr hQR
    have hi' := hi.range_eq
    have hs' := hs.range_eq
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (hi'.symm ▸ hi) hRs hd fun R' h ↦ by
      rintro _ ⟨x, hx, rfl⟩
      rw [Module.End.mul_apply, hR.fixed x (hdR R' h hx)]
      exact hQRs R' h (Submodule.mem_map_of_mem hx)
    have hpow : ((1 - R) * (1 - Q)) ^ m = (1 - R) * (1 - Q) :=
      IsIdempotentElem.pow_eq (by simpa using hs.isIdempotentElem.one_sub) hm
    simp only [insertProjection, pow_one, hpow, IsIdempotentElem.pow_eq hi.isIdempotentElem hm, h₁,
      List.forall_mem_cons, List.pairwise_cons, hs', true_and]
    refine ⟨⟨hs, h₂⟩, ⟨h₄ (· ≤ _) (fun _ _ ↦ sup_le) (fun _ _ h _ ↦ inf_le_left.trans h)
      (hi'.trans_le (inf_le_left.trans le_sup_left)) fun R' h ↦ (hdR R' h).trans le_sup_right, h₃⟩,
      fun p hsup hinf hQ hR ↦ ⟨hsup _ _ hQ hR.1, h₄ p hsup hinf (hi' ▸ hinf _ _ hQ hR.1) hR.2⟩⟩

/-- If the right projections are inserted in the reverse of a compatible order, then every positive
power `m` gives the same list as `m = 1`. -/
theorem IsCompatible.insertProjections_reverse (hB : B.Nondegenerate) (hc : IsCompatible Qs)
    (hQ : ∀ Q ∈ Qs, IsRightProjection B (LinearMap.range Q) Q) (hm : m ≠ 0) :
    insertProjections m Qs.reverse = insertProjections 1 Qs.reverse := by
  suffices insertProjections m Qs.reverse = insertProjections 1 Qs.reverse ∧
      (∀ R ∈ insertProjections 1 Qs.reverse, IsRightProjection B (LinearMap.range R) R) ∧
      ((insertProjections 1 Qs.reverse).Pairwise fun R R' ↦
        LinearMap.range R' ≤ LinearMap.range R) ∧
      ∀ p : Submodule K U → Prop, (∀ X Y, p X → p Y → p (X ⊔ Y)) → (∀ X Y, p X → p Y → p (X ⊓ Y)) →
        (∀ Q ∈ Qs, p (LinearMap.range Q)) →
          ∀ R ∈ insertProjections 1 Qs.reverse, p (LinearMap.range R) from this.1
  induction Qs with
  | nil => simp [insertProjections]
  | cons Q Qs ih =>
    obtain ⟨hQ, hQs⟩ := List.forall_mem_cons.mp hQ
    obtain ⟨hcQ, hc⟩ := List.pairwise_cons.mp hc
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hc hQs
    simp only [List.reverse_cons, insertProjections_concat, h₁]
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := insertProjection_of_map_le hB hm hQ h₂ h₃ <|
      h₄ (fun X ↦ X.map Q ≤ X)
        (fun X Y hX hY ↦ (Submodule.map_sup X Y Q).trans_le (sup_le_sup hX hY))
        (fun X Y hX hY ↦ (Submodule.map_inf_le Q).trans (inf_le_inf hX hY))
        fun Q' h ↦ (hQs Q' h).mul_mul_eq_iff.mp (hcQ Q' h)
    exact ⟨h₁', h₂', h₃', fun p hs hi hp ↦ h₄' p hs hi (hp Q (by simp))
      (h₄ p hs hi fun Q' h ↦ hp Q' (by simp [h]))⟩

end Flag

section Pieces

variable {W W' : ℕ → Submodule K U}

/-- The iterated sum of chains. The empty sum is the chain with the members `⊤, ⊥, ⊥, …`. -/
def chainSums (Ws : List (ℕ → Submodule K U)) : ℕ → Submodule K U :=
  Ws.foldr chainSum fun j ↦ if j = 0 then ⊤ else ⊥

@[simp] theorem chainSums_cons (W : ℕ → Submodule K U) (Ws : List (ℕ → Submodule K U)) :
    chainSums (W :: Ws) = chainSum W (chainSums Ws) := rfl

@[simp] theorem chainSums_singleton (W : ℕ → Submodule K U) : chainSums [W] = W := by
  funext j
  refine le_antisymm (iSup₂_le fun p hp ↦ ?_) (le_iSup₂_of_le (j, 0) rfl (by simp))
  obtain ⟨j', k⟩ := p
  cases k with
  | zero => exact hp ▸ inf_le_left
  | succ k => simp

variable {P : Type*} {L : List P} {d : P → ℕ} {W : P → ℕ → Submodule K U}

private theorem isSpanned_chainSums (hs : ∀ p ∈ L, ∀ j, IsSpanned b (W p j)) (j : ℕ) :
    IsSpanned b (chainSums (L.map W) j) := by
  induction L generalizing j with
  | nil => cases j <;> simp [chainSums, isSpanned_top, isSpanned_bot]
  | cons p L ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp hs
    exact isSpanned_chainSum hp (ih hs) j

private theorem mem_chainSums_iff (hs : ∀ p ∈ L, ∀ j, IsSpanned b (W p j)) {i : ι} {h : P → ℕ}
    (hh : ∀ p ∈ L, ∀ j, b i ∈ W p j ↔ j ≤ h p) (j : ℕ) :
    b i ∈ chainSums (L.map W) j ↔ j ≤ (L.map h).sum := by
  induction L generalizing j with
  | nil => cases j <;> simp [chainSums, b.ne_zero]
  | cons p L ih =>
    obtain ⟨hp, hs⟩ := List.forall_mem_cons.mp hs
    obtain ⟨hhp, hh⟩ := List.forall_mem_cons.mp hh
    exact mem_chainSum_iff hp (isSpanned_chainSums hs) hhp (ih hs hh) j

variable [FiniteDimensional K U] {B : LinearMap.BilinForm K U} {m : ℕ}
  {Q : P → ℕ → Module.End K U}

/-- The condition for an order in which the piece `p` comes before the piece `q`. Either `p` and `q`
are the same piece, or the rank of the form on two members of their chains with positive indices is
at most the dimension of the intersection of these members. -/
def RankOrdered (B : LinearMap.BilinForm K U) (W : P → ℕ → Submodule K U) (p q : P) : Prop :=
  p = q ∨ ∀ j k, 1 ≤ j → 1 ≤ k →
    finrank K (LinearMap.range (B.domRestrict₁₂ (W p j) (W q k))) ≤
      finrank K (W p j ⊓ W q k : Submodule K U)

/-- The indices `(p, a)` with `a < d p` of the operators of all pieces `p` in a list. -/
def pieceIndices (L : List P) (d : P → ℕ) : List (P × ℕ) :=
  L.flatMap fun p ↦ (List.range (d p)).map (p, ·)

private theorem mem_pieceIndices {s : P × ℕ} : s ∈ pieceIndices L d ↔ s.1 ∈ L ∧ s.2 < d s.1 := by
  obtain ⟨p, a⟩ := s
  simp [pieceIndices]

omit [FiniteDimensional K U] in
/-- An order of the pieces gives an order of the indices of their operators. -/
theorem pairwise_pieceIndices (hL : L.Pairwise (RankOrdered B W)) :
    (pieceIndices L d).Pairwise fun s t ↦ RankOrdered B W s.1 t.1 := by
  refine List.pairwise_flatMap.mpr ⟨fun p _ ↦ List.pairwise_map.mpr ?_, hL.imp fun h s hs t ht ↦ ?_⟩
  · exact List.pairwise_of_forall fun _ _ ↦ .inl rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    exact h

/-- If the pieces are ordered as in `RankOrdered`, then the operators `Q p a` form a compatible
list. The operators of the copies of one piece may come in any order. -/
theorem isCompatible_map (hB : B.Nondegenerate) {S : List (P × ℕ)}
    (hW : ∀ s ∈ S, Antitone (W s.1))
    (hQ : ∀ s ∈ S, IsRightProjection B (W s.1 (s.2 + 1)) (Q s.1 s.2))
    (hS : S.Pairwise fun s t ↦ RankOrdered B W s.1 t.1) :
    IsCompatible (S.map fun s ↦ Q s.1 s.2) := by
  refine List.pairwise_map.mpr (hS.imp_of_mem fun {s t} hs ht h ↦ ?_)
  refine (hQ t ht).mul_mul_eq_iff.mpr ?_
  suffices (W t.1 (t.2 + 1)).map (Q s.1 s.2) = W s.1 (s.2 + 1) ⊓ W t.1 (t.2 + 1) from
    this.trans_le inf_le_right
  obtain h | h := h
  · exact (hQ s hs).map_eq_inf_of_le <| h ▸
      (le_total (t.2 + 1) (s.2 + 1)).imp (fun h ↦ hW s hs h) fun h ↦ hW s hs h
  · exact (hQ s hs).map_eq_inf_of_finrank_le hB (h _ _ (by omega) (by omega))

private theorem countP_range_lt {h d : ℕ} (hd : h ≤ d) :
    (List.range d).countP (fun a ↦ decide (a < h)) = h := by
  rw [← Nat.count, Nat.count_eq_card_filter_range]
  convert Finset.card_range h using 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- The list `L` consists of the pieces with repetitions, the chain `W p` consists of the row spaces
of the piece `p`, and `Q p a` is the right projection onto `W p (a + 1)`. If the operators of the
pieces are inserted in any order, the operator with index `a` is the right projection onto the
member with index `a + 1` of the sum of the chains. The power is at least the dimension of a
subspace `X` that contains the members with index one of all chains. -/
theorem isRightProjection_insertProjections (hB : B.Nondegenerate)
    (hW : ∀ p ∈ L, Antitone (W p)) (h0 : ∀ p ∈ L, W p 0 = ⊤) (hd : ∀ p ∈ L, W p (d p + 1) = ⊥)
    (hQ : ∀ p ∈ L, ∀ a < d p, IsRightProjection B (W p (a + 1)) (Q p a))
    {S S' : List (P × ℕ)} (hS : S.Pairwise fun s t ↦ RankOrdered B W s.1 t.1)
    (hSL : S.Perm (pieceIndices L d)) (hS' : S'.Perm S) {X : Submodule K U}
    (hX : ∀ p ∈ L, W p 1 ≤ X) (hm : finrank K X ≤ m) (hm₀ : m ≠ 0) {a : ℕ}
    (ha : a < (insertProjections m (S'.map fun s ↦ Q s.1 s.2)).length) :
    IsRightProjection B (chainSums (L.map W) (a + 1))
      (insertProjections m (S'.map fun s ↦ Q s.1 s.2))[a] := by
  classical
  have hmem {s} (hs : s ∈ S) := mem_pieceIndices.mp (hSL.mem_iff.mp hs)
  have hQS (s) (hs : s ∈ S) := hQ s.1 (hmem hs).1 s.2 (hmem hs).2
  obtain ⟨b, hb⟩ := (isCompatible_map hB (fun s hs ↦ hW _ (hmem hs).1) hQS hS).exists_basis hB
    (List.forall_mem_map.mpr fun s hs ↦ (hQS s hs).range_eq.symm ▸ hQS s hs)
  rw [List.forall_mem_map] at hb
  have hs (p) (hp : p ∈ L) (j) : IsSpanned b (W p j) := by
    cases j with
    | zero => exact h0 p hp ▸ isSpanned_top b
    | succ j =>
      by_cases hj : j < d p
      · exact (hQ p hp j hj).range_eq ▸
          (hb (p, j) (hSL.mem_iff.mpr (mem_pieceIndices.mpr ⟨hp, hj⟩))).spanned
      · rw [le_bot_iff.mp ((hW p hp (by omega)).trans_eq (hd p hp))]
        exact isSpanned_bot b
  obtain ⟨h₁, h₂⟩ := IsAdapted.insertProjections hB hm hm₀
    (List.forall_mem_map.mpr fun s hs ↦ hb s (hS'.mem_iff.mp hs))
    (List.forall_mem_map.mpr fun s hs ↦ (hQS s (hS'.mem_iff.mp hs)).range_eq.trans_le <|
      (hW _ (hmem (hS'.mem_iff.mp hs)).1 (Nat.succ_le_succ (Nat.zero_le _))).trans
        (hX _ (hmem (hS'.mem_iff.mp hs)).1))
  have h := (h₁ _ (List.getElem_mem ha)).1
  convert h.right using 1
  refine (isSpanned_chainSums hs _).ext h.spanned fun i ↦ ?_
  have hex (p) : ∃ h, p ∈ L → h ≤ d p ∧ ∀ j, b i ∈ W p j ↔ j ≤ h := by
    by_cases hp : p ∈ L
    · obtain ⟨h, hh⟩ := exists_chain_height (b := b) (hW p hp) (h0 p hp) (hd p hp) i
      exact ⟨h, fun _ ↦ hh⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose h hh using hex
  rw [mem_chainSums_iff hs (fun p hp ↦ (hh p hp).2), h₂ i a ha,
    ((hS'.trans hSL).map _).countP_eq, List.countP_map, pieceIndices, List.countP_flatMap,
    Nat.succ_le_iff]
  refine iff_of_eq (congrArg (a < ·) (congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)))
  rw [Function.comp_apply, List.countP_map, ← countP_range_lt (hh p hp).1]
  refine List.countP_congr fun a ha ↦ ?_
  have := (hh p hp).2 (a + 1)
  rw [← (hQ p hp a (List.mem_range.mp ha)).range_eq] at this
  simpa [Nat.succ_le_iff] using this.symm

/-- If the operators of the pieces are inserted in the reverse of the order in `isCompatible_map`,
then the conclusion of `isRightProjection_insertProjections` holds with `m = 1`. -/
theorem isRightProjection_insertProjections_reverse (hB : B.Nondegenerate)
    (hW : ∀ p ∈ L, Antitone (W p)) (h0 : ∀ p ∈ L, W p 0 = ⊤) (hd : ∀ p ∈ L, W p (d p + 1) = ⊥)
    (hQ : ∀ p ∈ L, ∀ a < d p, IsRightProjection B (W p (a + 1)) (Q p a))
    {S : List (P × ℕ)} (hS : S.Pairwise fun s t ↦ RankOrdered B W s.1 t.1)
    (hSL : S.Perm (pieceIndices L d)) {a : ℕ}
    (ha : a < (insertProjections 1 (S.map fun s ↦ Q s.1 s.2).reverse).length) :
    IsRightProjection B (chainSums (L.map W) (a + 1))
      (insertProjections 1 (S.map fun s ↦ Q s.1 s.2).reverse)[a] := by
  have hmem {s} (hs : s ∈ S) := mem_pieceIndices.mp (hSL.mem_iff.mp hs)
  have hQS (s) (hs : s ∈ S) := hQ s.1 (hmem hs).1 s.2 (hmem hs).2
  have h := (isCompatible_map hB (fun s hs ↦ hW _ (hmem hs).1) hQS hS).insertProjections_reverse
    hB (List.forall_mem_map.mpr fun s hs ↦ (hQS s hs).range_eq.symm ▸ hQS s hs)
    (Nat.succ_ne_zero (finrank K U))
  simp only [← h]
  simp only [← List.map_reverse]
  exact isRightProjection_insertProjections hB hW h0 hd hQ hS hSL S.reverse_perm
    (fun _ _ ↦ le_top) ((finrank_top K U).trans_le (Nat.le_succ _)) (Nat.succ_ne_zero _) _

end Pieces

end QtSelection.ContentRule
