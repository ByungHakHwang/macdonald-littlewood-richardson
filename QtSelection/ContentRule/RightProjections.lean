import QtSelection.ContentRule.Readings

/-!
# Right projections for a bilinear form

Let `B` be a nondegenerate bilinear form on a finite-dimensional space, which need not
be symmetric. The right projection onto a subspace `X` is the projection with image `X`
and kernel `{w | B v w = 0 for all v ∈ X}`. This file proves the properties of right
projections that are used for the projections of the content rule: existence and
uniqueness, the trace, the passage to a dual subspace and to a space of readings, and the
formulas for the right projections onto the intersection and the sum of two subspaces.
It also shows that the form `E` is nondegenerate. The last sections construct a common
adapted basis of two chains of subspaces, compare the dimensions of the sum of two chains,
and introduce the linear maps with integer matrices.
-/

noncomputable section

namespace QtSelection.ContentRule

open Module

section RowForm

private theorem precedes_irrefl (p : Position) : ¬ Precedes p p := by
  obtain ⟨r, i⟩ := p
  cases r <;> simp [Precedes]

private theorem Precedes.trans {p q r : Position} (h : Precedes p q) (h' : Precedes q r) :
    Precedes p r := by
  obtain ⟨p, i⟩ := p
  obtain ⟨q, j⟩ := q
  obtain ⟨r, k⟩ := r
  cases p <;> cases q <;> cases r <;> simp [Precedes] at h h' ⊢ <;> omega

/-- The form `E` is nondegenerate. The differences `w i - w (pr i)` determine `w`. -/
theorem rowForm_nondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Position}
    (_hpos : Function.Injective pos) (K : Type*) [Field K] : (rowForm pos K).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.coe_mulVecLin, injective_iff_map_eq_zero]
  intro w hw
  have hwf : WellFounded fun i j ↦ Precedes (pos i) (pos j) :=
    have : IsTrans ι fun i j ↦ Precedes (pos i) (pos j) := ⟨fun _ _ _ ↦ Precedes.trans⟩
    have : Std.Irrefl fun i j ↦ Precedes (pos i) (pos j) := ⟨fun _ ↦ precedes_irrefl _⟩
    Finite.wellFounded_of_trans_of_irrefl _
  funext i
  induction i using hwf.induction with
  | _ i ih =>
    have h := congrFun hw i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Pi.zero_apply] at h
    rw [Finset.sum_eq_zero fun j _ ↦ ?_, sub_zero] at h
    · exact h
    · split_ifs with hj
      · exact ih j hj.1
      · rfl

end RowForm

universe u

variable {K U' : Type*} {U : Type u} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup U'] [Module K U']
  {B : LinearMap.BilinForm K U} {X Y : Submodule K U} {Q Q' : U →ₗ[K] U}

section Basic

theorem IsRightProjection.isProj (h : IsRightProjection B X Q) : LinearMap.IsProj X Q :=
  ⟨h.mem, h.fixed⟩

theorem IsRightProjection.range_eq (h : IsRightProjection B X Q) : LinearMap.range Q = X :=
  h.isProj.range

theorem IsRightProjection.isIdempotentElem (h : IsRightProjection B X Q) : IsIdempotentElem Q :=
  h.isProj.isIdempotentElem

variable [FiniteDimensional K U]

theorem IsRightProjection.ker_eq (hB : B.Nondegenerate) (h : IsRightProjection B X Q) :
    LinearMap.ker Q = B.orthogonal X := by
  refine Submodule.eq_of_le_of_finrank_eq (fun w hw v hv ↦ ?_) ?_
  · change B v w = 0
    rw [← h.adjoint v hv, LinearMap.mem_ker.mp hw, map_zero]
  · have h₁ := Q.finrank_range_add_finrank_ker
    rw [h.range_eq] at h₁
    rw [LinearMap.BilinForm.finrank_orthogonal hB]
    omega

/-- A map is the right projection onto `X` if and only if it is idempotent, its image is `X`, and
its kernel is the orthogonal space of `X`. -/
theorem isRightProjection_iff (hB : B.Nondegenerate) : IsRightProjection B X Q ↔
    IsIdempotentElem Q ∧ LinearMap.range Q = X ∧ LinearMap.ker Q = B.orthogonal X := by
  refine ⟨fun h ↦ ⟨h.isIdempotentElem, h.range_eq, h.ker_eq hB⟩, fun ⟨h, hX, hk⟩ ↦ ?_⟩
  subst hX
  refine ⟨fun w ↦ ⟨w, rfl⟩, fun v ↦ (LinearMap.IsIdempotentElem.mem_range_iff h).mp,
    fun v hv w ↦ ?_⟩
  have hw : Q w - w ∈ LinearMap.ker Q := by
    rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, h.eq, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  exact (hk ▸ hw) v hv

/-- The right projection onto a subspace is unique. -/
theorem IsRightProjection.unique (hB : B.Nondegenerate) (h : IsRightProjection B X Q)
    (h' : IsRightProjection B X Q') : Q = Q' :=
  LinearMap.IsIdempotentElem.ext h.isIdempotentElem h'.isIdempotentElem
    ⟨h.range_eq.trans h'.range_eq.symm, (h.ker_eq hB).trans (h'.ker_eq hB).symm⟩

/-- The right projection onto `X` exists if and only if `X` meets its orthogonal space
in zero. -/
theorem exists_isRightProjection_iff (hB : B.Nondegenerate) :
    (∃ Q, IsRightProjection B X Q) ↔ Disjoint X (B.orthogonal X) := by
  refine ⟨fun ⟨Q, h⟩ ↦ h.ker_eq hB ▸ h.isProj.isCompl.disjoint, fun h ↦ ?_⟩
  have hX := Submodule.finrank_le X
  have hc : IsCompl X (B.orthogonal X) := ⟨h, codisjoint_iff.mpr <|
    Submodule.eq_top_of_disjoint _ _ (by rw [LinearMap.BilinForm.finrank_orthogonal hB]; omega) h⟩
  exact ⟨X.projection _ hc, (isRightProjection_iff hB).mpr
    ⟨Submodule.isIdempotentElem_projection hc, Submodule.range_projection hc,
      Submodule.ker_projection hc⟩⟩

/-- The trace of a right projection is the dimension of its image. -/
theorem IsRightProjection.trace (h : IsRightProjection B X Q) :
    LinearMap.trace K U Q = Module.finrank K X :=
  h.isProj.trace

omit [FiniteDimensional K U] in
/-- The right projection onto the line spanned by a vector `v` with `B v v = 1`. -/
theorem isRightProjection_span_singleton {v : U} (hv : B v v = 1) :
    IsRightProjection B (K ∙ v) ((B v).smulRight v) where
  mem w := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  fixed w hw := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [hv]
  adjoint w hw u := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [hv, mul_comm]

omit [FiniteDimensional K U] in
/-- The right projection onto `X` obtained from the one onto the subspace `X'` that is dual
to `X` under `J`. -/
theorem IsRightProjection.of_dual [FiniteDimensional K U'] (_hB : B.Nondegenerate)
    {B' : LinearMap.BilinForm K U'} (hB' : B'.Nondegenerate) {X' : Submodule K U'} (J : U ≃ₗ[K] U')
    (hX' : X'.comap J.toLinearMap = B.orthogonal X) (hX : X.map J.toLinearMap = B'.orthogonal X')
    {P' : U' →ₗ[K] U'} (h : IsRightProjection B' X' P') :
    IsRightProjection B X (LinearMap.id - J.symm.toLinearMap ∘ₗ P' ∘ₗ J.toLinearMap) := by
  have hP (v) (hv : v ∈ X) : P' (J v) = 0 := by
    rw [← LinearMap.mem_ker, h.ker_eq hB', ← hX]
    exact Submodule.mem_map_of_mem hv
  refine ⟨fun w ↦ ?_, fun v hv ↦ by simp [hP v hv], fun v hv w ↦ ?_⟩
  · have hw : J w - P' (J w) ∈ X.map J.toLinearMap := by
      rw [hX, ← h.ker_eq hB', LinearMap.mem_ker, map_sub, h.fixed _ (h.mem _), sub_self]
    obtain ⟨x, hx, hw⟩ := hw
    have : w - J.symm (P' (J w)) = x := J.injective (by simpa using hw.symm)
    simpa [this] using hx
  · have hw : J.symm (P' (J w)) ∈ X'.comap J.toLinearMap := by simpa using h.mem (J w)
    rw [hX'] at hw
    have := hw v hv
    simpa [LinearMap.sub_apply, map_sub] using this

end Basic

section Readings

variable {B' : LinearMap.BilinForm K U'} {L : Submodule K U'} {S : Submodule K U}
  {p : U →ₗ[K] U} {r : U →ₗ[K] U'} {i : U' →ₗ[K] U}

/-- The passage from readings to row spaces. Here `p`, `r` and `i` are the maps `Π`, `ρ` and `ι`,
and `L` is the space of readings. The equations `E(v, Π w) = E(v, w)` and `E(v, ι y) = E(ρ v, y)`
for `v ∈ S` are contained in the hypotheses `hp` and `hE`. -/
theorem IsRightProjection.of_reading (hp : IsRightProjection B S p) (hr : ∀ w, r (p w) = r w)
    (hi : ∀ y, i y ∈ S) (hri : ∀ y, r (i y) = y) (hE : ∀ v ∈ S, ∀ y, B v (i y) = B' (r v) y)
    {P : U' →ₗ[K] U'} (h : IsRightProjection B' L P) :
    IsRightProjection B (S ⊓ L.comap r) (p - i ∘ₗ (LinearMap.id - P) ∘ₗ r) := by
  refine ⟨fun w ↦ ⟨S.sub_mem (hp.mem w) (hi _), ?_⟩, fun v hv ↦ ?_, fun v hv w ↦ ?_⟩
  · simpa [hr, hri] using h.mem (r w)
  · simp [hp.fixed v hv.1, h.fixed _ hv.2]
  · simp [hp.adjoint v hv.1, hE v hv.1, h.adjoint _ hv.2]

/-- The operator `Π - ι J⁻¹ P' J ρ` is a right projection. It is obtained from the right projection
`P'` onto the space `L'` that is dual to the space of readings `L` under `J`. -/
theorem IsRightProjection.of_dual_reading {U'' : Type*} [AddCommGroup U''] [Module K U'']
    [FiniteDimensional K U''] (hp : IsRightProjection B S p) (hr : ∀ w, r (p w) = r w)
    (hi : ∀ y, i y ∈ S) (hri : ∀ y, r (i y) = y) (hE : ∀ v ∈ S, ∀ y, B v (i y) = B' (r v) y)
    (hB' : B'.Nondegenerate) {B'' : LinearMap.BilinForm K U''} (hB'' : B''.Nondegenerate)
    {L' : Submodule K U''} (J : U' ≃ₗ[K] U'') (hL' : L'.comap J.toLinearMap = B'.orthogonal L)
    (hL : L.map J.toLinearMap = B''.orthogonal L') {P' : U'' →ₗ[K] U''}
    (h : IsRightProjection B'' L' P') : IsRightProjection B (S ⊓ L.comap r)
      (p - i ∘ₗ J.symm.toLinearMap ∘ₗ P' ∘ₗ J.toLinearMap ∘ₗ r) := by
  convert hp.of_reading hr hi hri hE (h.of_dual hB' hB'' J hL' hL) using 2
  rw [sub_sub_cancel]
  rfl

/-- The passage from row spaces to readings, with the notation of
`IsRightProjection.of_reading`. The hypothesis `h₀` says that `E` is nondegenerate on the
vectors of `S` with zero readings. -/
theorem IsRightProjection.reading (hi : ∀ y, i y ∈ S) (hri : ∀ y, r (i y) = y)
    (hE : ∀ v ∈ S, ∀ y, B v (i y) = B' (r v) y)
    (h₀ : ∀ w ∈ S, r w = 0 → (∀ v ∈ S, r v = 0 → B v w = 0) → w = 0)
    {R : U →ₗ[K] U} (h : IsRightProjection B (S ⊓ L.comap r) R) :
    IsRightProjection B' L (r ∘ₗ R ∘ₗ i) := by
  have hiL (y) (hy : y ∈ L) : i y ∈ S ⊓ L.comap r := ⟨hi y, by simpa [hri] using hy⟩
  refine ⟨fun y ↦ (h.mem (i y)).2, fun y hy ↦ ?_, fun u hu y ↦ ?_⟩
  · simp [h.fixed _ (hiL y hy), hri]
  · set w := i y - R (i y) with hw
    have hwS : w ∈ S := S.sub_mem (hi y) (h.mem _).1
    have hwE (v) (hv : v ∈ S ⊓ L.comap r) : B v w = 0 := by simp [hw, h.adjoint v hv]
    have hrw : r w = y - r (R (i y)) := by simp [hw, hri]
    have hw₀ : w - i (r w) = 0 := by
      refine h₀ _ (S.sub_mem hwS (hi _)) (by simp [hri]) fun v hv hv₀ ↦ ?_
      rw [map_sub, hwE v ⟨hv, by simp [hv₀]⟩, hE v hv, hv₀]
      simp
    have := hE (i u) (hi u) (r w)
    rw [← sub_eq_zero.mp hw₀, hwE _ (hiL u hu), hri, hrw, map_sub] at this
    exact (sub_eq_zero.mp this.symm).symm

end Readings

section Comparison

/-- The identity `Q' * Q * Q' = Q * Q'` says that `Q` maps the image of `Q'` into itself. -/
theorem IsRightProjection.mul_mul_eq_iff (h' : IsRightProjection B Y Q') :
    (Q' * Q * Q' : Module.End K U) = Q * Q' ↔ Y.map Q ≤ Y := by
  rw [mul_assoc, ← Module.End.mem_invtSubmodule_iff_map_le]
  exact h'.isProj.mem_invtSubmodule_iff.symm

/-- The product `Q * Q'` is the right projection onto the intersection if and only if `Q` maps the
image of `Q'` into itself. -/
theorem isRightProjection_mul_iff (h : IsRightProjection B X Q) (h' : IsRightProjection B Y Q') :
    IsRightProjection B (X ⊓ Y) (Q * Q' : Module.End K U) ↔ Y.map Q ≤ Y := by
  refine ⟨?_, fun hY ↦ ⟨fun w ↦ ⟨h.mem _, hY (Submodule.mem_map_of_mem (h'.mem w))⟩,
    fun v hv ↦ ?_, fun v hv w ↦ ?_⟩⟩
  · rintro hQ _ ⟨y, hy, rfl⟩
    simpa [h'.fixed y hy] using (hQ.mem y).2
  · rw [Module.End.mul_apply, h'.fixed v hv.2, h.fixed v hv.1]
  · rw [Module.End.mul_apply, h.adjoint v hv.1, h'.adjoint v hv.2]

/-- The kernel of `Q` is contained in the kernel of `Q * Q'` if `Q` maps the image of `Q'`
into itself. -/
theorem IsRightProjection.mul_mul_self [FiniteDimensional K U] (hB : B.Nondegenerate)
    (h : IsRightProjection B X Q) (h' : IsRightProjection B Y Q') (hY : Y.map Q ≤ Y) :
    (Q * Q' * Q : Module.End K U) = Q * Q' := by
  refine (LinearMap.IsIdempotentElem.comp_eq_left_iff h.isIdempotentElem _).mpr ?_
  rw [h.ker_eq hB, ((isRightProjection_mul_iff h h').mpr hY).ker_eq hB]
  exact LinearMap.BilinForm.orthogonal_le inf_le_left

/-- The operator `1 - (1 - Q') * (1 - Q)` is the right projection onto the sum if and only if `Q`
maps the image of `Q'` into itself. -/
theorem isRightProjection_sup_iff [FiniteDimensional K U] (hB : B.Nondegenerate)
    (h : IsRightProjection B X Q) (h' : IsRightProjection B Y Q') :
    IsRightProjection B (X ⊔ Y) (1 - (1 - Q') * (1 - Q) : Module.End K U) ↔ Y.map Q ≤ Y := by
  have hD (w) : (1 - (1 - Q') * (1 - Q) : Module.End K U) w = Q w + Q' (w - Q w) := by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply]
    abel
  refine ⟨?_, fun hY ↦ ⟨fun w ↦ ?_, fun v hv ↦ ?_, fun v hv w ↦ ?_⟩⟩
  · rintro hQ _ ⟨y, hy, rfl⟩
    have := hQ.fixed y (Submodule.mem_sup_right hy)
    rw [hD, map_sub, h'.fixed y hy, add_sub_left_comm, add_eq_left, sub_eq_zero] at this
    exact this ▸ h'.mem _
  · exact hD w ▸ Submodule.add_mem_sup (h.mem _) (h'.mem _)
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    have hy' : y - Q y ∈ Y := Y.sub_mem hy (hY (Submodule.mem_map_of_mem hy))
    rw [hD, map_add, h.fixed x hx, add_sub_add_left_eq_sub, h'.fixed _ hy']
    abel
  · have hw : Q (Q' (w - Q w)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun (h.mul_mul_self hB h' hY) w).symm
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    have hxw : B x (Q' (w - Q w)) = 0 := by rw [← h.adjoint x hx, hw, map_zero]
    rw [hD, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
      h.adjoint x hx, hxw, h'.adjoint y hy, map_sub]
    abel

/-- The dimension of `Q(Y)` is the rank of the restriction of the form to `X × Y`. -/
theorem IsRightProjection.finrank_map [FiniteDimensional K U] (hB : B.Nondegenerate)
    (h : IsRightProjection B X Q) (Y : Submodule K U) :
    finrank K (Y.map Q) = finrank K (LinearMap.range (B.domRestrict₁₂ X Y)) := by
  set f := B.domRestrict₁₂ X Y
  have hker : LinearMap.ker (Q.domRestrict Y) = LinearMap.ker f.flip := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← LinearMap.mem_ker, h.ker_eq hB,
      LinearMap.mem_ker, LinearMap.ext_iff]
    exact (Subtype.forall (p := (· ∈ X)) (q := fun x ↦ B x y = 0)).symm
  have h₁ := (Q.domRestrict Y).finrank_range_add_finrank_ker
  have h₂ : finrank K (LinearMap.ker f.flip) + finrank K (LinearMap.range f) = finrank K Y := by
    rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker f.flip),
      LinearMap.dualAnnihilator_ker_eq_range_flip]
    rfl
  rw [LinearMap.range_domRestrict, hker] at h₁
  omega

/-- If the rank of the restriction of the form to `X × Y` is at most the dimension of `X ⊓ Y`, then
`Q(Y) = X ⊓ Y`. -/
theorem IsRightProjection.map_eq_inf_of_finrank_le [FiniteDimensional K U]
    (hB : B.Nondegenerate) (h : IsRightProjection B X Q)
    (hr : finrank K (LinearMap.range (B.domRestrict₁₂ X Y)) ≤ finrank K (X ⊓ Y : Submodule K U)) :
    Y.map Q = X ⊓ Y := by
  have hle : X ⊓ Y ≤ Y.map Q := fun v hv ↦ ⟨v, hv.2, h.fixed v hv.1⟩
  exact (Submodule.eq_of_le_of_finrank_le hle (h.finrank_map hB Y ▸ hr)).symm

/-- If `X` and `Y` are members of one decreasing chain, then `Q(Y) = X ⊓ Y`. -/
theorem IsRightProjection.map_eq_inf_of_le (h : IsRightProjection B X Q) (hXY : X ≤ Y ∨ Y ≤ X) :
    Y.map Q = X ⊓ Y := by
  refine le_antisymm ?_ fun v hv ↦ ⟨v, hv.2, h.fixed v hv.1⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain hXY | hXY := hXY
  · exact ⟨h.mem y, hXY (h.mem y)⟩
  · rw [h.fixed y (hXY hy)]
    exact ⟨hXY hy, hy⟩

end Comparison

section Spanned

variable {ι : Type*} {b : Basis ι K U}

/-- The subspace `X` is spanned by the vectors of the basis `b` that lie in `X`. -/
def IsSpanned (b : Basis ι K U) (X : Submodule K U) : Prop :=
  Submodule.span K (b '' {i | b i ∈ X}) = X

/-- A vector lies in `X` if the basis vectors that occur in it lie in `X`. -/
theorem mem_of_repr {x : U} (h : ∀ i, b.repr x i ≠ 0 → b i ∈ X) : x ∈ X := by
  rw [← b.linearCombination_repr x]
  exact Submodule.sum_mem _ fun i hi ↦ X.smul_mem _ (h i (Finsupp.mem_support_iff.mp hi))

/-- A subspace is spanned by basis vectors if and only if the basis vectors that occur in its
elements lie in it. -/
theorem isSpanned_iff : IsSpanned b X ↔ ∀ x ∈ X, ∀ i, b.repr x i ≠ 0 → b i ∈ X := by
  refine ⟨fun h x hx i hi ↦ ?_, fun h ↦ le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_⟩
  · rw [← h, b.mem_span_image] at hx
    exact hx (Finsupp.mem_support_iff.mpr hi)
  · rintro _ ⟨i, hi, rfl⟩
    exact hi
  · exact b.mem_span_image.mpr fun i hi ↦ h x hx i (Finsupp.mem_support_iff.mp hi)

theorem IsSpanned.ext (hX : IsSpanned b X) (hY : IsSpanned b Y) (h : ∀ i, b i ∈ X ↔ b i ∈ Y) :
    X = Y := by
  rw [← hX, ← hY]
  simp only [h]

theorem isSpanned_top (b : Basis ι K U) : IsSpanned b ⊤ :=
  isSpanned_iff.mpr fun _ _ _ _ ↦ Submodule.mem_top

theorem isSpanned_bot (b : Basis ι K U) : IsSpanned b ⊥ :=
  isSpanned_iff.mpr fun x hx i hi ↦ by simp [(Submodule.mem_bot K).mp hx] at hi

theorem IsSpanned.inf (hX : IsSpanned b X) (hY : IsSpanned b Y) : IsSpanned b (X ⊓ Y) :=
  isSpanned_iff.mpr fun x hx i hi ↦
    ⟨isSpanned_iff.mp hX x hx.1 i hi, isSpanned_iff.mp hY x hx.2 i hi⟩

private theorem exists_mem_of_mem_iSup {κ : Sort*} {X : κ → Submodule K U}
    (hX : ∀ k, IsSpanned b (X k)) {x : U} (hx : x ∈ ⨆ k, X k) {i : ι} (hi : b.repr x i ≠ 0) :
    ∃ k, b i ∈ X k := by
  induction hx using Submodule.iSup_induction' with
  | mem k x hx => exact ⟨k, isSpanned_iff.mp (hX k) x hx i hi⟩
  | zero => simp at hi
  | add x y _ _ hx hy =>
    by_cases h : b.repr x i = 0
    · exact hy (by simpa [h] using hi)
    · exact hx h

theorem IsSpanned.iSup {κ : Sort*} {X : κ → Submodule K U} (hX : ∀ k, IsSpanned b (X k)) :
    IsSpanned b (⨆ k, X k) :=
  isSpanned_iff.mpr fun _ hx _ hi ↦
    have ⟨k, hk⟩ := exists_mem_of_mem_iSup hX hx hi
    Submodule.mem_iSup_of_mem k hk

theorem IsSpanned.mem_iSup_iff {κ : Sort*} {X : κ → Submodule K U}
    (hX : ∀ k, IsSpanned b (X k)) {i : ι} : b i ∈ ⨆ k, X k ↔ ∃ k, b i ∈ X k :=
  ⟨fun h ↦ exists_mem_of_mem_iSup hX h (by simp), fun ⟨k, hk⟩ ↦ Submodule.mem_iSup_of_mem k hk⟩

theorem IsSpanned.sup (hX : IsSpanned b X) (hY : IsSpanned b Y) : IsSpanned b (X ⊔ Y) :=
  sup_eq_iSup X Y ▸ .iSup fun k ↦ by cases k <;> assumption

theorem IsSpanned.mem_sup_iff (hX : IsSpanned b X) (hY : IsSpanned b Y) {i : ι} :
    b i ∈ X ⊔ Y ↔ b i ∈ X ∨ b i ∈ Y := by
  rw [sup_eq_iSup, IsSpanned.mem_iSup_iff fun k ↦ by cases k <;> assumption]
  simp [or_comm]

open Classical in
theorem IsSpanned.finrank_eq [Fintype ι] (hX : IsSpanned b X) :
    finrank K X = (Finset.univ.filter fun i ↦ b i ∈ X).card := by
  have h := finrank_span_eq_card (b.linearIndependent.comp ((↑) : {i // b i ∈ X} → ι)
    Subtype.val_injective)
  rw [Fintype.card_subtype, Set.range_comp, Subtype.range_coe_subtype] at h
  rw [← h, hX]

theorem IsSpanned.iInf {κ : Sort*} {X : κ → Submodule K U} (hX : ∀ k, IsSpanned b (X k)) :
    IsSpanned b (⨅ k, X k) :=
  isSpanned_iff.mpr fun x hx i hi ↦ Submodule.mem_iInf _ |>.mpr fun k ↦
    isSpanned_iff.mp (hX k) x (Submodule.mem_iInf _ |>.mp hx k) i hi

end Spanned

section Chains

private theorem exists_basis_of_isChain (n : ℕ) : ∀ (U : Type u) [AddCommGroup U] [Module K U]
    [FiniteDimensional K U], finrank K U = n → ∀ C C' : Set (Submodule K U),
    IsChain (· ≤ ·) C → IsChain (· ≤ ·) C' →
      ∃ b : Basis (Fin n) K U, ∀ X ∈ C ∪ C', IsSpanned b X := by
  induction n with
  | zero =>
    intro U _ _ _ hn C C' _ _
    have := finrank_zero_iff.mp hn
    exact ⟨finBasisOfFinrankEq K U hn, fun X _ ↦ Subsingleton.elim ⊤ X ▸ isSpanned_top _⟩
  | succ n ih =>
    intro U _ _ _ hn C C' hC hC'
    have : Nontrivial U := nontrivial_of_finrank_eq_succ hn
    -- A hyperplane that contains every member of the first chain except the whole space.
    obtain ⟨f, hf, hCf⟩ : ∃ f : Dual K U, f ≠ 0 ∧ ∀ X ∈ C, X ≤ LinearMap.ker f ∨ X = ⊤ := by
      obtain ⟨X₀, h₀, hmax⟩ := wellFounded_gt.has_min (insert ⊥ (C \ {⊤}))
        (Set.insert_nonempty ..)
      have hne : X₀ < ⊤ := by
        obtain rfl | h₀ := h₀
        · exact bot_lt_top
        · exact lt_top_iff_ne_top.mpr h₀.2
      obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top X₀ hne
      refine ⟨f, hf, fun X hX ↦ or_iff_not_imp_right.mpr fun hX' ↦ le_trans ?_ hle⟩
      have hX₀ : X ≤ X₀ ∨ X₀ ≤ X := by
        obtain rfl | h₀ := h₀
        · exact .inr bot_le
        · exact hC.total hX h₀.1
      exact hX₀.elim id fun h ↦ (eq_of_le_of_not_lt h (hmax X (.inr ⟨hX, hX'⟩))).ge
    -- A vector in every member of the second chain that is not contained in the hyperplane.
    obtain ⟨v, hv, hCv⟩ : ∃ v, f v ≠ 0 ∧ ∀ X ∈ C', X ≤ LinearMap.ker f ∨ v ∈ X := by
      obtain ⟨X₀, h₀, hmin⟩ := wellFounded_lt.has_min
        {X ∈ insert ⊤ C' | ¬ X ≤ LinearMap.ker f}
        ⟨⊤, .inl rfl, fun h ↦ hf (LinearMap.ker_eq_top.mp (top_le_iff.mp h))⟩
      obtain ⟨v, hv, hvf⟩ := Set.not_subset.mp h₀.2
      refine ⟨v, hvf, fun X hX ↦ or_iff_not_imp_left.mpr fun hX' ↦ ?_⟩
      obtain h | h := (hC'.insert fun _ _ _ ↦ .inr le_top).total h₀.1 (.inr hX)
      · exact h hv
      · exact eq_of_le_of_not_lt h (hmin X ⟨.inr hX, hX'⟩) ▸ hv
    have hn' : finrank K (LinearMap.ker f) = n := by
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hf
      omega
    obtain ⟨b, hb⟩ := ih (LinearMap.ker f) hn' (Submodule.comap (LinearMap.ker f).subtype '' C)
      (Submodule.comap (LinearMap.ker f).subtype '' C')
      (hC.image_of_map_rel _ _ _ fun _ _ h ↦ Submodule.comap_mono h)
      (hC'.image_of_map_rel _ _ _ fun _ _ h ↦ Submodule.comap_mono h)
    let b' : Basis (Fin (n + 1)) K U := .mkFinCons v b
      (fun c x hx h ↦ by simpa [LinearMap.mem_ker.mp hx, hv] using congrArg f h)
      fun z ↦ ⟨-(f z / f v), by simp [hv]⟩
    have hb' (i : Fin n) : b' i.succ = b i := by simp [b']
    refine ⟨b', fun X hX ↦ le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact hi
    have key (y) (hy : y ∈ X) (hyf : y ∈ LinearMap.ker f) :
        y ∈ Submodule.span K (b' '' {i | b' i ∈ X}) := by
      have hs := hb (X.comap (LinearMap.ker f).subtype)
        (hX.imp (Set.mem_image_of_mem _) (Set.mem_image_of_mem _))
      have hy' : (⟨y, hyf⟩ : LinearMap.ker f) ∈ X.comap (LinearMap.ker f).subtype := hy
      rw [← hs] at hy'
      refine Submodule.span_mono ?_
        (Submodule.map_span (LinearMap.ker f).subtype _ ▸ Submodule.mem_map_of_mem hy')
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i.succ, by simpa [hb'] using hi, hb' i⟩
    have hXv : X ≤ LinearMap.ker f ∨ v ∈ X :=
      hX.elim (fun h ↦ (hCf X h).imp_right fun h : X = ⊤ ↦ h ▸ Submodule.mem_top) (hCv X)
    obtain hXf | hvX := hXv
    · exact key x hx (hXf hx)
    · have hv' : v ∈ Submodule.span K (b' '' {i | b' i ∈ X}) :=
        Submodule.subset_span ⟨0, by simpa [b'] using hvX, by simp [b']⟩
      have := key (x - (f x / f v) • v) (X.sub_mem hx (X.smul_mem _ hvX)) (by simp [hv])
      simpa using Submodule.add_mem _ this (Submodule.smul_mem _ (f x / f v) hv')

/-- Two chains of subspaces have a common adapted basis. -/
theorem exists_basis_isSpanned_of_isChain [FiniteDimensional K U] {C C' : Set (Submodule K U)}
    (hC : IsChain (· ≤ ·) C) (hC' : IsChain (· ≤ ·) C') :
    ∃ b : Basis (Fin (finrank K U)) K U, ∀ X ∈ C ∪ C', IsSpanned b X :=
  exists_basis_of_isChain _ U rfl C C' hC hC'

/-- Two decreasing sequences of subspaces have a common adapted basis. -/
theorem exists_basis_isSpanned_of_antitone [FiniteDimensional K U] {W W' : ℕ → Submodule K U}
    (hW : Antitone W) (hW' : Antitone W') : ∃ b : Basis (Fin (finrank K U)) K U,
      (∀ j, IsSpanned b (W j)) ∧ ∀ j, IsSpanned b (W' j) := by
  obtain ⟨b, hb⟩ := exists_basis_isSpanned_of_isChain (K := K) (C := Set.range W)
    (C' := Set.range W') hW.isChain_range hW'.isChain_range
  exact ⟨b, fun j ↦ hb _ (.inl ⟨j, rfl⟩), fun j ↦ hb _ (.inr ⟨j, rfl⟩)⟩

end Chains

section ChainSum

variable {ι : Type*} {b : Basis ι K U} {W W' : ℕ → Submodule K U}

/-- The sum of two decreasing chains. Its member with index `j` is the sum of the intersections
`W j₁ ⊓ W' j₂` with `j₁ + j₂ = j`. -/
def chainSum (W W' : ℕ → Submodule K U) (j : ℕ) : Submodule K U :=
  ⨆ (p : ℕ × ℕ) (_ : p.1 + p.2 = j), W p.1 ⊓ W' p.2

theorem isSpanned_chainSum (hW : ∀ j, IsSpanned b (W j)) (hW' : ∀ j, IsSpanned b (W' j)) (j : ℕ) :
    IsSpanned b (chainSum W W' j) :=
  .iSup fun _ ↦ .iSup fun _ ↦ (hW _).inf (hW' _)

/-- If a basis vector lies in `W j` exactly for `j ≤ h` and in `W' j` exactly for `j ≤ h'`, then it
lies in the sum of the chains exactly for `j ≤ h + h'`. -/
theorem mem_chainSum_iff (hW : ∀ j, IsSpanned b (W j)) (hW' : ∀ j, IsSpanned b (W' j)) {i : ι}
    {h h' : ℕ} (hi : ∀ j, b i ∈ W j ↔ j ≤ h) (hi' : ∀ j, b i ∈ W' j ↔ j ≤ h') (j : ℕ) :
    b i ∈ chainSum W W' j ↔ j ≤ h + h' := by
  rw [chainSum, IsSpanned.mem_iSup_iff fun _ ↦ .iSup fun _ ↦ (hW _).inf (hW' _)]
  simp only [IsSpanned.mem_iSup_iff fun _ ↦ (hW _).inf (hW' _), Submodule.mem_inf, hi, hi']
  exact ⟨fun ⟨p, hp, h₁, h₂⟩ ↦ by omega, fun hj ↦ ⟨(min j h, j - min j h), by simp; omega⟩⟩

/-- A basis vector lies in the members of a decreasing chain up to its height. -/
theorem exists_chain_height (hW : Antitone W) (h0 : W 0 = ⊤) {d : ℕ} (hd : W (d + 1) = ⊥) (i : ι) :
    ∃ h ≤ d, ∀ j, b i ∈ W j ↔ j ≤ h := by
  classical
  refine ⟨Nat.findGreatest (fun j ↦ b i ∈ W j) d, Nat.findGreatest_le d, fun j ↦ ⟨fun hj ↦ ?_,
    fun hj ↦ hW hj (Nat.findGreatest_spec (P := fun j ↦ b i ∈ W j) (Nat.zero_le d) (by simp [h0]))⟩⟩
  refine Nat.le_findGreatest (Nat.le_of_not_lt fun hjd ↦ b.ne_zero i ?_) hj
  exact (Submodule.mem_bot K).mp (hd ▸ hW hjd hj)

private theorem sum_finrank_eq [Fintype ι] (hW : ∀ j, IsSpanned b (W j)) {h : ι → ℕ}
    (hh : ∀ i j, b i ∈ W j ↔ j ≤ h i) {M : ℕ} (hM : ∀ i, h i ≤ M) :
    ∑ j ∈ Finset.range M, finrank K (W (j + 1)) = ∑ i, h i := by
  classical
  simp only [(hW _).finrank_eq, Finset.card_filter, hh]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.card_filter]
  convert Finset.card_range (h i) using 2
  ext j
  have := hM i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

variable [FiniteDimensional K U]

/-- The dimensions of the members of the sum of two chains have the same sum as those of the two
chains. -/
theorem sum_finrank_chainSum (hW : Antitone W) (hW' : Antitone W') (h0 : W 0 = ⊤) (h0' : W' 0 = ⊤)
    {d d' M : ℕ} (hd : W (d + 1) = ⊥) (hd' : W' (d' + 1) = ⊥) (hM : d + d' ≤ M) :
    ∑ j ∈ Finset.range M, finrank K (chainSum W W' (j + 1)) =
      ∑ j ∈ Finset.range M, finrank K (W (j + 1)) +
        ∑ j ∈ Finset.range M, finrank K (W' (j + 1)) := by
  obtain ⟨b, hb, hb'⟩ := exists_basis_isSpanned_of_antitone hW hW'
  choose h hle hh using exists_chain_height (b := b) hW h0 hd
  choose h' hle' hh' using exists_chain_height (b := b) hW' h0' hd'
  rw [sum_finrank_eq hb hh fun i ↦ (hle i).trans (by omega),
    sum_finrank_eq hb' hh' fun i ↦ (hle' i).trans (by omega),
    sum_finrank_eq (isSpanned_chainSum hb hb')
      (fun i ↦ mem_chainSum_iff hb hb' (hh i) (hh' i))
      fun i ↦ (add_le_add (hle i) (hle' i)).trans hM, Finset.sum_add_distrib]

/-- A sequence of subspaces that contains the sum of two chains is equal to it if the dimensions add
up. -/
theorem eq_chainSum (hW : Antitone W) (hW' : Antitone W') (h0 : W 0 = ⊤) (h0' : W' 0 = ⊤)
    {d d' M : ℕ} (hd : W (d + 1) = ⊥) (hd' : W' (d' + 1) = ⊥) (hM : d + d' ≤ M)
    {Z : ℕ → Submodule K U} (hle : ∀ j, chainSum W W' j ≤ Z j)
    (hZ : ∑ j ∈ Finset.range M, finrank K (Z (j + 1)) =
      ∑ j ∈ Finset.range M, finrank K (W (j + 1)) +
        ∑ j ∈ Finset.range M, finrank K (W' (j + 1))) {j : ℕ} (hj : j ≤ M) :
    Z j = chainSum W W' j := by
  cases j with
  | zero =>
    refine le_antisymm (le_top.trans ?_) (hle 0)
    exact le_iSup₂_of_le (0, 0) rfl (by simp [h0, h0'])
  | succ j =>
    rw [← sum_finrank_chainSum hW hW' h0 h0' hd hd' hM] at hZ
    exact (Submodule.eq_of_le_of_finrank_eq (hle _) ((Finset.sum_eq_sum_iff_of_le fun j _ ↦
      Submodule.finrank_mono (hle (j + 1))).mp hZ.symm j (Finset.mem_range.mpr hj))).symm

end ChainSum

section Integer

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ]

/-- The matrix of a linear map has integer entries. -/
def IsIntegerMap (f : (ι → K) →ₗ[K] (κ → K)) : Prop :=
  ∃ M : Matrix κ ι ℤ, f = (M.map (Int.cast : ℤ → K)).mulVecLin

omit [Fintype κ] in
theorem isIntegerMap_id [DecidableEq ι] : IsIntegerMap (LinearMap.id : (ι → K) →ₗ[K] (ι → K)) :=
  ⟨1, by rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mulVecLin_one]⟩

theorem IsIntegerMap.comp {g : (κ → K) →ₗ[K] (τ → K)} {f : (ι → K) →ₗ[K] (κ → K)}
    (hg : IsIntegerMap g) (hf : IsIntegerMap f) : IsIntegerMap (g ∘ₗ f) := by
  obtain ⟨M, rfl⟩ := hg
  obtain ⟨N, rfl⟩ := hf
  refine ⟨M * N, ?_⟩
  rw [← Matrix.mulVecLin_mul]
  exact congrArg _ (Matrix.map_mul (f := Int.castRingHom K)).symm

omit [Fintype κ] in
theorem IsIntegerMap.sub {f g : (ι → K) →ₗ[K] (κ → K)} (hf : IsIntegerMap f)
    (hg : IsIntegerMap g) : IsIntegerMap (f - g) := by
  obtain ⟨M, rfl⟩ := hf
  obtain ⟨N, rfl⟩ := hg
  refine ⟨M - N, ?_⟩
  ext v
  simp [Matrix.map_sub]

variable (K ι) in
/-- The ring of endomorphisms with integer matrices. -/
def integerMaps [DecidableEq ι] : Subring (Module.End K (ι → K)) :=
  (Matrix.toLinAlgEquiv' (R := K) (n := ι)).toRingHom.comp (Int.castRingHom K).mapMatrix |>.range

theorem mem_integerMaps [DecidableEq ι] {f : Module.End K (ι → K)} :
    f ∈ integerMaps K ι ↔ IsIntegerMap f :=
  exists_congr fun _ ↦ eq_comm

end Integer

end QtSelection.ContentRule
