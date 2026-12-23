import Mathlib.LinearAlgebra.Trace

/-!
# Trace additivity and the equivariant Euler–Poincaré identity

Trace is additive for an invariant subspace and the induced map on its
quotient. On a finite complex, the traces on boundaries then cancel in
the alternating sum, leaving the traces on homology.
-/

noncomputable section

namespace QtSelection.Geometry.Character

open LinearMap

variable {K M W : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [AddCommGroup W] [Module K W]

/-- Trace adds across an invariant subspace and its quotient. No invariant
linear splitting is needed. -/
theorem trace_eq_restrict_add_quotient (p : Submodule K M) (f : M →ₗ[K] M)
    (hp : ∀ x ∈ p, f x ∈ p) :
    trace K M f = trace K p (f.restrict hp) + trace K (M ⧸ p) (p.mapQ p f hp) := by
  let q := p.mkQ
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective p.range_mkQ
  let P := LinearMap.id - s.comp q
  have hP (x : M) : P x ∈ p := by
    rw [← p.ker_mkQ]
    change p.mkQ (x - s (q x)) = 0
    rw [map_sub, show p.mkQ (s (q x)) = q x from DFunLike.congr_fun hs (q x), sub_self]
  let r := P.codRestrict p hP
  have hir : p.subtype.comp r = P := rfl
  have hri : r.comp p.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (x : M) - s (q x) = (x : M)
    have hx : q x = 0 := by
      change (x : M) ∈ LinearMap.ker p.mkQ
      rw [p.ker_mkQ]
      exact x.2
    rw [hx, map_zero, sub_zero]
  have hsum : p.subtype.comp r + s.comp q = LinearMap.id := by
    rw [hir]
    exact sub_add_cancel _ _
  conv_lhs => rw [← f.comp_id, ← hsum, LinearMap.comp_add]
  rw [map_add]
  congr 1
  · rw [← LinearMap.comp_assoc, trace_comp_comm' r]
    have hf : f.comp p.subtype = p.subtype.comp (f.restrict hp) := rfl
    rw [hf, ← LinearMap.comp_assoc, hri, LinearMap.id_comp]
  · rw [← LinearMap.comp_assoc, trace_comp_comm' q]
    change trace K (M ⧸ p) ((p.mkQ.comp f).comp s) = _
    rw [← p.mapQ_mkQ p f (h := hp), LinearMap.comp_assoc, hs, LinearMap.comp_id]

/-- Decompose trace using the kernel and image of an intertwining linear map. -/
theorem trace_eq_ker_add_range (d : M →ₗ[K] W) (f : M →ₗ[K] M) (g : W →ₗ[K] W)
    (hd : ∀ x, d (f x) = g (d x))
    (hK : ∀ x ∈ d.ker, f x ∈ d.ker)
    (hR : ∀ x ∈ d.range, g x ∈ d.range) :
    trace K M f = trace K d.ker (f.restrict hK) + trace K d.range (g.restrict hR) := by
  rw [trace_eq_restrict_add_quotient d.ker f hK]
  congr 1
  have hConj : d.quotKerEquivRange.conj (d.ker.mapQ d.ker f hK) = g.restrict hR := by
    apply LinearMap.ext
    intro x
    obtain ⟨m, hm⟩ := x.2
    have hRep : d.quotKerEquivRange (d.ker.mkQ m) = x := by
      apply Subtype.ext
      exact (d.quotKerEquivRange_apply_mk m).trans hm
    rw [← hRep]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change (d.quotKerEquivRange (d.ker.mapQ d.ker f hK (d.ker.mkQ m)) : W) =
      g (d.quotKerEquivRange (d.ker.mkQ m) : W)
    change d (f m) = g (d m)
    exact hd m
  rw [← hConj, trace_conj']

section Complex

variable {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- A chain complex of vector spaces in nonnegative degrees. -/
structure LinearChain (K : Type*) [Field K] (V : ℕ → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] where
  differential : ∀ i, V (i + 1) →ₗ[K] V i
  differential_squared_zero : ∀ i x, differential i (differential (i + 1) x) = 0

namespace LinearChain

variable (C : LinearChain K V)

/-- An endomorphism compatible with all differentials. -/
structure Action where
  term : ∀ i, V i →ₗ[K] V i
  commute : ∀ i x, C.differential i (term (i + 1) x) = term i (C.differential i x)

/-- Cycles in degree zero are all vectors. In higher degree they are the
kernel of the outgoing differential. -/
def cycles : (i : ℕ) → Submodule K (V i)
  | 0 => ⊤
  | i + 1 => (C.differential i).ker

/-- Boundaries in degree `i` are the image of the incoming differential. -/
def boundaries (i : ℕ) : Submodule K (V i) := (C.differential i).range

theorem boundaries_le_cycles (i : ℕ) : C.boundaries i ≤ C.cycles i := by
  cases i with
  | zero => exact le_top
  | succ i =>
    rintro _ ⟨x, rfl⟩
    exact C.differential_squared_zero i x

/-- Boundaries considered as a subspace of cycles. -/
def boundariesInCycles (i : ℕ) : Submodule K (C.cycles i) :=
  (C.boundaries i).comap (C.cycles i).subtype

/-- Homology is the quotient of cycles by boundaries. -/
abbrev homology (i : ℕ) := C.cycles i ⧸ C.boundariesInCycles i

namespace Action

variable {C} (F : C.Action)

private theorem preserves_cycles (i : ℕ) : ∀ x ∈ C.cycles i, F.term i x ∈ C.cycles i := by
  cases i with
  | zero => exact fun _ _ => Submodule.mem_top
  | succ i =>
    intro x hx
    change C.differential i x = 0 at hx
    change C.differential i (F.term (i + 1) x) = 0
    rw [F.commute, hx, map_zero]

private theorem preserves_boundaries (i : ℕ) :
    ∀ x ∈ C.boundaries i, F.term i x ∈ C.boundaries i := by
  rintro _ ⟨x, rfl⟩
  exact ⟨F.term (i + 1) x, F.commute i x⟩

/-- The induced linear endomorphism of the cycles. -/
def onCycles (i : ℕ) : C.cycles i →ₗ[K] C.cycles i := (F.term i).restrict (F.preserves_cycles i)

/-- The induced linear endomorphism of the boundaries. -/
def onBoundaries (i : ℕ) : C.boundaries i →ₗ[K] C.boundaries i :=
  (F.term i).restrict (F.preserves_boundaries i)

private theorem preserves_boundariesInCycles (i : ℕ) :
    ∀ x ∈ C.boundariesInCycles i, F.onCycles i x ∈ C.boundariesInCycles i :=
  fun x hx ↦ F.preserves_boundaries i x hx

/-- The induced linear endomorphism of homology. -/
def onHomology (i : ℕ) : C.homology i →ₗ[K] C.homology i :=
  (C.boundariesInCycles i).mapQ (C.boundariesInCycles i) (F.onCycles i)
    (F.preserves_boundariesInCycles i)

variable [∀ i, FiniteDimensional K (V i)]

private theorem trace_cycles_eq_boundaries_add_homology (i : ℕ) :
    trace K (C.cycles i) (F.onCycles i) =
      trace K (C.boundaries i) (F.onBoundaries i) + trace K (C.homology i) (F.onHomology i) := by
  rw [trace_eq_restrict_add_quotient (C.boundariesInCycles i) (F.onCycles i)
    (F.preserves_boundariesInCycles i)]
  congr 1
  let e : C.boundariesInCycles i ≃ₗ[K] C.boundaries i :=
    Submodule.comap_equiv_self_of_inj_of_le (C.cycles i).subtype_injective (by
      rw [Submodule.range_subtype]
      exact C.boundaries_le_cycles i)
  let B := (F.onCycles i).restrict (F.preserves_boundariesInCycles i)
  have hComm : e.toLinearMap.comp B = (F.onBoundaries i).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  have hConj : e.conj B = F.onBoundaries i := by
    rw [LinearEquiv.conj_apply, hComm, LinearMap.comp_assoc]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [← hConj, trace_conj']

private theorem trace_term_zero : trace K (V 0) (F.term 0) =
    trace K (C.homology 0) (F.onHomology 0) + trace K (C.boundaries 0) (F.onBoundaries 0) := by
  let e : C.cycles 0 ≃ₗ[K] V 0 := LinearEquiv.ofTop _ rfl
  have hConj : e.conj (F.onCycles 0) = F.term 0 := by
    apply LinearMap.ext
    intro x
    rfl
  rw [← hConj, trace_conj', F.trace_cycles_eq_boundaries_add_homology, add_comm]

private theorem trace_term_succ (i : ℕ) : trace K (V (i + 1)) (F.term (i + 1)) =
    trace K (C.homology (i + 1)) (F.onHomology (i + 1)) +
      trace K (C.boundaries (i + 1)) (F.onBoundaries (i + 1)) +
      trace K (C.boundaries i) (F.onBoundaries i) := by
  rw [trace_eq_ker_add_range (C.differential i) (F.term (i + 1)) (F.term i)
    (F.commute i) (F.preserves_cycles (i + 1)) (F.preserves_boundaries i)]
  change trace K (C.cycles (i + 1)) (F.onCycles (i + 1)) + _ = _
  rw [F.trace_cycles_eq_boundaries_add_homology, add_comm (trace K (C.boundaries (i + 1)) _)]
  rfl

private theorem alternating_trace_sub (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : K) ^ i *
      (trace K (V i) (F.term i) - trace K (C.homology i) (F.onHomology i))) =
      (-1 : K) ^ n * trace K (C.boundaries n) (F.onBoundaries n) := by
  induction n with
  | zero => simp [F.trace_term_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, F.trace_term_succ, pow_succ]
    ring

/-- For a truncated chain complex with zero incoming map at the top, the
equivariant alternating trace on terms equals that on homology. -/
theorem alternating_trace_eq_homology (n : ℕ) (hn : C.differential n = 0) :
    (∑ i ∈ Finset.range (n + 1), (-1 : K) ^ i * trace K (V i) (F.term i)) =
      ∑ i ∈ Finset.range (n + 1), (-1 : K) ^ i * trace K (C.homology i) (F.onHomology i) := by
  have hbot : C.boundaries n = ⊥ := by simp [boundaries, hn]
  have hSub : Subsingleton (C.boundaries n) := Submodule.subsingleton_iff_eq_bot.mpr hbot
  have hZero : F.onBoundaries n = 0 := Subsingleton.elim _ _
  have h := F.alternating_trace_sub n
  simp only [mul_sub, Finset.sum_sub_distrib, hZero, map_zero, mul_zero] at h
  exact sub_eq_zero.mp h

end Action
end LinearChain
end Complex

end QtSelection.Geometry.Character
