import QtSelection.LR.Horn.Spectra.SchubertIncidenceEquations
import QtSelection.LR.Horn.Spectra.AffineIncidenceProjection
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Constructibility of distinct common incident planes

An auxiliary invertible frame separates two incident planes when the first
contains a line of the frame and the second lies in the complementary
coordinate hyperplane. This adds one step to each incidence system.
-/

noncomputable section

open scoped Matrix
open MvPolynomial Topology

namespace QtSelection.LR.Horn

variable {ι τ : Type*} {n r : ℕ}

private abbrev Vectors (n : ℕ) := Fin n → ℂ
private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private theorem exists_separating_frame (W₁ W₂ : Submodule ℂ (Vectors n)) (h : ¬ W₁ ≤ W₂) :
    ∃ a : Fin n, ∃ T : Square n, T.det ≠ 0 ∧
      1 ≤ Module.finrank ℂ ↥(W₁ ⊓ matrixFlagKernel {a} T) ∧
      W₂ ≤ matrixFlagKernel ({a}ᶜ : Finset (Fin n)) T := by
  classical
  obtain ⟨u, hu, hu₂⟩ : ∃ u ∈ W₁, u ∉ W₂ := by
    by_contra! hn
    exact h (fun u hu ↦ hn u hu)
  let b := Module.finBasis ℂ W₂
  let v := W₂.subtype ∘ b
  have hv : LinearIndependent ℂ v :=
    b.linearIndependent.map' W₂.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hSpan : Submodule.span ℂ (Set.range v) = W₂ := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hIns : LinearIndepOn ℂ id (insert u (Set.range v)) := by
    apply hv.linearIndepOn_id.id_insert
    rwa [hSpan]
  let c := Module.Basis.extend hIns
  let A := hIns.extend (Set.subset_univ _)
  let : Fintype A := FiniteDimensional.fintypeBasisIndex c
  have hCard : Fintype.card A = n := by rw [← Module.finrank_eq_card_basis c]; simp
  let e : A ≃ Fin n := Fintype.equivFinOfCardEq hCard
  let d := c.reindex e
  let a : Fin n := e ⟨u, Module.Basis.subset_extend hIns (Set.mem_insert _ _)⟩
  let T : Square n := LinearMap.toMatrix' d.equivFun.toLinearMap
  have hT : T.mulVecLin = d.equivFun.toLinearMap := Matrix.toLin'_toMatrix' _
  have hTd : T.det ≠ 0 := by
    apply Matrix.det_ne_zero_of_left_inverse (B := LinearMap.toMatrix' d.equivFun.symm.toLinearMap)
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun w ↦ d.equivFun.symm_apply_apply w
  have hdU : d a = u := by
    simp only [d, a, Module.Basis.reindex_apply, Equiv.symm_apply_apply, c,
      Module.Basis.extend_apply_self]
  have huT : u ∈ matrixFlagKernel {a} T := by
    rw [mem_matrixFlagKernel, ← Matrix.mulVecLin_apply, hT]
    intro j hj
    rw [← hdU, LinearEquiv.coe_coe, Module.Basis.equivFun_self, ite_eq_right]
    exact fun h ↦ hj (Finset.mem_singleton.mpr h.symm)
  refine ⟨a, T, hTd, ?_, ?_⟩
  · have h0 : u ≠ 0 := fun he ↦ hu₂ (he.symm ▸ W₂.zero_mem)
    have hle : Submodule.span ℂ {u} ≤ W₁ ⊓ matrixFlagKernel {a} T := by
      apply Submodule.span_le.mpr
      intro w hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact ⟨hu, huT⟩
    simpa only [finrank_span_singleton h0] using Submodule.finrank_mono hle
  · rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    let j := e ⟨v i, Module.Basis.subset_extend hIns
      (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
    have hdV : d j = v i := by
      simp only [d, j, Module.Basis.reindex_apply, Equiv.symm_apply_apply, c,
        Module.Basis.extend_apply_self]
    have hja : j ≠ a := fun H ↦ hu₂ (show u ∈ W₂ from hdU ▸ H ▸ (hdV.symm ▸ (b i).property))
    change v i ∈ matrixFlagKernel {a}ᶜ T
    rw [mem_matrixFlagKernel, ← Matrix.mulVecLin_apply, hT]
    intro k hk
    have he : k = a := by simpa using hk
    rw [he, ← hdV, LinearEquiv.coe_coe, Module.Basis.equivFun_self, ite_eq_right hja]

private theorem ne_of_separating_frame (W₁ W₂ : Submodule ℂ (Vectors n)) (a : Fin n)
    (T : Square n) (hT : T.det ≠ 0)
    (h₁ : 1 ≤ Module.finrank ℂ ↥(W₁ ⊓ matrixFlagKernel {a} T))
    (h₂ : W₂ ≤ matrixFlagKernel ({a}ᶜ : Finset (Fin n)) T) : W₁ ≠ W₂ := by
  intro h
  have hBot : W₁ ⊓ matrixFlagKernel {a} T = ⊥ := by
    apply le_antisymm _ bot_le
    intro u hu
    rw [Submodule.mem_bot]
    have hL := (mem_matrixFlagKernel {a} T u).mp hu.2
    have hR := (mem_matrixFlagKernel ({a}ᶜ : Finset (Fin n)) T u).mp (h₂ (h ▸ hu.1))
    apply Matrix.mulVec_injective_of_det_ne_zero hT
    rw [Matrix.mulVec_zero]
    funext j
    by_cases hj : j = a
    · exact hR j (by simp [hj])
    · exact hL j (by simpa using hj)
  rw [hBot, finrank_bot] at h₁
  omega

private abbrev FrameCoordinate (τ : Type*) (n : ℕ) := τ × Fin n × Fin n

private def augmentFrame (x : FrameCoordinate τ n → ℂ) (T : Square n) :
    FrameCoordinate (τ ⊕ Unit) n → ℂ :=
  fun z ↦ z.1.elim (fun t ↦ x (t, z.2.1, z.2.2)) (fun _ ↦ T z.2.1 z.2.2)

private theorem exists_joint_constructible_projection [Finite τ] {κ₁ κ₂ : Type*}
    [Finite κ₁] [Finite κ₂]
    (I₁ : Ideal (MvPolynomial (κ₁ ⊕ FrameCoordinate (τ ⊕ Unit) n) ℂ))
    (I₂ : Ideal (MvPolynomial (κ₂ ⊕ FrameCoordinate (τ ⊕ Unit) n) ℂ)) :
    ∃ A : Set (PrimeSpectrum (MvPolynomial (FrameCoordinate τ n) ℂ)), IsConstructible A ∧
      ∀ x : FrameCoordinate τ n → ℂ, pointToPoint (k := ℂ) x ∈ A ↔
        ∃ T : Square n, T.det ≠ 0 ∧
          (∃ y₁, Sum.elim y₁ (augmentFrame x T) ∈ zeroLocus ℂ I₁) ∧
          (∃ y₂, Sum.elim y₂ (augmentFrame x T) ∈ zeroLocus ℂ I₂) := by
  let κ := (κ₁ ⊕ κ₂) ⊕ ((Fin n × Fin n) ⊕ Unit)
  let X := FrameCoordinate τ n
  let R := MvPolynomial (κ ⊕ X) ℂ
  let putFrame : FrameCoordinate (τ ⊕ Unit) n → κ ⊕ X :=
    fun z ↦ z.1.elim (fun t ↦ .inr (t, z.2.1, z.2.2))
      (fun _ ↦ .inl (.inr (.inl z.2)))
  let put₁ : κ₁ ⊕ FrameCoordinate (τ ⊕ Unit) n → κ ⊕ X :=
    Sum.elim (fun u ↦ .inl (.inl (.inl u))) putFrame
  let put₂ : κ₂ ⊕ FrameCoordinate (τ ⊕ Unit) n → κ ⊕ X :=
    Sum.elim (fun u ↦ .inl (.inl (.inr u))) putFrame
  let Tpoly : Matrix (Fin n) (Fin n) R := fun a b ↦ MvPolynomial.X (.inl (.inr (.inl (a,b))))
  let p : R := Tpoly.det * MvPolynomial.X (.inl (.inr (.inr ()))) - 1
  let equations : Set R := rename put₁ '' (I₁ : Set _) ∪ rename put₂ '' (I₂ : Set _) ∪ {p}
  obtain ⟨A, hA, hProj⟩ := exists_pointToPoint_constructible_projection (Ideal.span equations)
  refine ⟨A, hA, fun x ↦ (hProj x).trans ?_⟩
  let T (y : κ → ℂ) : Square n := fun a b ↦ y (.inr (.inl (a,b)))
  let y₁ (y : κ → ℂ) (u : κ₁) := y (.inl (.inl u))
  let y₂ (y : κ → ℂ) (u : κ₂) := y (.inl (.inr u))
  have hEval (y : κ → ℂ) : Sum.elim y x ∈ zeroLocus ℂ (Ideal.span equations) ↔
      Sum.elim (y₁ y) (augmentFrame x (T y)) ∈ zeroLocus ℂ I₁ ∧
      Sum.elim (y₂ y) (augmentFrame x (T y)) ∈ zeroLocus ℂ I₂ ∧
      (T y).det * y (.inr (.inr ())) = 1 := by
    let ev : R →+* ℂ := eval (Sum.elim y x)
    have h₁ : Sum.elim y x ∘ put₁ = Sum.elim (y₁ y) (augmentFrame x (T y)) := by
      funext i
      rcases i with j | ⟨j | _, a, b⟩ <;> rfl
    have h₂ : Sum.elim y x ∘ put₂ = Sum.elim (y₂ y) (augmentFrame x (T y)) := by
      funext i
      rcases i with j | ⟨j | _, a, b⟩ <;> rfl
    have hT : Tpoly.map ev = T y := by
      ext a b
      exact eval_X (f := Sum.elim y x) _
    have hp : ev p = (T y).det * y (.inr (.inr ())) - 1 := by
      change ev (Tpoly.det * MvPolynomial.X _ - 1) = _
      rw [map_sub, map_mul, map_one, ev.map_det]
      change (Tpoly.map ev).det * _ - 1 = _
      rw [hT]
      rw [show ev (MvPolynomial.X (.inl (.inr (.inr ())))) = y (.inr (.inr ())) from
        eval_X (f := Sum.elim y x) _]
    rw [zeroLocus_span]
    change (∀ f ∈ equations, ev f = 0) ↔ _
    simp only [equations, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_singleton,
      hp, sub_eq_zero, and_assoc]
    change ((∀ f ∈ I₁, eval (Sum.elim y x) (rename put₁ f) = 0) ∧
      (∀ f ∈ I₂, eval (Sum.elim y x) (rename put₂ f) = 0) ∧ _) ↔ _
    simp only [eval_rename, h₁, h₂]
    rfl
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h₁, h₂, hInv⟩ := (hEval y).mp hy
    refine ⟨T y, ?_, ⟨y₁ y, h₁⟩, ⟨y₂ y, h₂⟩⟩
    intro h0
    rw [h0, zero_mul] at hInv
    exact zero_ne_one hInv
  · rintro ⟨U, hU, ⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    let y : κ → ℂ := Sum.elim (Sum.elim u₁ u₂)
      (Sum.elim (fun z ↦ U z.1 z.2) (fun _ ↦ U.det⁻¹))
    exact ⟨y, (hEval y).mpr ⟨hu₁, hu₂, mul_inv_cancel₀ hU⟩⟩

/-- A matrix-frame parameter has two distinct incident planes if and only
if its complex point belongs to a constructible set. -/
theorem exists_constructible_two_distinct_matrixFlagKernel [Finite ι] [Finite τ]
    (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ) :
    ∃ A : Set (PrimeSpectrum (MvPolynomial (τ × Fin n × Fin n) ℂ)), IsConstructible A ∧
      ∀ x : τ × Fin n × Fin n → ℂ, pointToPoint (k := ℂ) x ∈ A ↔
        ∃ W₁ W₂ : Submodule ℂ (Fin n → ℂ), W₁ ≠ W₂ ∧
          (Module.finrank ℂ W₁ = r ∧ ∀ i, k i ≤ Module.finrank ℂ
            ↥(W₁ ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))) ∧
          (Module.finrank ℂ W₂ = r ∧ ∀ i, k i ≤ Module.finrank ℂ
            ↥(W₂ ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))) := by
  classical
  let P (x : FrameCoordinate τ n → ℂ) (W : Submodule ℂ (Vectors n)) :=
    Module.finrank ℂ W = r ∧ ∀ i, k i ≤ Module.finrank ℂ
      ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))
  let frame' : ι ⊕ Unit → τ ⊕ Unit := Sum.elim (Sum.inl ∘ frame) Sum.inr
  have hA (a : Fin n) :
      ∃ A : Set (PrimeSpectrum (MvPolynomial (FrameCoordinate τ n) ℂ)), IsConstructible A ∧
        ∀ x, pointToPoint (k := ℂ) x ∈ A ↔
          ∃ W₁ W₂ : Submodule ℂ (Vectors n), P x W₁ ∧ P x W₂ ∧
            ∃ T : Square n, T.det ≠ 0 ∧
              1 ≤ Module.finrank ℂ ↥(W₁ ⊓ matrixFlagKernel {a} T) ∧
              W₂ ≤ matrixFlagKernel ({a}ᶜ : Finset (Fin n)) T := by
    obtain ⟨I₁, hi₁⟩ := exists_schubertIncidence_ideal frame'
      (Sum.elim S (fun _ ↦ {a})) r (Sum.elim k (fun _ ↦ 1))
    obtain ⟨I₂, hi₂⟩ := exists_schubertIncidence_ideal frame'
      (Sum.elim S (fun _ ↦ {a}ᶜ)) r (Sum.elim k (fun _ ↦ r))
    obtain ⟨A, hAc, hAm⟩ := exists_joint_constructible_projection I₁ I₂
    refine ⟨A, hAc, fun x ↦ (hAm x).trans ?_⟩
    constructor
    · rintro ⟨T, hT, y₁, y₂⟩
      obtain ⟨W₁, hW₁, hInc₁⟩ := (hi₁ (augmentFrame x T)).mpr y₁
      obtain ⟨W₂, hW₂, hInc₂⟩ := (hi₂ (augmentFrame x T)).mpr y₂
      refine ⟨W₁, W₂, ⟨hW₁, fun i ↦ hInc₁ (.inl i)⟩,
        ⟨hW₂, fun i ↦ hInc₂ (.inl i)⟩, T, hT, hInc₁ (.inr ()), ?_⟩
      have hDim : r ≤ Module.finrank ℂ ↥(W₂ ⊓ matrixFlagKernel {a}ᶜ T) := hInc₂ (.inr ())
      exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left (hW₂ ▸ hDim))
    · rintro ⟨W₁, W₂, hW₁, hW₂, T, hT, hSep₁, hSep₂⟩
      refine ⟨T, hT, (hi₁ (augmentFrame x T)).mp ⟨W₁, hW₁.1, ?_⟩,
        (hi₂ (augmentFrame x T)).mp ⟨W₂, hW₂.1, ?_⟩⟩
      · rintro (i | ⟨⟩)
        · exact hW₁.2 i
        · exact hSep₁
      · rintro (i | ⟨⟩)
        · exact hW₂.2 i
        · change r ≤ Module.finrank ℂ ↥(W₂ ⊓ matrixFlagKernel {a}ᶜ T)
          rw [inf_eq_left.mpr hSep₂, hW₂.1]
  choose A hAc hAm using hA
  refine ⟨⋃ a, A a, IsConstructible.iUnion hAc, fun x ↦ ?_⟩
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨a, hx⟩
    obtain ⟨W₁, W₂, hW₁, hW₂, T, hT, hSep₁, hSep₂⟩ := (hAm a x).mp hx
    exact ⟨W₁, W₂, ne_of_separating_frame W₁ W₂ a T hT hSep₁ hSep₂, hW₁, hW₂⟩
  · rintro ⟨W₁, W₂, hne, hW₁, hW₂⟩
    have hn : ¬ W₁ ≤ W₂ := fun hle ↦ hne (Submodule.eq_of_le_of_finrank_le hle (by
      rw [hW₁.1, hW₂.1]))
    obtain ⟨a, T, hT, hSep₁, hSep₂⟩ := exists_separating_frame W₁ W₂ hn
    exact ⟨a, (hAm a x).mpr ⟨W₁, W₂, hW₁, hW₂, T, hT, hSep₁, hSep₂⟩⟩

/-- The parameters for which there is exactly one common incident plane
also form a constructible condition on complex points. -/
theorem exists_constructible_unique_matrixFlagKernel [Finite ι] [Finite τ]
    (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ) :
    ∃ A : Set (PrimeSpectrum (MvPolynomial (τ × Fin n × Fin n) ℂ)), IsConstructible A ∧
      ∀ x : τ × Fin n × Fin n → ℂ, pointToPoint (k := ℂ) x ∈ A ↔
        ∃! W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
          ∀ i, k i ≤ Module.finrank ℂ
            ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b))) := by
  classical
  obtain ⟨I, hI⟩ := exists_schubertIncidence_ideal frame S r k
  obtain ⟨A, hAc, hAm⟩ := exists_pointToPoint_constructible_projection I
  obtain ⟨B, hBc, hBm⟩ := exists_constructible_two_distinct_matrixFlagKernel frame S r k
  refine ⟨A ∩ Bᶜ, hAc.inter hBc.compl, fun x ↦ ?_⟩
  rw [Set.mem_inter_iff, Set.mem_compl_iff, hAm, ← hI, hBm]
  constructor
  · rintro ⟨⟨W, hW⟩, hNone⟩
    exact ⟨W, hW, fun U hU ↦ by_contra fun hne ↦ hNone ⟨U, W, hne, hU, hW⟩⟩
  · rintro ⟨W, hW, hUnique⟩
    exact ⟨⟨W, hW⟩, fun ⟨U, V, hne, hU, hV⟩ ↦
      hne ((hUnique U hU).trans (hUnique V hV).symm)⟩

end QtSelection.LR.Horn
