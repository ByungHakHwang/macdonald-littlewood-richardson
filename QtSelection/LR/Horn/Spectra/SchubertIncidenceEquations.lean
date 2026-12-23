import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Nullstellensatz

/-!
# Affine equations for common plane incidence

An injective rectangular matrix spans the plane. For each incidence
condition, a second injective matrix gives the coordinates of the required
intersection subspace in that plane. Left inverses express injectivity by
polynomial equations, so these witnesses are affine.
-/

noncomputable section

open scoped Matrix

namespace QtSelection.LR.Horn

variable {ι : Type*} {n r : ℕ}

private abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℂ

/-- The subspace on which all omitted frame coordinates vanish. -/
def matrixFlagKernel (S : Finset (Fin n)) (F : Mat n n) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (LinearMap.pi (fun i : {j : Fin n // j ∉ S} ↦
    (LinearMap.proj i.val).comp F.mulVecLin))

@[simp] theorem mem_matrixFlagKernel (S : Finset (Fin n)) (F : Mat n n) (v : Fin n → ℂ) :
    v ∈ matrixFlagKernel S F ↔ ∀ j ∉ S, (F *ᵥ v) j = 0 := by
  constructor
  · intro hv j hj
    exact congrFun (LinearMap.mem_ker.mp hv) ⟨j, hj⟩
  · intro hv
    apply LinearMap.mem_ker.mpr
    funext j
    exact hv j.val j.property

private theorem mulVecLin_injective_of_left_inverse {a b : ℕ}
    {M : Mat a b} {N : Mat b a} (h : N * M = 1) : Function.Injective M.mulVecLin := by
  have hComp : N.mulVecLin.comp M.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_one]
  have hInv : Function.LeftInverse N.mulVecLin M.mulVecLin :=
    fun x ↦ DFunLike.congr_fun hComp x
  exact hInv.injective

private theorem exists_matrix_left_inverse {a b : ℕ} {M : Mat a b}
    (hM : Function.Injective M.mulVecLin) : ∃ N : Mat b a, N * M = 1 := by
  obtain ⟨g, hg⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hM)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hg

/-- A plane of dimension `r` satisfying all dimension requirements is
equivalent to rectangular matrix witnesses and polynomial equalities. -/
theorem exists_plane_finrank_inf_matrixFlagKernel_iff
    (F : ι → Mat n n) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ) :
    (∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
      ∀ i, k i ≤ Module.finrank ℂ ↥(W ⊓ matrixFlagKernel (S i) (F i))) ↔
    ∃ M : Mat n r, ∃ M' : Mat r n, ∃ V : (i : ι) → Mat r (k i),
      ∃ V' : (i : ι) → Mat (k i) r,
      M' * M = 1 ∧ ∀ i, V' i * V i = 1 ∧
        ∀ a ∉ S i, ∀ b, (F i * M * V i) a b = 0 := by
  constructor
  · rintro ⟨W, hW, hInc⟩
    let b := (Module.finBasis ℂ W).reindex (finCongr hW)
    let e : (Fin r → ℂ) ≃ₗ[ℂ] W := b.equivFun.symm
    let f := W.subtype.comp e.toLinearMap
    let M : Mat n r := LinearMap.toMatrix' f
    have hM : M.mulVecLin = f := Matrix.toLin'_toMatrix' _
    have hfInj : Function.Injective f := Subtype.val_injective.comp e.injective
    obtain ⟨M', hLeft⟩ := exists_matrix_left_inverse (hM ▸ hfInj)
    have hWitness (i : ι) : ∃ V : Mat r (k i), ∃ V' : Mat (k i) r,
        V' * V = 1 ∧ ∀ a ∉ S i, ∀ b, (F i * M * V) a b = 0 := by
      let T := (matrixFlagKernel (S i) (F i)).comap W.subtype
      have hDim : k i ≤ Module.finrank ℂ T := by
        have hd := (Submodule.equivSubtypeMap W T).finrank_eq
        have hMap : T.map W.subtype = W ⊓ matrixFlagKernel (S i) (F i) :=
          Submodule.map_comap_subtype _ _
        rw [hMap] at hd
        exact hd.symm ▸ hInc i
      let : Module.Free ℂ ↥T := Module.Free.of_divisionRing ℂ ↥T
      let B := Module.finBasis ℂ ↥T
      let g : (Fin (k i) → ℂ) →ₗ[ℂ] T := (Pi.basisFun ℂ _).constr ℂ
        (fun c ↦ B (Fin.castLEEmb hDim c))
      have hgInj : Function.Injective g :=
        (Pi.basisFun ℂ _).injective_constr_of_linearIndependent
          (B.linearIndependent.comp _ (Fin.castLEEmb hDim).injective)
      let v := e.symm.toLinearMap.comp (T.subtype.comp g)
      let V : Mat r (k i) := LinearMap.toMatrix' v
      have hV : V.mulVecLin = v := Matrix.toLin'_toMatrix' _
      have hvInj : Function.Injective v :=
        e.symm.injective.comp (Subtype.val_injective.comp hgInj)
      obtain ⟨V', hV'⟩ := exists_matrix_left_inverse (hV ▸ hvInj)
      refine ⟨V, V', hV', ?_⟩
      intro a ha c
      have hMem : ((g (Pi.single c 1) : T) : W).val ∈ matrixFlagKernel (S i) (F i) :=
        (g (Pi.single c 1)).property
      have hz := (mem_matrixFlagKernel (S i) (F i) _).mp hMem a ha
      have hProd : (F i * M * V).mulVecLin = (F i).mulVecLin.comp (f.comp v) := by
        rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, hM, hV, LinearMap.comp_assoc]
      change (F i * M * V).col c a = 0
      rw [← Matrix.mulVec_single_one, ← Matrix.mulVecLin_apply, hProd]
      simpa [f, v] using hz
    choose V V' hV using hWitness
    exact ⟨M, M', V, V', hLeft, hV⟩
  · rintro ⟨M, M', V, V', hLeft, hV⟩
    let W := LinearMap.range M.mulVecLin
    have hM := mulVecLin_injective_of_left_inverse hLeft
    refine ⟨W, (LinearMap.finrank_range_of_inj hM).trans (by simp), ?_⟩
    intro i
    let U := LinearMap.range (M * V i).mulVecLin
    have hUInj : Function.Injective (M * V i).mulVecLin := by
      rw [Matrix.mulVecLin_mul]
      exact hM.comp (mulVecLin_injective_of_left_inverse (hV i).1)
    have hU : Module.finrank ℂ U = k i :=
      (LinearMap.finrank_range_of_inj hUInj).trans (by simp)
    rw [← hU]
    apply Submodule.finrank_mono
    rintro _ ⟨z, rfl⟩
    constructor
    · exact ⟨(V i).mulVecLin z, by rw [Matrix.mulVecLin_mul]; rfl⟩
    · change (M * V i).mulVecLin z ∈ matrixFlagKernel (S i) (F i)
      rw [mem_matrixFlagKernel]
      intro a ha
      change (F i *ᵥ ((M * V i) *ᵥ z)) a = 0
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mulVec]
      exact Finset.sum_eq_zero fun c _ ↦ by simp [(hV i).2 a ha c]

/-- The entries of the two plane frame matrices and the two witness matrices
per incidence condition. -/
abbrev PlaneIncidenceWitnessIndex (ι : Type*) (n r : ℕ) (k : ι → ℕ) :=
  ((Fin n × Fin r) ⊕ (Fin r × Fin n)) ⊕
    ((i : ι) × ((Fin r × Fin (k i)) ⊕ (Fin (k i) × Fin r)))

/-- Projection of the zero locus of a polynomial ideal describes the
common plane incidences in affine frame coordinates. Several conditions
can refer to the same frame via the map `frame`. -/
theorem exists_schubertIncidence_ideal {τ : Type*}
    (frame : ι → τ) (S : ι → Finset (Fin n)) (r : ℕ) (k : ι → ℕ) :
    ∃ I : Ideal (MvPolynomial (PlaneIncidenceWitnessIndex ι n r k ⊕ (τ × Fin n × Fin n)) ℂ),
      ∀ x : τ × Fin n × Fin n → ℂ,
        (∃ W : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ W = r ∧
          ∀ i, k i ≤ Module.finrank ℂ
            ↥(W ⊓ matrixFlagKernel (S i) (Matrix.of fun a b ↦ x (frame i, a, b)))) ↔
        ∃ y : PlaneIncidenceWitnessIndex ι n r k → ℂ,
          Sum.elim y x ∈ MvPolynomial.zeroLocus ℂ I := by
  let κ := PlaneIncidenceWitnessIndex ι n r k
  let R := MvPolynomial (κ ⊕ (τ × Fin n × Fin n)) ℂ
  let M : Matrix (Fin n) (Fin r) R := fun a b ↦ MvPolynomial.X (.inl (.inl (.inl (a, b))))
  let M' : Matrix (Fin r) (Fin n) R := fun a b ↦ MvPolynomial.X (.inl (.inl (.inr (a, b))))
  let V (i : ι) : Matrix (Fin r) (Fin (k i)) R :=
    fun a b ↦ MvPolynomial.X (.inl (.inr ⟨i, .inl (a, b)⟩))
  let V' (i : ι) : Matrix (Fin (k i)) (Fin r) R :=
    fun a b ↦ MvPolynomial.X (.inl (.inr ⟨i, .inr (a, b)⟩))
  let F (i : ι) : Matrix (Fin n) (Fin n) R :=
    fun a b ↦ MvPolynomial.X (.inr (frame i, a, b))
  let EquationIndex := (Fin r × Fin r) ⊕ ((i : ι) ×
    ((Fin (k i) × Fin (k i)) ⊕ ({a : Fin n // a ∉ S i} × Fin (k i))))
  let equations : EquationIndex → R := Sum.elim
    (fun z ↦ (M' * M) z.1 z.2 - (1 : Matrix (Fin r) (Fin r) R) z.1 z.2)
    (fun z ↦ z.2.elim
      (fun w ↦ (V' z.1 * V z.1) w.1 w.2 - (1 : Matrix (Fin (k z.1)) (Fin (k z.1)) R) w.1 w.2)
      (fun w ↦ (F z.1 * M * V z.1) w.1.val w.2))
  refine ⟨Ideal.span (Set.range equations), fun x ↦ ?_⟩
  let frameValue (i : ι) : Mat n n := Matrix.of fun a b ↦ x (frame i, a, b)
  rw [exists_plane_finrank_inf_matrixFlagKernel_iff frameValue S r k]
  let plane (y : κ → ℂ) : Mat n r := fun a b ↦ y (.inl (.inl (a, b)))
  let planeInv (y : κ → ℂ) : Mat r n := fun a b ↦ y (.inl (.inr (a, b)))
  let subplane (y : κ → ℂ) (i : ι) : Mat r (k i) := fun a b ↦ y (.inr ⟨i, .inl (a, b)⟩)
  let subplaneInv (y : κ → ℂ) (i : ι) : Mat (k i) r := fun a b ↦ y (.inr ⟨i, .inr (a, b)⟩)
  have hEvaluates (y : κ → ℂ) :
      Sum.elim y x ∈ MvPolynomial.zeroLocus ℂ (Ideal.span (Set.range equations)) ↔
      planeInv y * plane y = 1 ∧ ∀ i, subplaneInv y i * subplane y i = 1 ∧
        ∀ a ∉ S i, ∀ b, (frameValue i * plane y * subplane y i) a b = 0 := by
    let eval : R →+* ℂ := MvPolynomial.eval (Sum.elim y x)
    have hM : M.map eval = plane y := by
      ext a b
      change eval (M a b) = _
      exact MvPolynomial.eval_X (f := Sum.elim y x) _
    have hM' : M'.map eval = planeInv y := by
      ext a b
      change eval (M' a b) = _
      exact MvPolynomial.eval_X (f := Sum.elim y x) _
    have hV (i : ι) : (V i).map eval = subplane y i := by
      ext a b
      change eval (V i a b) = _
      exact MvPolynomial.eval_X (f := Sum.elim y x) _
    have hV' (i : ι) : (V' i).map eval = subplaneInv y i := by
      ext a b
      change eval (V' i a b) = _
      exact MvPolynomial.eval_X (f := Sum.elim y x) _
    have hF (i : ι) : (F i).map eval = frameValue i := by
      ext a b
      change eval (F i a b) = _
      exact MvPolynomial.eval_X (f := Sum.elim y x) _
    have hOne (d : ℕ) : (1 : Matrix (Fin d) (Fin d) R).map eval = 1 :=
      Matrix.map_one _ (map_zero eval) (map_one eval)
    have hLeft (a b : Fin r) : eval (equations (.inl (a, b))) =
        (planeInv y * plane y) a b - (1 : Mat r r) a b := by
      change eval ((M' * M) a b - (1 : Matrix (Fin r) (Fin r) R) a b) = _
      rw [map_sub]
      change ((M' * M).map eval) a b - ((1 : Matrix (Fin r) (Fin r) R).map eval) a b = _
      rw [Matrix.map_mul, hM', hM, hOne]
    have hRight (i : ι) (a b : Fin (k i)) : eval (equations (.inr ⟨i, .inl (a, b)⟩)) =
        (subplaneInv y i * subplane y i) a b - (1 : Mat (k i) (k i)) a b := by
      change eval ((V' i * V i) a b - (1 : Matrix (Fin (k i)) (Fin (k i)) R) a b) = _
      rw [map_sub]
      change ((V' i * V i).map eval) a b -
        ((1 : Matrix (Fin (k i)) (Fin (k i)) R).map eval) a b = _
      rw [Matrix.map_mul, hV', hV, hOne]
    have hZero (i : ι) (a : {a : Fin n // a ∉ S i}) (b : Fin (k i)) :
        eval (equations (.inr ⟨i, .inr (a, b)⟩)) =
          (frameValue i * plane y * subplane y i) a.val b := by
      change ((F i * M * V i).map eval) a.val b = _
      rw [Matrix.map_mul, Matrix.map_mul, hF, hM, hV]
    rw [MvPolynomial.zeroLocus_span]
    change (∀ p ∈ Set.range equations, eval p = 0) ↔ _
    constructor
    · intro h
      have hE (z : EquationIndex) : eval (equations z) = 0 := h _ (Set.mem_range_self z)
      refine ⟨?_, fun i ↦ ⟨?_, fun a ha b ↦ ?_⟩⟩
      · ext a b
        exact sub_eq_zero.mp ((hLeft a b) ▸ hE (.inl (a,b)))
      · ext a b
        exact sub_eq_zero.mp ((hRight i a b) ▸ hE (.inr ⟨i, .inl (a,b)⟩))
      · exact (hZero i ⟨a,ha⟩ b) ▸ hE (.inr ⟨i, .inr (⟨a,ha⟩, b)⟩)
    · rintro ⟨hL, hR⟩ _ ⟨z, rfl⟩
      rcases z with ⟨a, b⟩ | ⟨i, ⟨a, b⟩ | ⟨a, b⟩⟩
      · rw [hLeft, hL, sub_self]
      · rw [hRight, (hR i).1, sub_self]
      · rw [hZero, (hR i).2 _ a.property]
  constructor
  · rintro ⟨A, A', B, B', hA, hB⟩
    let y : κ → ℂ := Sum.elim
      (Sum.elim (fun t ↦ A t.1 t.2) (fun t ↦ A' t.1 t.2))
      (fun t ↦ t.2.elim (fun z ↦ B t.1 z.1 z.2) (fun z ↦ B' t.1 z.1 z.2))
    exact ⟨y, (hEvaluates y).mpr ⟨hA, hB⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨hA, hB⟩ := (hEvaluates y).mp hy
    exact ⟨plane y, planeInv y, subplane y, subplaneInv y, hA, hB⟩

end QtSelection.LR.Horn
