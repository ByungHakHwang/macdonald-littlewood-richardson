module

public import QtSelection.Geometry.CycleForm
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Splitting the cycle form over an algebraically closed field

A commuting pair has a common eigenline. Restricting to that line and passing
to the quotient splits off one factor, preserving the pairing of the
eigenvalues.
-/

@[expose] public section

noncomputable section

namespace QtSelection.Geometry.CycleForm

open Module Module.End

universe u v

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

theorem form_upperBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x y : Matrix ι ι K) (a b : Matrix ι κ K) (x' y' : Matrix κ κ K) :
    form (Matrix.fromBlocks x a 0 x') (Matrix.fromBlocks y b 0 y') =
      form x y * form x' y' := by
  unfold form
  rw [show pencil (Matrix.fromBlocks x a 0 x') (Matrix.fromBlocks y b 0 y') =
      Matrix.fromBlocks (pencil x y) (Matrix.of fun i j ↦
        MvPolynomial.X false * MvPolynomial.C (a i j) +
          MvPolynomial.X true * MvPolynomial.C (b i j)) 0 (pencil x' y') from ?_]
  · exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _
  · apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [pencil, Matrix.fromBlocks]

private theorem form_toMatrix_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Basis ι K V) (D : Basis κ K V) (x y : End K V) :
    form (LinearMap.toMatrix B B x) (LinearMap.toMatrix B B y) =
      form (LinearMap.toMatrix D D x) (LinearMap.toMatrix D D y) := by
  let u := B.toMatrix D
  let v := D.toMatrix B
  have hMul (z : End K V) : u * LinearMap.toMatrix D D z * v = LinearMap.toMatrix B B z := by
    simp only [u, v, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  let c : K →+* MvPolynomial Bool K := MvPolynomial.C
  have hPencil (X Y : Matrix κ κ K) : pencil (u * X * v) (u * Y * v) =
      u.map c * pencil X Y * v.map c := by
    change (MvPolynomial.X false : MvPolynomial Bool K) • (u * X * v).map c + (MvPolynomial.X true : MvPolynomial Bool K) • (u * Y * v).map c =
      u.map c * ((MvPolynomial.X false : MvPolynomial Bool K) • X.map c + (MvPolynomial.X true : MvPolynomial Bool K) • Y.map c) * v.map c
    simp only [Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have hInv : v.map c * u.map c = 1 := by
    rw [← Matrix.map_mul, show v * u = 1 from D.toMatrix_mul_toMatrix_flip B, Matrix.map_one] <;> simp
  have hCard : Fintype.card ι = Fintype.card κ :=
    (finrank_eq_card_basis B).symm.trans (finrank_eq_card_basis D)
  rw [← hMul x, ← hMul y, form, hPencil, Matrix.mul_assoc, form,
      Matrix.charpoly_mul_comm_of_le _ _ hCard.ge, Nat.sub_eq_zero_of_le hCard.le, pow_zero,
      one_mul, Matrix.mul_assoc, hInv, mul_one]

private theorem toMatrix_sumQuot {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : Submodule K V) (bW : Basis ι K W) (bQ : Basis κ K (V ⧸ W))
    (f : End K V) (hf : W ≤ W.comap f) :
    ∃ c : Matrix ι κ K, LinearMap.toMatrix (bW.sumQuot bQ) (bW.sumQuot bQ) f =
      Matrix.fromBlocks (LinearMap.toMatrix bW bW (f.restrict hf)) c 0
        (LinearMap.toMatrix bQ bQ (W.mapQ W f hf)) := by
  let b := bW.sumQuot bQ
  refine ⟨Matrix.of fun i j ↦ b.repr (f (b (Sum.inr j))) (Sum.inl i), ?_⟩
  apply Matrix.ext
  intro u v
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [b, Basis.sumQuot_inl, Matrix.fromBlocks_apply₁₁, LinearMap.toMatrix_apply]
      exact Basis.sumQuot_repr_inl_of_mem bW bQ _ (hf (Submodule.coe_mem (bW j))) i
    | inr j => simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, b]
  | inr i =>
    cases v with
    | inl j =>
      rw [LinearMap.toMatrix_apply, Basis.sumQuot_inl, Matrix.fromBlocks_apply₂₁]
      exact Basis.sumQuot_repr_inr_of_mem bW bQ _ (hf (Submodule.coe_mem (bW j))) i
    | inr j =>
      simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, Basis.sumQuot_repr_inr]
      rw [← Basis.sumQuot_inr bW bQ j, W.mapQ_apply]
      rfl

private theorem exists_common_eigenvector [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    (x y : End K V) (hxy : Commute x y) :
    ∃ (a b : K) (w : V), w ≠ 0 ∧ x w = a • w ∧ y w = b • w := by
  obtain ⟨a, ha⟩ := x.exists_eigenvalue
  let E := x.eigenspace a
  let _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp ha)
  have hY : E ≤ E.comap y := by
    intro w hw
    change y w ∈ x.eigenspace a
    have hc : x (y w) = y (x w) := congrArg (fun g : End K V ↦ g w) hxy.eq
    exact mem_eigenspace_iff.mpr (by rw [hc, mem_eigenspace_iff.mp hw, map_smul])
  obtain ⟨b, hb⟩ := Module.End.exists_eigenvalue (y.restrict (p := E) (q := E) hY)
  obtain ⟨w, hw⟩ := hb.exists_hasEigenvector
  exact ⟨a, b, w, fun h ↦ hw.2 (Subtype.ext h), mem_eigenspace_iff.mp w.2,
    congrArg Subtype.val hw.apply_eq_smul⟩

private theorem restrict_span (f : End K V) (a : K) (v : V) (ha : f v = a • v) :
    ∀ w ∈ K ∙ v, f w = a • w := by
  intro w hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, ha, smul_smul, smul_smul, mul_comm r a]

private theorem diag_restrict_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : End K V) (a : K) (v : V) (ha : f v = a • v)
    (h : K ∙ v ≤ (K ∙ v).comap f) (B : Basis ι K (K ∙ v)) :
    LinearMap.toMatrix B B (f.restrict (p := (K ∙ v)) (q := (K ∙ v)) h) = Matrix.diagonal (fun _ ↦ a) := by
  have he : f.restrict (p := (K ∙ v)) (q := (K ∙ v)) h = a • LinearMap.id := by
    ext w
    exact restrict_span f a v ha w w.2
  rw [he, map_smul, LinearMap.toMatrix_id]
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

private theorem exists_cycle_of_end_dim [IsAlgClosed K] (n : ℕ) :
    ∀ (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      finrank K V = n → ∀ (x y : End K V), Commute x y →
      ∃ D : Multiset (K × K), D.card = n ∧
        form (LinearMap.toMatrix (finBasis K V) (finBasis K V) x)
          (LinearMap.toMatrix (finBasis K V) (finBasis K V) y) = cyclePolynomial D := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ hdim x y hxy
    by_cases hn : n = 0
    · have h0 : finrank K V = 0 := hdim.trans hn
      let _ : IsEmpty (Fin (finrank K V)) := h0.symm ▸ inferInstanceAs (IsEmpty (Fin 0))
      refine ⟨0, hn.symm, ?_⟩
      simp [form, Matrix.charpoly_isEmpty, cyclePolynomial]
    · let _ : Nontrivial V := finrank_pos_iff.mp (hdim.symm ▸ Nat.pos_of_ne_zero hn)
      obtain ⟨a, b, v, hv, hX, hY⟩ := exists_common_eigenvector x y hxy
      let W : Submodule K V := K ∙ v
      have hW : finrank K W = 1 := finrank_span_singleton hv
      have hx : W ≤ W.comap x := by
        intro w hw
        change x w ∈ W
        rw [restrict_span x a v hX w hw]
        exact W.smul_mem a hw
      have hy : W ≤ W.comap y := by
        intro w hw
        change y w ∈ W
        rw [restrict_span y b v hY w hw]
        exact W.smul_mem b hw
      let xQ := W.mapQ W x hx
      let yQ := W.mapQ W y hy
      have hQ : Commute xQ yQ := by
        apply LinearMap.ext
        intro w
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W w
        change Submodule.Quotient.mk (x (y w)) = Submodule.Quotient.mk (y (x w))
        exact congrArg (fun f : End K V ↦ W.mkQ (f w)) hxy.eq
      have hadd : finrank K (V ⧸ W) + 1 = n := by
        rw [← hW, W.finrank_quotient_add_finrank, hdim]
      obtain ⟨D, hD, heD⟩ := ih (finrank K (V ⧸ W)) (by omega) (V ⧸ W) rfl xQ yQ hQ
      let B := finBasis K W
      let Q := finBasis K (V ⧸ W)
      obtain ⟨c, hc⟩ := toMatrix_sumQuot W B Q x hx
      obtain ⟨d, hd⟩ := toMatrix_sumQuot W B Q y hy
      refine ⟨(a, b) ::ₘ D, by simpa [hD, Nat.succ_eq_add_one] using hadd, ?_⟩
      rw [form_toMatrix_eq (finBasis K V) (B.sumQuot Q), hc, hd, form_upperBlocks]
      change _ * form (LinearMap.toMatrix Q Q xQ) (LinearMap.toMatrix Q Q yQ) = _
      rw [heD, diag_restrict_span x a v hX hx B, diag_restrict_span y b v hY hy B]
      simp [form_diagonal, hW, cyclePolynomial, linearForm]

/-- The cycle form of a commuting pair over an algebraically closed field is
the product of the paired linear factors, counted with multiplicities. -/
theorem exists_cycle_of_commute [IsAlgClosed K] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (x y : Matrix ι ι K) (hxy : Commute x y) :
    ∃ D : Multiset (K × K), D.card = Fintype.card ι ∧ form x y = cyclePolynomial D := by
  let B := Pi.basisFun K ι
  let e := Matrix.toLinAlgEquiv B
  obtain ⟨D, hD, heD⟩ := exists_cycle_of_end_dim (finrank K (ι → K)) (ι → K) rfl (e x) (e y) (hxy.map e.toAlgHom)
  refine ⟨D, hD.trans (finrank_eq_card_basis B), ?_⟩
  rw [← heD, form_toMatrix_eq _ B]
  change form x y = form ((LinearMap.toMatrixAlgEquiv B) (e x)) ((LinearMap.toMatrixAlgEquiv B) (e y))
  simp [e]

end QtSelection.Geometry.CycleForm
