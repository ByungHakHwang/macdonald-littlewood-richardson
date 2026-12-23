import QtSelection.Geometry.IdealTangent.AffineFamily
import QtSelection.Geometry.QuadraticChart

/-!
# The two-generator residual dimension bound

If the common annihilator of two algebra generators has codimension at most
one, every product with either generator is a scalar multiple of that
generator. The entire algebra is then spanned by the unit and the two
generators. Thus in length at least four the residual socle has codimension
at least two, giving the strict fibre dimension bound used in Haiman's
Lemma 3.8.5.
-/

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial QuadraticChart

variable (K A : Type*) [Field K] [CommRing A] [Algebra K A]

/-- The vectors annihilated by both shifted coordinate multiplications. -/
def residualAxisAnnihilator (x y : A) : Submodule K A :=
  LinearMap.ker (LinearMap.mulLeft K x) ⊓ LinearMap.ker (LinearMap.mulLeft K y)

@[simp]
theorem mem_residualAxisAnnihilator {x y a : A} :
    a ∈ residualAxisAnnihilator K A x y ↔ x * a = 0 ∧ y * a = 0 := Iff.rfl

variable [FiniteDimensional K A]

/-- Two algebra generators force the joint annihilator to have codimension at
least two when the algebra has dimension at least four. -/
theorem residualAxisAnnihilator_finrank_add_two_le (x y : A)
    (hGen : Function.Surjective (aeval (R := K) fun v : PlaneVar ↦ match v with | .x => x | .y => y))
    (hDim : 3 < Module.finrank K A) :
    Module.finrank K (residualAxisAnnihilator K A x y) + 2 ≤ Module.finrank K A := by
  classical
  let W := residualAxisAnnihilator K A x y
  change Module.finrank K W + 2 ≤ Module.finrank K A
  by_contra! hBig
  have hQ := W.finrank_quotient_add_finrank
  have hMul (a : A) : ∃ c : K, x * a = c • x ∧ y * a = c • y := by
    by_cases h1 : (1 : A) ∈ W
    · have hx := (mem_residualAxisAnnihilator K A).mp h1
      simp only [mul_one] at hx
      exact ⟨0, by simp [hx.1], by simp [hx.2]⟩
    · have hOneQ : W.mkQ 1 ≠ 0 := fun hz ↦ h1 ((Submodule.Quotient.mk_eq_zero W).mp hz)
      have hPos : 0 < Module.finrank K (A ⧸ W) :=
        (Module.finrank_pos_iff_exists_ne_zero).mpr ⟨W.mkQ 1, hOneQ⟩
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (show Module.finrank K (A ⧸ W) = 1 by omega)
        hOneQ (W.mkQ a)
      have hw : a - c • (1 : A) ∈ W := by
        apply (Submodule.Quotient.mk_eq_zero W).mp
        change W.mkQ (a - c • (1 : A)) = 0
        rw [map_sub, map_smul, hc, sub_self]
      obtain ⟨hx, hy⟩ := (mem_residualAxisAnnihilator K A).mp hw
      simp only [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at hx hy
      exact ⟨c, hx, hy⟩
  let v : Fin 3 → A := ![1, x, y]
  let L := Submodule.span K (Set.range v)
  have h1L : (1 : A) ∈ L := Submodule.subset_span ⟨0, rfl⟩
  have hxL : x ∈ L := Submodule.subset_span ⟨1, rfl⟩
  have hyL : y ∈ L := Submodule.subset_span ⟨2, rfl⟩
  let f : MvPolynomial PlaneVar K →ₐ[K] A := aeval fun w ↦ match w with | .x => x | .y => y
  have hall (p : MvPolynomial PlaneVar K) : f p ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show f (C c) = c • (1 : A) by simp [f, Algebra.smul_def]]
      exact L.smul_mem c h1L
    | add p q hp hq => exact map_add f .. ▸ L.add_mem hp hq
    | mul_X p i _ =>
      obtain ⟨c, hx, hy⟩ := hMul (f p)
      rw [map_mul, show f (X i) = (match i with | .x => x | .y => y) from aeval_X .., mul_comm]
      cases i
      · rw [hx]
        exact L.smul_mem c hxL
      · rw [hy]
        exact L.smul_mem c hyL
  have hL : L = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro a
    obtain ⟨p, rfl⟩ := hGen a
    exact hall p
  have hCard := finrank_le_of_span_eq_top (R := K) (v := v) hL
  rw [Fintype.card_fin] at hCard
  omega

variable {K} (I : Ideal (MvPolynomial PlaneVar K))

/-- Shifting either coordinate leaves the two-generator hypothesis valid for
any quotient of the polynomial plane. -/
theorem planeQuotient_shifted_aeval_surjective (p : PlaneVar → K) :
    Function.Surjective (aeval (R := K) (fun v : PlaneVar ↦
      Ideal.Quotient.mk I (X v) - algebraMap K (MvPolynomial PlaneVar K ⧸ I) (p v))) := by
  let f : MvPolynomial PlaneVar K →ₐ[K] MvPolynomial PlaneVar K ⧸ I :=
    aeval fun v ↦ Ideal.Quotient.mk I (X v) - algebraMap K _ (p v)
  let g : MvPolynomial PlaneVar K →ₐ[K] MvPolynomial PlaneVar K := aeval fun v ↦ X v + C (p v)
  have hComp : f.comp g = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro v
    change f ((aeval fun w : PlaneVar ↦ X w + C (p w)) (X v)) = Ideal.Quotient.mk I (X v)
    rw [aeval_X, map_add]
    change aeval _ (X v) + aeval _ (C (p v)) = _
    rw [aeval_X, aeval_C, sub_add_cancel]
  intro a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨g q, DFunLike.congr_fun hComp q⟩

/-- The projective dimension associated to a residual annihilator is
strictly below `n - 2` for a length-`n` plane family with `n ≥ 4`. -/
theorem planeFamily_residualProjectiveDimension_lt {n : ℕ} (F : AffineFamily PlaneVar K n)
    (p : PlaneVar → K) (hn : 3 < n) :
    Module.finrank K (residualAxisAnnihilator K (MvPolynomial PlaneVar K ⧸ F.ideal)
      (Ideal.Quotient.mk F.ideal (X .x) - algebraMap K _ (p .x))
      (Ideal.Quotient.mk F.ideal (X .y) - algebraMap K _ (p .y))) - 1 < n - 2 := by
  let Q := MvPolynomial PlaneVar K ⧸ F.ideal
  let a (v : PlaneVar) : Q := Ideal.Quotient.mk F.ideal (X v) - algebraMap K Q (p v)
  have hg : Function.Surjective (aeval (R := K) (fun v : PlaneVar ↦ match v with
      | .x => a .x | .y => a .y)) := by
    have he : (fun v : PlaneVar ↦ match v with | .x => a .x | .y => a .y) = a := by
      funext v
      cases v <;> rfl
    rw [he]
    exact planeQuotient_shifted_aeval_surjective F.ideal p
  have hr : Module.finrank K Q = n := F.finrank_quotient
  have h := residualAxisAnnihilator_finrank_add_two_le K Q (a .x) (a .y) hg (hr.symm ▸ hn)
  change Module.finrank K (residualAxisAnnihilator K Q (a .x) (a .y)) - 1 < n - 2
  omega

end QtSelection.Geometry.MonomialChart.Atlas
