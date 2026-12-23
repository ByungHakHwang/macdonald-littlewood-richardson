import QtSelection.Geometry.MonomialChart.Atlas.CycleForm
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Multiplication of homogeneous cycle forms

Polynomial multiplication gives a morphism from the relative product of two
coefficient spaces to the coefficient space of their summed degree.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

section Coefficients

variable {R T : Type u} [CommRing R] [CommRing T] {n : ℕ}

private def cycleMonomial (p : CycleIndex.{u} n) (r : R) : Polynomial (MvPolynomial Bool R) :=
  Polynomial.C (MvPolynomial.monomial p.down.val.2 r) * Polynomial.X ^ p.down.val.1

private theorem coeff_cycleMonomial (p : CycleIndex.{u} n) (r : R) (k : ℕ) (d : Bool →₀ ℕ) :
    ((cycleMonomial p r).coeff k).coeff d =
      if k = p.down.val.1 ∧ d = p.down.val.2 then r else 0 := by
  rw [cycleMonomial, Polynomial.coeff_C_mul_X_pow]
  by_cases h : k = p.down.val.1
  · simp [h, eq_comm]
  · simp [h]

/-- Form a homogeneous polynomial from its coefficients in the given total degree. -/
def cycleFormOfCoefficients (c : CycleIndex.{u} n → R) : Polynomial (MvPolynomial Bool R) :=
  letI := Fintype.ofFinite (CycleIndex.{u} n)
  ∑ p : CycleIndex.{u} n, cycleMonomial p (c p)

theorem coeff_cycleFormOfCoefficients (c : CycleIndex.{u} n → R) (k : ℕ) (d : Bool →₀ ℕ) :
    ((cycleFormOfCoefficients c).coeff k).coeff d =
      if h : k + d false + d true = n then c ⟨⟨(k, d), h⟩⟩ else 0 := by
  classical
  rw [cycleFormOfCoefficients, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
  simp only [coeff_cycleMonomial]
  split
  next h =>
    let q : CycleIndex.{u} n := ⟨⟨(k, d), h⟩⟩
    rw [Finset.sum_eq_single q]
    · simp [q]
    · intro p _ hp
      apply ite_eq_right
      rintro ⟨hk, hd⟩
      exact hp (ULift.ext (Subtype.ext (Prod.ext hk.symm hd.symm)))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    rintro ⟨hk, hd⟩
    exact h (hk ▸ hd ▸ p.down.property)

@[simp] theorem cycleCoefficient_cycleFormOfCoefficients (c : CycleIndex.{u} n → R)
    (p : CycleIndex.{u} n) : cycleCoefficient p (cycleFormOfCoefficients c) = c p := by
  simp [cycleCoefficient, coeff_cycleFormOfCoefficients, p.down.property]

/-- The recorded coefficients recover any form supported in that degree. -/
theorem cycleFormOfCoefficients_eq {F : Polynomial (MvPolynomial Bool R)}
    (hF : ∀ (k : ℕ) (d : Bool →₀ ℕ), k + d false + d true ≠ n → ((F.coeff k).coeff d) = 0) :
    cycleFormOfCoefficients (fun p : CycleIndex.{u} n ↦ cycleCoefficient p F) = F := by
  apply Polynomial.ext
  intro k
  apply MvPolynomial.ext
  intro d
  rw [coeff_cycleFormOfCoefficients]
  split
  · rfl
  next h => exact (hF k d h).symm

/-- The degree-`n` coefficients reconstruct a characteristic form on `n` basis elements. -/
theorem cycleFormOfCoefficients_form {ι : Type u} [Fintype ι] [DecidableEq ι]
    (x y : Matrix ι ι R) (hCard : Fintype.card ι = n) :
    cycleFormOfCoefficients (fun p : CycleIndex.{u} n ↦ cycleCoefficient p (CycleForm.form x y)) =
      CycleForm.form x y := by
  apply cycleFormOfCoefficients_eq
  intro k d h
  apply CycleForm.coeff_form_eq_zero_of_totalDegree_ne
  exact hCard ▸ h

theorem cycleFormOfCoefficients_map (f : R →+* T) (c : CycleIndex.{u} n → R) :
    (cycleFormOfCoefficients c).map (MvPolynomial.map f) = cycleFormOfCoefficients (f ∘ c) := by
  simp only [cycleFormOfCoefficients, cycleMonomial, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, MvPolynomial.map_monomial, Polynomial.map_pow, Polynomial.map_X,
    Function.comp_apply]

end Coefficients

variable (S : Type u) [CommRing S] (n m : ℕ)

/-- The tensor product of the coordinate rings of the two coefficient spaces. -/
abbrev CycleProductRing := MvPolynomial (CycleIndex.{u} n) S ⊗[S] MvPolynomial (CycleIndex.{u} m) S

/-- Pull back a coefficient of the product to the corresponding bilinear expression. -/
def cycleMultiplicationHom :
    MvPolynomial (CycleIndex.{u} (n + m)) S →ₐ[S] CycleProductRing S n m :=
  let left : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] CycleProductRing S n m :=
    Algebra.TensorProduct.includeLeft
  let right : MvPolynomial (CycleIndex.{u} m) S →ₐ[S] CycleProductRing S n m :=
    Algebra.TensorProduct.includeRight
  MvPolynomial.aeval (fun p ↦ cycleCoefficient p
    (cycleFormOfCoefficients (fun i ↦ left (MvPolynomial.X i)) *
    cycleFormOfCoefficients (fun j ↦ right (MvPolynomial.X j))))

theorem eval_cycleMultiplicationHom {R : Type u} [CommRing R] [Algebra S R]
    (f : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] R)
    (g : MvPolynomial (CycleIndex.{u} m) S →ₐ[S] R) :
    (Algebra.TensorProduct.productMap f g).comp (cycleMultiplicationHom S n m) =
      MvPolynomial.aeval (fun p ↦ cycleCoefficient p
        (cycleFormOfCoefficients (fun i : CycleIndex.{u} n ↦ f (MvPolynomial.X i)) *
        cycleFormOfCoefficients (fun j : CycleIndex.{u} m ↦ g (MvPolynomial.X j)))) := by
  let h := Algebra.TensorProduct.productMap f g
  apply MvPolynomial.algHom_ext
  intro p
  simp only [cycleMultiplicationHom, AlgHom.comp_apply, MvPolynomial.aeval_X]
  have mapCoeff (F : Polynomial (MvPolynomial Bool (CycleProductRing S n m))) :
      h (cycleCoefficient p F) = cycleCoefficient p (F.map (MvPolynomial.map h.toRingHom)) := by
    rw [cycleCoefficient, cycleCoefficient, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  change h (cycleCoefficient p _) = _
  rw [mapCoeff, Polynomial.map_mul, cycleFormOfCoefficients_map, cycleFormOfCoefficients_map]
  exact congrArg₂ (fun a b ↦ cycleCoefficient p (cycleFormOfCoefficients a * cycleFormOfCoefficients b))
    (funext fun i ↦ DFunLike.congr_fun (Algebra.TensorProduct.productMap_left f g) (MvPolynomial.X i))
    (funext fun j ↦ DFunLike.congr_fun (Algebra.TensorProduct.productMap_right f g) (MvPolynomial.X j))

/-- Multiply two characteristic forms over the same base. -/
def cycleMultiply : pullback (cycleCoefficientToBase S n) (cycleCoefficientToBase S m) ⟶
    cycleCoefficientSpace S (n + m) :=
  (pullbackSpecIso S (MvPolynomial (CycleIndex.{u} n) S)
    (MvPolynomial (CycleIndex.{u} m) S)).hom ≫
      Spec.map (CommRingCat.ofHom (R := MvPolynomial (CycleIndex.{u} (n + m)) S)
        (S := CycleProductRing S n m) (cycleMultiplicationHom S n m).toRingHom)

@[reassoc]
theorem cycleMultiply_comp_toBase :
    cycleMultiply S n m ≫ cycleCoefficientToBase S (n + m) =
      pullback.fst _ _ ≫ cycleCoefficientToBase S n := by
  unfold cycleMultiply cycleCoefficientToBase
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hBase := pullbackSpecIso_hom_base S (MvPolynomial (CycleIndex.{u} n) S)
    (MvPolynomial (CycleIndex.{u} m) S)
  refine Eq.trans ?_ hBase
  exact congrArg (fun f : S →+* CycleProductRing S n m ↦
    (pullbackSpecIso S (MvPolynomial (CycleIndex.{u} n) S)
      (MvPolynomial (CycleIndex.{u} m) S)).hom ≫ Spec.map (CommRingCat.ofHom f))
    ((cycleMultiplicationHom S n m).comp_algebraMap)

/-- On affine points the product morphism evaluates the product of the two forms. -/
theorem pullback_lift_comp_cycleMultiply {R : Type u} [CommRing R] [Algebra S R]
    (f : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] R)
    (g : MvPolynomial (CycleIndex.{u} m) S →ₐ[S] R)
    (h : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ cycleCoefficientToBase S n =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ cycleCoefficientToBase S m) :
    pullback.lift (Spec.map (CommRingCat.ofHom f.toRingHom)) (Spec.map (CommRingCat.ofHom g.toRingHom)) h ≫
        cycleMultiply S n m =
      Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.productMap f g).comp
        (cycleMultiplicationHom S n m)).toRingHom) := by
  let e : pullback (cycleCoefficientToBase S n) (cycleCoefficientToBase S m) ≅
      Spec (CommRingCat.of (CycleProductRing S n m)) := pullbackSpecIso S _ _
  let a := CommRingCat.ofHom (R := CycleProductRing S n m) (S := R)
    (Algebra.TensorProduct.productMap f g).toRingHom
  have hPair :
      pullback.lift (Spec.map (CommRingCat.ofHom f.toRingHom))
        (Spec.map (CommRingCat.ofHom g.toRingHom)) h = Spec.map a ≫ e.inv := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc]
      change _ = Spec.map a ≫ ((pullbackSpecIso S _ _).inv ≫ pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (CycleIndex.{u} n) S))))
        (Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (CycleIndex.{u} m) S)))))
      rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change f x = Algebra.TensorProduct.productMap f g (x ⊗ₜ[S] 1)
      exact (Algebra.TensorProduct.productMap_left_apply f g x).symm
    · rw [pullback.lift_snd, Category.assoc]
      change _ = Spec.map a ≫ ((pullbackSpecIso S _ _).inv ≫ pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (CycleIndex.{u} n) S))))
        (Spec.map (CommRingCat.ofHom (algebraMap S (MvPolynomial (CycleIndex.{u} m) S)))))
      rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change g x = Algebra.TensorProduct.productMap f g (1 ⊗ₜ[S] x)
      exact (Algebra.TensorProduct.productMap_right_apply f g x).symm
  rw [hPair, Category.assoc]
  change Spec.map a ≫ e.inv ≫ e.hom ≫ Spec.map (CommRingCat.ofHom
    (R := MvPolynomial (CycleIndex.{u} (n + m)) S) (S := CycleProductRing S n m)
    (cycleMultiplicationHom S n m).toRingHom) = _
  rw [Iso.inv_hom_id_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
