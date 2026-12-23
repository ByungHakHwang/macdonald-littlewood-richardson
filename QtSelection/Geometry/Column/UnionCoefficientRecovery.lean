import QtSelection.Geometry.Column.UnionParameters
import QtSelection.Geometry.Column.SplittingCurvilinearChartData
import QtSelection.Geometry.Column.SplittingGeneric

/-!
# Recovering the parameter point from three compatible column charts
-/

noncomputable section

open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev columnChart (S : Type u) [CommRing S] (n : ℕ) : Type u :=
  CoordinateRing S (ferrersWords (curvilinearColumnIndex n : FerrersIndex.{u} n))

private theorem coefficient_of_horizontalPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (i : Fin n) : (curvilinearPolynomial R a).coeff i = a i := by
  simp only [curvilinearPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h ↦ hj (Fin.ext h.symm))
  · simp

private theorem polynomialPoint_coefficients {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    {n : ℕ} (hn : 0 < n) (a b : Fin n → R) :
    curvilinearColumnHomEquiv S hn (curvilinearColumnPolynomialPoint hn (S := S) a b) = (a, b) := by
  apply Prod.ext <;> funext i
  · rw [curvilinearColumnHomEquiv_left, curvilinearColumnPolynomialPoint_x_first]
  · rw [curvilinearColumnHomEquiv_right, curvilinearColumnPolynomialPoint_neg_y_last]

private theorem comp_productMap {S R A B C : Type*}
    [CommRing S] [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra S R] [Algebra S A] [Algebra S B] [Algebra S C]
    (f : A →ₐ[S] R) (g : B →ₐ[S] R) (k : R →ₐ[S] C) :
    k.comp (Algebra.TensorProduct.productMap f g) =
      Algebra.TensorProduct.productMap (k.comp f) (k.comp g) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [Algebra.TensorProduct.productMap_apply_tmul]

variable {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (f : columnChart S n →ₐ[S] R) (g : columnChart S m →ₐ[S] R)
variable (k : columnChart S (n + m) →ₐ[S] R)

local notation "b₁" => curvilinearColumnHomEquiv S hn f
local notation "b₂" => curvilinearColumnHomEquiv S hm g
local notation "b₃" => curvilinearColumnHomEquiv S h k
local notation "P₁" => curvilinearMonicPolynomial R (b₁).2
local notation "P₂" => curvilinearMonicPolynomial R (b₂).2
local notation "A₃" => curvilinearPolynomial R (b₃).1
local notation "c" => curvilinearUniversalUnion (n := n) (m := m) S

/-- Compatible chart points factor through the actual parameter immersion.
The hypotheses are precisely the product relation and the two remainders. -/
theorem exists_unionCoefficientLift
    (hProd : curvilinearMonicPolynomial R (b₃).2 = P₁ * P₂)
    (hFirst : curvilinearPolynomial R (b₁).1 = A₃ %ₘ P₁)
    (hSecond : curvilinearPolynomial R (b₂).1 = A₃ %ₘ P₂) :
    ∃ t : CurvilinearUnionRing S n m →ₐ[S] R,
      t.comp (curvilinearUnionCoefficientHom S hn hm h) =
        Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f g) k := by
  let t : CurvilinearUnionRing S n m →ₐ[S] R := MvPolynomial.aeval (fun
    | .inl i => (b₁).2 i
    | .inr (.inl i) => (b₂).2 i
    | .inr (.inr i) => (b₃).1 i)
  have hL : t.toRingHom ∘ (c).firstVertical = (b₁).2 := by
    funext i; exact MvPolynomial.aeval_X ..
  have hR : t.toRingHom ∘ (c).secondVertical = (b₂).2 := by
    funext i; exact MvPolynomial.aeval_X ..
  have hH : t.toRingHom ∘ (c).outputHorizontal = (b₃).1 := by
    funext i; exact MvPolynomial.aeval_X ..
  have hg₁ : (c).firstPolynomial.map t.toRingHom = P₁ := by
    rw [CurvilinearUnionCoefficients.firstPolynomial, curvilinearMonic_map, hL]
  have hg₂ : (c).secondPolynomial.map t.toRingHom = P₂ := by
    rw [CurvilinearUnionCoefficients.secondPolynomial, curvilinearMonic_map, hR]
  have hg₃ : (c).horizontalPolynomial.map t.toRingHom = A₃ := by
    rw [CurvilinearUnionCoefficients.horizontalPolynomial, curvilinearPolynomial_map, hH]
  have hMonic₁ : ((c).firstPolynomial).Monic := curvilinearMonicPolynomial_monic _ _
  have hMonic₂ : ((c).secondPolynomial).Monic := curvilinearMonicPolynomial_monic _ _
  have hf₁ : t.comp (curvilinearUnionFirstPoint S (m := m) hn) = f := by
    apply (curvilinearColumnHomEquiv S hn).injective
    rw [curvilinearColumnHomEquiv_natural, curvilinearUnionFirstPoint, polynomialPoint_coefficients]
    apply Prod.ext
    · funext i
      change t.toRingHom (((c).horizontalPolynomial %ₘ (c).firstPolynomial).coeff i) = (b₁).1 i
      rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ hMonic₁,
        hg₃, hg₁, ← hFirst, coefficient_of_horizontalPolynomial]
    · exact hL
  have hf₂ : t.comp (curvilinearUnionSecondPoint S (n := n) hm) = g := by
    apply (curvilinearColumnHomEquiv S hm).injective
    rw [curvilinearColumnHomEquiv_natural, curvilinearUnionSecondPoint, polynomialPoint_coefficients]
    apply Prod.ext
    · funext i
      change t.toRingHom (((c).horizontalPolynomial %ₘ (c).secondPolynomial).coeff i) = (b₂).1 i
      rw [← Polynomial.coeff_map, Polynomial.map_modByMonic _ hMonic₂,
        hg₃, hg₂, ← hSecond, coefficient_of_horizontalPolynomial]
    · exact hR
  have hf₃ : t.comp (curvilinearUnionOutputPoint S h) = k := by
    apply (curvilinearColumnHomEquiv S h).injective
    rw [curvilinearColumnHomEquiv_natural, curvilinearUnionOutputPoint, polynomialPoint_coefficients]
    apply Prod.ext
    · exact hH
    · funext i
      change t.toRingHom (((c).firstPolynomial * (c).secondPolynomial).coeff i) = (b₃).2 i
      rw [← Polynomial.coeff_map, Polynomial.map_mul, hg₁, hg₂, ← hProd,
        curvilinearMonicPolynomial_coeff]
  refine ⟨t, ?_⟩
  let f₀ := curvilinearUnionFirstPoint S (m := m) hn
  let g₀ := curvilinearUnionSecondPoint S (n := n) hm
  let k₀ := curvilinearUnionOutputPoint S h
  have he := comp_productMap (A := columnChart S n ⊗[S] columnChart S m)
    (B := columnChart S (n + m)) (Algebra.TensorProduct.productMap f₀ g₀) k₀ t
  rw [curvilinearUnionCoefficientHom, he, comp_productMap f₀ g₀ t, hf₁, hf₂, hf₃]

/-- A column chart point is reconstructed by its measured coefficient lists. -/
theorem curvilinearColumnPolynomialPoint_measured_coefficients {n : ℕ} (hn : 0 < n)
    (f : columnChart S n →ₐ[S] R) :
    curvilinearColumnPolynomialPoint hn (S := S) (curvilinearColumnHomEquiv S hn f).1
      (curvilinearColumnHomEquiv S hn f).2 = f := by
  apply (curvilinearColumnHomEquiv S hn).injective
  rw [polynomialPoint_coefficients]

end QtSelection.Geometry.Column
