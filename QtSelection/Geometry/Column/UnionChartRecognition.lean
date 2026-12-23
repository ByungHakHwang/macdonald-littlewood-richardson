import QtSelection.Geometry.Column.CurvilinearUnionRecovery
import QtSelection.Geometry.Column.UnionCoefficientRecovery
import QtSelection.Geometry.Column.UnionParameterAmbient
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.AffineConverse

/-!
# Recognition on the actual disjoint graph
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Polynomial TensorProduct

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable

universe u

private abbrev columnAt (_ : Type u) (k : ℕ) : FerrersIndex.{u} k := curvilinearColumnIndex k

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

local notation "D" => columnAt K n
local notation "E" => columnAt K m
local notation "F" => columnAt K (n + m)
local notation "Params" => CurvilinearUnionRing K n m

private theorem chartIdeal_of_measured {n : ℕ} (hn : 0 < n)
    (f : CoordinateRing K (ferrersWords (columnAt K n)) →ₐ[K] L) :
    (pointOfHom f).toOperators.ideal = curvilinearPlaneIdeal
      (curvilinearPolynomial L (curvilinearColumnHomEquiv K hn f).1)
      (curvilinearMonicPolynomial L (curvilinearColumnHomEquiv K hn f).2) := by
  let b := curvilinearColumnHomEquiv K hn f
  have hf : curvilinearColumnPolynomialPoint hn (S := K) b.1 b.2 = f :=
    curvilinearColumnPolynomialPoint_measured_coefficients hn f
  change (homEquivChartIdeal f).val = curvilinearPlaneIdeal
    (curvilinearPolynomial L b.1) (curvilinearMonicPolynomial L b.2)
  rw [← hf]
  exact curvilinearColumnPolynomialPoint_ideal (S := K) hn b.1 b.2

/-- A field-valued triple lying on the actual disjoint graph factors through
the explicit affine parameter immersion. -/
theorem exists_parameterLift_of_disjointChartTriple
    (f : CoordinateRing K (ferrersWords D) →ₐ[K] L)
    (g : CoordinateRing K (ferrersWords E) →ₐ[K] L)
    (k : CoordinateRing K (ferrersWords F) →ₐ[K] L)
    (q : Spec (CommRingCat.of L) ⟶ (disjointPairOpen K hn hm : Scheme))
    (hq : q ≫ globalUnionGraphMap K hn hm h =
      familyTriplePoint (S := K) hn hm h (chartAffineFamily f (by simp))
        (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp))) :
    ∃ t : Params →ₐ[K] L, t.comp (curvilinearUnionCoefficientHom K hn hm h) =
      Algebra.TensorProduct.productMap (Algebra.TensorProduct.productMap f g) k := by
  have hc := chartIdeals_of_familyTriplePoint_factor hn hm h f g k q hq
  rw [chartIdeal_of_measured hn f, chartIdeal_of_measured hm g, chartIdeal_of_measured h k] at hc
  let b₁ := curvilinearColumnHomEquiv K hn f
  let b₂ := curvilinearColumnHomEquiv K hm g
  let b₃ := curvilinearColumnHomEquiv K h k
  let p₁ := curvilinearMonicPolynomial L b₁.2
  let p₂ := curvilinearMonicPolynomial L b₂.2
  let p₃ := curvilinearMonicPolynomial L b₃.2
  have h₁ : p₁.Monic := curvilinearMonicPolynomial_monic L _
  have h₂ : p₂.Monic := curvilinearMonicPolynomial_monic L _
  have h₃ : p₃.Monic := curvilinearMonicPolynomial_monic L _
  have hd₁ : p₁.natDegree = n := CurvilinearUnionCoefficients.degree_monicPolynomial _
  have hd₂ : p₂.natDegree = m := CurvilinearUnionCoefficients.degree_monicPolynomial _
  have hd₃ : p₃.natDegree = n + m := CurvilinearUnionCoefficients.degree_monicPolynomial _
  have ha₁ : (curvilinearPolynomial L b₁.1).degree < p₁.degree := by
    rw [Polynomial.degree_eq_natDegree h₁.ne_zero, hd₁]
    exact curvilinearPolynomial_degree_lt L _
  have ha₂ : (curvilinearPolynomial L b₂.1).degree < p₂.degree := by
    rw [Polynomial.degree_eq_natDegree h₂.ne_zero, hd₂]
    exact curvilinearPolynomial_degree_lt L _
  obtain ⟨hP, hA₁, hA₂⟩ := curvilinearPolynomials_of_disjointUnion
    (curvilinearPolynomial L b₁.1) (curvilinearPolynomial L b₂.1) (curvilinearPolynomial L b₃.1)
    p₁ p₂ p₃ h₁ h₂ h₃ (by rw [hd₁, hd₂, hd₃]) ha₁ ha₂ hc.1 hc.2
  exact exists_unionCoefficientLift hn hm h f g k hP hA₁ hA₂

private theorem tensorProduct_algebraMap_from_factors {S A B T : Type u}
    [CommRing S] [CommRing A] [CommRing B] [CommRing T]
    [Algebra S A] [Algebra S B] [Algebra S T] (f : A ⊗[S] B →ₐ[S] T) :
    Algebra.TensorProduct.productMap (f.comp (Algebra.TensorProduct.includeLeft (R := S)))
      (f.comp (Algebra.TensorProduct.includeRight (R := S))) = f := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp only [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply]
  change f (a ⊗ₜ[S] (1 : B)) * f ((1 : A) ⊗ₜ[S] b) = f (a ⊗ₜ[S] b)
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

local notation "Pair" => PairRing K D E
local notation "Out" => CoordinateRing K (ferrersWords F)
local notation "Triple" => CurvilinearTripleRing K n m

private theorem exists_parameterLift_of_disjointTripleSpecMap
    (a : (Pair ⊗[K] Out) →ₐ[K] L)
    (q : Spec (CommRingCat.of L) ⟶ (disjointPairOpen K hn hm : Scheme))
    (hv : Spec.map (CommRingCat.ofHom a.toRingHom) ≫ curvilinearTripleToAmbient K hn hm h =
      q ≫ globalUnionGraphMap K hn hm h) :
    ∃ t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Params),
      t ≫ curvilinearUnionParameterImmersion K hn hm h =
        Spec.map (CommRingCat.ofHom a.toRingHom) := by
  let p : Pair →ₐ[K] L := a.comp (Algebra.TensorProduct.includeLeft (R := K)
    (A := Pair) (B := Out))
  let k : Out →ₐ[K] L := a.comp (Algebra.TensorProduct.includeRight (R := K)
    (A := Pair) (B := Out))
  let f : CoordinateRing K (ferrersWords D) →ₐ[K] L :=
    p.comp (Algebra.TensorProduct.includeLeft (R := K))
  let g : CoordinateRing K (ferrersWords E) →ₐ[K] L :=
    p.comp (Algebra.TensorProduct.includeRight (R := K))
  have hP : Algebra.TensorProduct.productMap f g = p := tensorProduct_algebraMap_from_factors p
  have hT : Algebra.TensorProduct.productMap p k = a := by
    apply Algebra.TensorProduct.ext' (R := K) (S := K) (A := Pair) (B := Out)
    intro x y
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change a (x ⊗ₜ[K] (1 : Out)) * a ((1 : Pair) ⊗ₜ[K] y) = a (x ⊗ₜ[K] y)
    rw [← map_mul]
    apply congrArg a
    have hx : x * (1 : Pair) = x := mul_one x
    have hy : (1 : Out) * y = y := one_mul y
    exact (Algebra.TensorProduct.tmul_mul_tmul (R := K) x (1 : Pair) (1 : Out) y).trans
      (congrArg₂ (fun l r ↦ l ⊗ₜ[K] r) hx hy)
  have hSpec := curvilinearColumnChartTriple_toAmbient K hn hm h f g k
  rw [hP, hT] at hSpec
  have hq := hv.symm.trans hSpec
  obtain ⟨u, hu⟩ := exists_parameterLift_of_disjointChartTriple hn hm h f g k q hq
  refine ⟨Spec.map (CommRingCat.ofHom u.toRingHom), ?_⟩
  rw [curvilinearUnionParameterImmersion, spec_algHom_comp, hu, hP, hT]

omit [Algebra K L] in
/-- An arbitrary point of the triple chart known to be in the disjoint
graph has a lift to the coefficient parameter scheme. -/
theorem exists_parameterLift_of_disjointTriplePoint
    (v : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Triple))
    (q : Spec (CommRingCat.of L) ⟶ (disjointPairOpen K hn hm : Scheme))
    (hv : v ≫ curvilinearTripleToAmbient K hn hm h = q ≫ globalUnionGraphMap K hn hm h) :
    ∃ t : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of Params),
      t ≫ curvilinearUnionParameterImmersion K hn hm h = v := by
  let f₀ := Spec.preimage v
  let hAlg : Algebra K L := (f₀.hom.comp (algebraMap K Triple)).toAlgebra
  let a : Triple →ₐ[K] L := ⟨f₀.hom, fun _ ↦ rfl⟩
  have ha : Spec.map (CommRingCat.ofHom a.toRingHom) = v := Spec.map_preimage v
  obtain ⟨t, ht⟩ := exists_parameterLift_of_disjointTripleSpecMap hn hm h a q (ha ▸ hv)
  exact ⟨t, ht.trans ha⟩

end QtSelection.Geometry.Column
