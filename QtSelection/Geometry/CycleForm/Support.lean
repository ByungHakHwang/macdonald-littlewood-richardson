import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Support of the ordered cycle of a finite quotient

A cycle point is a pair of coordinates of a residue character of the finite
algebra. A linear pencil with a generic slope detects this: if no residue has
the prescribed pair, its linear eigenvalue is avoided in every residue field.
Consequently every label of an ordered cycle satisfies the quotient relations.
-/

noncomputable section

namespace QtSelection.Geometry.CycleForm

open MvPolynomial

universe u v

variable {K : Type u} [Field K]
variable {A : Type v} [CommRing A] [Algebra K A]

private theorem form_specialize_pencil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : Matrix ι ι K) (t : K) :
    (form x y).map (eval fun b : Bool ↦ if b then t else 1) = (x + t • y).charpoly := by
  rw [form, ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [pencil]

private theorem isRoot_specialize_cyclePolynomial_of_mem
    {D : Multiset (K × K)} {p : K × K} (hp : p ∈ D) (t : K) :
    Polynomial.IsRoot ((cyclePolynomial D).map (eval fun b : Bool ↦ if b then t else 1))
      (p.1 + t * p.2) := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hp
  simp [Polynomial.IsRoot, cyclePolynomial, linearForm]

variable [IsAlgClosed K]

private def maximalResidueHom [Module.Finite K A] (m : MaximalSpectrum A) : A →ₐ[K] K := by
  letI : m.asIdeal.IsMaximal := m.isMaximal
  letI : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field _
  letI : Module.Finite K (A ⧸ m.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K m.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  let e : K ≃ₐ[K] A ⧸ m.asIdeal := AlgEquiv.ofBijective (Algebra.ofId K _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m.asIdeal)

private theorem maximalResidueHom_eq_zero_of_mem [Module.Finite K A]
    (m : MaximalSpectrum A) {w : A} (hw : w ∈ m.asIdeal) : maximalResidueHom (K := K) m w = 0 := by
  simp [maximalResidueHom, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hw]

/-- Every pair in the characteristic cycle of a finite algebra is the pair of
coordinates of one of its characters. -/
theorem exists_algHom_of_mem_cyclePolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι K A) (x y : A) {D : Multiset (K × K)}
    (h : formOfAlgebra B x y = cyclePolynomial D) {p : K × K} (hp : p ∈ D) :
    ∃ e : A →ₐ[K] K, e x = p.1 ∧ e y = p.2 := by
  classical
  let _ : Module.Finite K A := Module.Finite.of_basis B
  let _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  let _ : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  by_contra! hNo
  let r (m : MaximalSpectrum A) := maximalResidueHom (K := K) m
  let bad (m : MaximalSpectrum A) := (p.1 - r m x) / (r m y - p.2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image bad)
  let w := algebraMap K A (p.1 + t * p.2) - (x + t • y)
  have hResidue (m : MaximalSpectrum A) : r m w ≠ 0 := by
    intro hz
    have heq : p.1 + t * p.2 = r m x + t * r m y := by
      simpa only [w, map_sub, map_add, map_smul, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, sub_eq_zero] using hz
    by_cases hy : r m y = p.2
    · have hx : r m x = p.1 := by
        rw [hy] at heq
        exact (add_right_cancel heq).symm
      exact hNo (r m) hx hy
    · have he : t = bad m :=
        (eq_div_iff (sub_ne_zero.mpr hy)).mpr (by linear_combination -heq)
      exact ht (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, he.symm⟩)
  have hUnit : IsUnit w := by
    by_contra hProper
    obtain ⟨J, hJ, hle⟩ := Ideal.exists_le_maximal (Ideal.span {w})
      (fun hTop ↦ hProper (Ideal.span_singleton_eq_top.mp hTop))
    let m : MaximalSpectrum A := ⟨J, hJ⟩
    exact hResidue m (maximalResidueHom_eq_zero_of_mem m (hle (Ideal.subset_span (Set.mem_singleton w))))
  have hMap := congrArg (fun c : Polynomial (MvPolynomial Bool K) ↦
    c.map (eval fun b : Bool ↦ if b then t else 1)) h
  rw [formOfAlgebra, form_specialize_pencil] at hMap
  have hRoot : Polynomial.IsRoot (Algebra.leftMulMatrix B x + t • Algebra.leftMulMatrix B y).charpoly
      (p.1 + t * p.2) := by
    rw [hMap]
    exact isRoot_specialize_cyclePolynomial_of_mem hp t
  have hSpec := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
  apply (spectrum.mem_iff.mp hSpec)
  have hUnit' : IsUnit ((Algebra.leftMulMatrix B) w) :=
    hUnit.map (Algebra.leftMulMatrix B).toMonoidHom
  simpa only [w, map_sub, map_add, map_smul, AlgHom.commutes] using hUnit'

end QtSelection.Geometry.CycleForm

namespace QtSelection.Geometry.MonomialChart

open MvPolynomial QuadraticChart

universe u v

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- A point in the characteristic cycle of a finite plane quotient satisfies every
polynomial in the defining ideal. -/
theorem eval_eq_zero_of_mem_cyclePolynomial {ι : Type v} [Fintype ι] [DecidableEq ι]
    (I : Ideal (Plane (R := K))) (B : Module.Basis ι K (Plane (R := K) ⧸ I))
    {D : Multiset (K × K)} (h : CycleForm.formOfAlgebra B
      (Ideal.Quotient.mk I (X .x)) (Ideal.Quotient.mk I (X .y)) = CycleForm.cyclePolynomial D)
    {p : K × K} (hp : p ∈ D) {f : Plane (R := K)} (hf : f ∈ I) :
    eval (fun | PlaneVar.x => p.1 | PlaneVar.y => p.2) f = 0 := by
  obtain ⟨e, hx, hy⟩ := CycleForm.exists_algHom_of_mem_cyclePolynomial B _ _ h hp
  have he : e.comp (Ideal.Quotient.mkₐ K I) =
      aeval (fun | PlaneVar.x => p.1 | PlaneVar.y => p.2) := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j
    · simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X] using hx
    · simpa only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X] using hy
  rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← he, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

namespace Representable.MatrixPoint

open Atlas

/-- Each label of an ordered cycle of a matrix chart lies in the embedded subscheme. -/
theorem eval_orderedPoint_eq_zero_of_cycleForm_eq {ι : Type v} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ × ℕ} (P : MatrixPoint K w) {n : ℕ}
    (p : OrderedLabel.{u} n → K × K) (h : P.cycleForm = orderedPointForm p)
    (i : OrderedLabel.{u} n) {f : Plane (R := K)} (hf : f ∈ P.toOperators.ideal) :
    eval (fun | PlaneVar.x => (p i).1 | PlaneVar.y => (p i).2) f = 0 := by
  rw [P.cycleForm_eq_quotient, orderedPointForm] at h
  have hp : p i ∈ orderedCycle p :=
    Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  exact eval_eq_zero_of_mem_cyclePolynomial _ _ h hp hf

end Representable.MatrixPoint

namespace Atlas

open AlgebraicGeometry CategoryTheory Representable

/-- The ordered coefficient equations force each labelled point to annihilate
the chart ideal over an algebraically closed field. -/
theorem eval_orderedPoint_eq_zero_of_chartOrderedPoint_compatible
    (S : Type u) [CommRing S] [Algebra S K] {n : ℕ} (hn : 0 < n) (D : FerrersIndex.{u} n)
    (f : CoordinateRing S (ferrersWords D) →ₐ[S] K) (p : OrderedLabel.{u} n → K × K)
    (h : (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ferrersChartInclusion S hn D) ≫
        ferrersCycleMap S hn = orderedPointOf S p ≫ orderedCycleMap S n)
    (i : OrderedLabel.{u} n) {q : Plane (R := K)} (hq : q ∈ (homEquivChartIdeal f).val) :
    eval (fun | PlaneVar.x => (p i).1 | PlaneVar.y => (p i).2) q = 0 := by
  exact (pointOfHom f).eval_orderedPoint_eq_zero_of_cycleForm_eq p
    ((chartOrderedPoint_compatible_iff S hn D f p).mp h) i hq

end Atlas

end QtSelection.Geometry.MonomialChart
