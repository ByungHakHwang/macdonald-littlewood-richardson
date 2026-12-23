import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Standard affine charts for lines in a finite free module

A coordinate restricts to an isomorphism on a line precisely when that
line has a generator normalized to one in that coordinate. For a split
line over a local ring, some coordinate provides such a chart.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

variable {R ι : Type*} [CommRing R]

/-- Restriction of a coordinate projection to a submodule. -/
def lineCoordinate (L : Submodule R (ι → R)) (i : ι) : L →ₗ[R] R :=
  (LinearMap.proj i).comp L.subtype

@[simp]
theorem lineCoordinate_apply (L : Submodule R (ι → R)) (i : ι) (v : L) :
    lineCoordinate L i v = (v : ι → R) i := rfl

/-- A normalized vector spans a line on which the indicated coordinate
is a bijection. -/
theorem lineCoordinate_bijective_span (i : ι) (v : ι → R) (hv : v i = 1) :
    Function.Bijective (lineCoordinate (Submodule.span R {v}) i) := by
  constructor
  · intro x y h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.property
    have hax : a = (x : ι → R) i := by
      simpa only [Pi.smul_apply, smul_eq_mul, hv, mul_one] using congrFun ha i
    have hby : b = (y : ι → R) i := by
      simpa only [Pi.smul_apply, smul_eq_mul, hv, mul_one] using congrFun hb i
    have hab : a = b := hax.trans (h.trans hby.symm)
    exact Subtype.ext (ha.symm.trans ((congrArg (fun r : R ↦ r • v) hab).trans hb))
  · intro a
    refine ⟨⟨a • v, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩, ?_⟩
    change a * v i = a
    rw [hv, mul_one]

private theorem span_preimage_one (L : Submodule R (ι → R)) (e : L ≃ₗ[R] R) :
    Submodule.span R {((e.symm 1 : L) : ι → R)} = L := by
  let v := e.symm 1
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)) ?_
  intro w hw
  refine Submodule.mem_span_singleton.mpr ⟨e ⟨w, hw⟩, ?_⟩
  have h : e ⟨w, hw⟩ • v = (⟨w, hw⟩ : L) := by
    apply e.injective
    simp [v, smul_eq_mul]
  exact congrArg Subtype.val h

/-- The standard affine chart of lines defined by a chosen coordinate. -/
def lineChartEquiv (R : Type*) [CommRing R] {ι : Type*} (i : ι) :
    {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)} ≃
      {v : ι → R // v i = 1} where
  toFun L := ⟨(LinearEquiv.ofBijective (lineCoordinate L.val i) L.property).symm 1, by
    exact (LinearEquiv.ofBijective (lineCoordinate L.val i) L.property).apply_symm_apply 1⟩
  invFun v := ⟨Submodule.span R {v.val}, lineCoordinate_bijective_span i v.val v.property⟩
  left_inv L := Subtype.ext (span_preimage_one L.val (LinearEquiv.ofBijective _ L.property))
  right_inv v := by
    apply Subtype.ext
    let w : Submodule.span R {v.val} := ⟨v.val, Submodule.mem_span_singleton_self _⟩
    let e := LinearEquiv.ofBijective (lineCoordinate (Submodule.span R {v.val}) i)
      (lineCoordinate_bijective_span i v.val v.property)
    change (e.symm 1 : ι → R) = v.val
    have he : e.symm 1 = w := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact v.property.symm
    exact congrArg Subtype.val he

@[simp]
theorem lineChartEquiv_symm_val (i : ι) (v : {v : ι → R // v i = 1}) :
    ((lineChartEquiv R i).symm v).val = Submodule.span R {v.val} := rfl

/-- A line in a standard coordinate chart is a split submodule. -/
theorem lineCoordinate_exists_retraction (L : Submodule R (ι → R)) (i : ι)
    (h : Function.Bijective (lineCoordinate L i)) :
    ∃ p : (ι → R) →ₗ[R] L, p.comp L.subtype = LinearMap.id := by
  let e := LinearEquiv.ofBijective (lineCoordinate L i) h
  refine ⟨e.symm.toLinearMap.comp (LinearMap.proj i), ?_⟩
  exact LinearMap.ext fun x ↦ e.symm_apply_apply x

section AffineParameters

variable [DecidableEq ι]

/-- A normalized vector is specified by its remaining coordinates. -/
def normalizedVectorEquiv (R : Type*) [CommRing R] (i : ι) :
    {v : ι → R // v i = 1} ≃ ({j : ι // j ≠ i} → R) where
  toFun v j := v.val j
  invFun w := ⟨fun j ↦ if h : j = i then 1 else w ⟨j, h⟩, by simp⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · subst j
      simp [v.property]
    · simp [hj]
  right_inv w := funext fun j ↦ by simp [j.property]

/-- The polynomial coordinate algebra of the standard affine line chart. -/
def lineChartPointEquiv (K R : Type*) [CommRing K] [CommRing R] [Algebra K R] (i : ι) :
    {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)} ≃
      (MvPolynomial {j : ι // j ≠ i} K →ₐ[K] R) :=
  (lineChartEquiv R i).trans ((normalizedVectorEquiv R i).trans
    { toFun := MvPolynomial.aeval
      invFun := fun f j ↦ f (MvPolynomial.X j)
      left_inv := by intro w; funext j; exact MvPolynomial.aeval_X w j
      right_inv := by intro f; apply MvPolynomial.algHom_ext; simp })

end AffineParameters

section CoefficientExtension

variable [Fintype ι] [DecidableEq ι]
variable (S : Type*) [CommRing S] [Algebra R S]

/-- Change the coefficients of a submodule of the standard finite free module. -/
def lineBaseChange (L : Submodule R (ι → R)) : Submodule S (ι → S) :=
  (L.baseChange S).map (TensorProduct.piScalarRight R S S ι).toLinearMap

@[simp]
theorem lineBaseChange_span_singleton (v : ι → R) :
    lineBaseChange S (Submodule.span R {v}) =
      Submodule.span S {fun j ↦ algebraMap R S (v j)} := by
  rw [lineBaseChange, Submodule.baseChange_span, Set.image_singleton,
    Submodule.map_span, Set.image_singleton]
  congr 2
  funext j
  simp [TensorProduct.piScalarRight_apply, Algebra.smul_def]

/-- Change coefficients in one affine coordinate chart. -/
def lineChartBaseChange (i : ι)
    (L : {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)}) :
    {L : Submodule S (ι → S) // Function.Bijective (lineCoordinate L i)} :=
  (lineChartEquiv S i).symm ⟨fun j ↦ algebraMap R S ((lineChartEquiv R i L).val j), by
    change algebraMap R S ((lineChartEquiv R i L).val i) = 1
    rw [(lineChartEquiv R i L).property, map_one]⟩

@[simp]
theorem lineChartBaseChange_val (i : ι)
    (L : {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)}) :
    (lineChartBaseChange S i L).val = lineBaseChange S L.val := by
  let w := lineChartEquiv R i L
  have hL : L.val = Submodule.span R {w.val} := by
    rw [← lineChartEquiv_symm_val i w, (lineChartEquiv R i).symm_apply_apply]
  change Submodule.span S {fun j ↦ algebraMap R S (w.val j)} = lineBaseChange S L.val
  rw [hL, lineBaseChange_span_singleton]

omit [Fintype ι] in
@[simp]
theorem lineChartPointEquiv_baseChange (K : Type*) [CommRing K]
    [Algebra K R] [Algebra K S] [IsScalarTower K R S] (i : ι)
    (L : {L : Submodule R (ι → R) // Function.Bijective (lineCoordinate L i)}) :
    lineChartPointEquiv K S i (lineChartBaseChange S i L) =
      (IsScalarTower.toAlgHom K R S).comp (lineChartPointEquiv K R i L) := by
  apply MvPolynomial.algHom_ext
  intro j
  change MvPolynomial.aeval
      (normalizedVectorEquiv S i (lineChartEquiv S i (lineChartBaseChange S i L))) (MvPolynomial.X j) =
    algebraMap R S (MvPolynomial.aeval
      (normalizedVectorEquiv R i (lineChartEquiv R i L)) (MvPolynomial.X j))
  rw [lineChartBaseChange, (lineChartEquiv S i).apply_symm_apply,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  rfl

/-- Under flat extension the changed line is the tensor of the original module. -/
def lineBaseChangeEquiv [Module.Flat R S] (L : Submodule R (ι → R)) :
    S ⊗[R] L ≃ₗ[S] lineBaseChange S L :=
  Submodule.toBaseChange.toLinearEquiv S L ≪≫ₗ
    (TensorProduct.piScalarRight R S S ι).submoduleMap (L.baseChange S)

@[simp]
theorem lineBaseChangeEquiv_tmul [Module.Flat R S] (L : Submodule R (ι → R)) (s : S) (z : L) :
    (lineBaseChangeEquiv S L (s ⊗ₜ[R] z) : ι → S) =
      TensorProduct.piScalarRight R S S ι (s ⊗ₜ[R] (z : ι → R)) := rfl

end CoefficientExtension

section LocalCover

variable [IsLocalRing R] [Finite ι]

/-- Every split line over a local ring belongs to a standard coordinate
chart. Splitting is essential because the chosen generator is unimodular. -/
theorem exists_lineCoordinate_bijective_of_local (L : Submodule R (ι → R))
    (e : L ≃ₗ[R] R) (p : (ι → R) →ₗ[R] L) (hp : p.comp L.subtype = LinearMap.id) :
    ∃ i, Function.Bijective (lineCoordinate L i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let v : L := e.symm 1
  let f : (ι → R) →ₗ[R] R := e.toLinearMap.comp p
  have hf : f (v : ι → R) = 1 := by
    change e (p (v : ι → R)) = 1
    have hv := LinearMap.congr_fun hp v
    change p (v : ι → R) = v at hv
    rw [hv]
    exact e.apply_symm_apply 1
  have hs (i : ι) : Pi.single i ((v : ι → R) i) = ((v : ι → R) i) • Pi.single i (1 : R) := by
    funext j
    by_cases hij : i = j
    · subst j
      simp [Pi.smul_apply, smul_eq_mul]
    · simp [Pi.single_eq_of_ne (Ne.symm hij), Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : ι, (v : ι → R) i * f (Pi.single i 1) = 1 := by
    calc
      _ = ∑ i : ι, f (Pi.single i ((v : ι → R) i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hs, map_smul, smul_eq_mul]
      _ = f (v : ι → R) := by
        rw [← map_sum, LinearMap.sum_single_apply]
      _ = 1 := hf
  obtain ⟨i, _, hi⟩ := IsLocalRing.exists_of_isUnit_sum
    (s := Finset.univ) (f := fun i ↦ (v : ι → R) i * f (Pi.single i 1)) (by rw [hsum]; exact isUnit_one)
  have hvi : IsUnit ((v : ι → R) i) := isUnit_of_mul_isUnit_left hi
  obtain ⟨u, hu⟩ := hvi
  refine ⟨i, ?_⟩
  have hcoord : ⇑(lineCoordinate L i) = (Units.mulRight u : Equiv.Perm R) ∘ e := by
    funext w
    have he : w = e w • v := by
      apply e.injective
      simp [v, smul_eq_mul]
    change (w : ι → R) i = e w * (u : R)
    rw [hu]
    exact congrArg (fun a : L ↦ (a : ι → R) i) he
  rw [hcoord]
  exact (Units.mulRight u).bijective.comp e.bijective

end LocalCover

end QtSelection.Geometry.AffineFamily
