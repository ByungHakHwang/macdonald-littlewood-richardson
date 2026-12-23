import QtSelection.Geometry.AffineFamily.ResidualSocleCoordinates
import QtSelection.Geometry.AffineFamily.ResidualSubline

/-!
# Relative affine charts for residual sublines

A linear functional trivializes the residual line on the corresponding
open chart. The normalized generator satisfies one affine linear equation
for the functional and the linear equations expressing its annihilation
by all shifted coordinate operators.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.AffineFamily

section LinearEquations

variable {R σ ι : Type*} [CommRing R] [Fintype ι]

/-- The affine linear equations defining the chart, in a basis of the ambient algebra. -/
def residualLinearChartEquation (ℓ : ι → R) (E : σ → ι → ι → R) :
    Option (σ × ι) → MvPolynomial ι R
  | none => (∑ j, C (ℓ j) * X j) - 1
  | some (s, i) => ∑ j, C (E s i j) * X j

/-- The relative chart ring of the system of linear equations. -/
abbrev ResidualLinearChartRing (ℓ : ι → R) (E : σ → ι → ι → R) :=
  MvPolynomial ι R ⧸ Ideal.span (Set.range (residualLinearChartEquation ℓ E))

variable (ℓ : ι → R) (E : σ → ι → ι → R)
variable (T : Type*) [CommRing T] [Algebra R T]

/-- The normalized solutions over a test algebra. -/
abbrev ResidualLinearChartSolution :=
  {v : ι → T //
    (∑ j, algebraMap R T (ℓ j) * v j) = 1 ∧
      ∀ s i, (∑ j, algebraMap R T (E s i j) * v j) = 0}

private theorem eval_residualLinearChartEquation_zero (v : ι → T) :
    (∀ k, aeval v (residualLinearChartEquation ℓ E k) = 0) ↔
      ((∑ j, algebraMap R T (ℓ j) * v j) = 1 ∧
        ∀ s i, (∑ j, algebraMap R T (E s i j) * v j) = 0) := by
  constructor
  · intro h
    refine ⟨?_, fun s i ↦ ?_⟩
    · simpa [residualLinearChartEquation, sub_eq_zero] using h none
    · simpa [residualLinearChartEquation] using h (some (s, i))
  · intro h k
    cases k with
    | none => simpa [residualLinearChartEquation, sub_eq_zero] using h.1
    | some k =>
      obtain ⟨s, i⟩ := k
      simpa [residualLinearChartEquation] using h.2 s i

private def residualLinearChartSolutionEval (v : ResidualLinearChartSolution ℓ E T) :
    ResidualLinearChartRing ℓ E →ₐ[R] T := by
  have h : Ideal.span (Set.range (residualLinearChartEquation ℓ E)) ≤
      RingHom.ker (aeval v.val).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact RingHom.mem_ker.mpr ((eval_residualLinearChartEquation_zero ℓ E T v.val).mpr v.property k)
  exact Ideal.Quotient.liftₐ _ (aeval v.val) (fun _ hp ↦ h hp)

private theorem eval_residualLinearChartSolution (g : ResidualLinearChartRing ℓ E →ₐ[R] T) :
    aeval (fun j ↦ g (Ideal.Quotient.mk _ (X j))) =
      g.comp (Ideal.Quotient.mkₐ R (Ideal.span (Set.range (residualLinearChartEquation ℓ E)))) := by
  apply algHom_ext
  intro i
  rw [aeval_X]
  rfl

/-- Maps from the chart ring are precisely normalized solutions. -/
def residualLinearChartPointEquiv :
    ResidualLinearChartSolution ℓ E T ≃ (ResidualLinearChartRing ℓ E →ₐ[R] T) where
  toFun := residualLinearChartSolutionEval ℓ E T
  invFun g := ⟨fun j ↦ g (Ideal.Quotient.mk _ (X j)),
    (eval_residualLinearChartEquation_zero ℓ E T _).mp (by
      rw [eval_residualLinearChartSolution]
      intro k
      change g (Ideal.Quotient.mk _ (residualLinearChartEquation ℓ E k)) = 0
      have h : residualLinearChartEquation ℓ E k ∈
          Ideal.span (Set.range (residualLinearChartEquation ℓ E)) :=
        Ideal.subset_span (Set.mem_range_self k)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero])⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    exact aeval_X v.val j
  right_inv g := by
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change aeval (fun j ↦ g (Ideal.Quotient.mk _ (X j))) p = g (Ideal.Quotient.mk _ p)
    rw [eval_residualLinearChartSolution]
    rfl

@[simp]
theorem residualLinearChartPointEquiv_symm_apply (g : ResidualLinearChartRing ℓ E →ₐ[R] T)
    (j : ι) :
    ((residualLinearChartPointEquiv ℓ E T).symm g).val j = g (Ideal.Quotient.mk _ (X j)) :=
  rfl

variable {T} {U : Type*} [CommRing U] [Algebra R U]

end LinearEquations

set_option backward.isDefEq.respectTransparency false

section NormalizedBasis

variable {R σ : Type*} [CommRing R] {n : ℕ}
variable (G : AffineFamily σ R (n + 1)) (c : σ → R)

local notation "A" => MvPolynomial σ R ⧸ (AffineFamily.ideal G)

variable (ℓ : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R)

/-- The normalized residual vectors for the chosen linear functional. -/
abbrev ResidualNormalizedVector :=
  {v : A // ℓ v = 1 ∧ ∀ s, Ideal.Quotient.mk G.ideal (X s - C (c s)) * v = 0}

private theorem residualNormalizedVector_span_bijective (v : ResidualNormalizedVector G c ℓ) :
    Function.Bijective (ℓ.comp (Submodule.span R {v.val}).subtype) := by
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.property
    have hax : a = ℓ x := by
      simpa [v.property.1, smul_eq_mul] using congrArg (fun w : A ↦ ℓ w) ha
    have hby : b = ℓ y := by
      simpa [v.property.1, smul_eq_mul] using congrArg (fun w : A ↦ ℓ w) hb
    have hab : a = b := hax.trans (hxy.trans hby.symm)
    exact Subtype.ext (ha.symm.trans (hab ▸ hb))
  · intro a
    refine ⟨⟨a • v.val, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩, ?_⟩
    change ℓ (a • v.val) = a
    rw [map_smul, v.property.1, smul_eq_mul, mul_one]

private def residualSublineOfNormalizedVector (v : ResidualNormalizedVector G c ℓ) :
    ResidualSubline G c := by
  let L := Submodule.span R {v.val}
  let e := LinearEquiv.ofBijective (ℓ.comp L.subtype)
    (residualNormalizedVector_span_bijective G c ℓ v)
  refine ⟨L, ⟨e.symm.toLinearMap.comp ℓ, ?_⟩, ?_, ?_⟩
  · apply LinearMap.ext
    intro w
    exact e.symm_apply_apply w
  · intro p
    let : Nontrivial R := p.nontrivial
    rw [congrFun (Module.rankAtStalk_eq_of_equiv e) p, Module.rankAtStalk_self]
    rfl
  · intro x hx s
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    calc
      _ = a • (Ideal.Quotient.mk G.ideal (X s - C (c s)) * v.val) :=
        @Algebra.mul_smul_comm R A _ _ _ a _ _
      _ = 0 := by rw [v.property.2 s, smul_zero]

/-- A residual subline in the functional's chart has a unique normalized
generator, and every normalized residual vector gives such a subline. -/
def residualSublineNormalizedEquiv :
    {L : ResidualSubline G c // Function.Bijective (ℓ.comp L.line.subtype)} ≃
      ResidualNormalizedVector G c ℓ where
  toFun L :=
    let e := LinearEquiv.ofBijective (ℓ.comp L.val.line.subtype) L.property
    let v := e.symm 1
    ⟨v.val, e.apply_symm_apply 1, L.val.annihilated v.val v.property⟩
  invFun v := ⟨residualSublineOfNormalizedVector G c ℓ v,
    residualNormalizedVector_span_bijective G c ℓ v⟩
  left_inv L := by
    apply Subtype.ext
    apply ResidualSubline.ext
    let e := LinearEquiv.ofBijective (ℓ.comp L.val.line.subtype) L.property
    let v := e.symm 1
    change Submodule.span R {v.val} = L.val.line
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property)) ?_
    intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨ℓ x, ?_⟩
    have h : ℓ x • v = (⟨x, hx⟩ : L.val.line) := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
      rfl
    exact congrArg Subtype.val h
  right_inv v := by
    apply Subtype.ext
    let L := Submodule.span R {v.val}
    let e := LinearEquiv.ofBijective (ℓ.comp L.subtype)
      (residualNormalizedVector_span_bijective G c ℓ v)
    let w : L := ⟨v.val, Submodule.mem_span_singleton_self _⟩
    have h : e.symm 1 = w := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact v.property.1.symm
    change (e.symm 1).val = v.val
    exact congrArg Subtype.val h

@[simp]
theorem residualSublineNormalizedEquiv_symm_line (v : ResidualNormalizedVector G c ℓ) :
    ((residualSublineNormalizedEquiv G c ℓ).symm v).val.line = Submodule.span R {v.val} :=
  rfl

end NormalizedBasis

section Relative

variable {R σ ι : Type*} [CommRing R] [Fintype ι] {n : ℕ}
variable (G : AffineFamily σ R (n + 1)) (c : σ → R)

local notation "A" => MvPolynomial σ R ⧸ (AffineFamily.ideal G)

variable (b : Module.Basis ι R (MvPolynomial σ R ⧸ G.ideal))
variable (ℓ : (MvPolynomial σ R ⧸ G.ideal) →ₗ[R] R)

/-- Matrix of multiplication by each shifted coordinate of the residual point. -/
def residualSublineShiftMatrix (s : σ) (i j : ι) : R :=
  b.equivFun (Ideal.Quotient.mk G.ideal (X s - C (c s)) * b j) i

/-- The affine algebra presenting a functional chart on the relative residual fibre. -/
abbrev ResidualSublineAffineRing :=
  ResidualLinearChartRing (fun i ↦ ℓ (b i)) (residualSublineShiftMatrix G c b)

variable (T : Type*) [CommRing T] [Algebra R T]

local notation "GT" => G.baseChange (algebraMap R T)
local notation "AT" => MvPolynomial σ T ⧸ (AffineFamily.ideal (G.baseChange (algebraMap R T)))
local notation "ct" => (fun s ↦ algebraMap R T (c s))
local notation "q" => quotientBaseChangeEquiv (S := T) (AffineFamily.ideal G)

/-- The ambient basis after extending the coefficient ring of a larger family. -/
def residualSublineChartBasis : Module.Basis ι T AT :=
  (b.baseChange T).map (q).toLinearEquiv

local notation "B" => residualSublineChartBasis G b T

/-- The chosen functional descends to each test algebra by extending its coefficients. -/
def residualSublineChartFunctional : AT →ₗ[T] T :=
  (B).constr T (fun i ↦ algebraMap R T (ℓ (b i)))

omit [Fintype ι] in
theorem residualSublineChartBasis_apply (j : ι) :
    B j = q (1 ⊗ₜ[R] b j) := by
  rw [residualSublineChartBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  rfl

private theorem residualSublineChartBasis_equivFun_one_tmul (x : A) (i : ι) :
    (B).equivFun (q (1 ⊗ₜ[R] x)) i = algebraMap R T (b.equivFun x i) := by
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  let Q := (q).toLinearEquiv
  change (b.baseChange T).repr (Q.symm (Q (1 ⊗ₜ[R] x))) i = _
  rw [Q.symm_apply_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

omit [Fintype ι] in
private theorem residualSublineChartBasis_shift_mul (s : σ) (j : ι) :
    Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s))) * B j =
      q (1 ⊗ₜ[R] (Ideal.Quotient.mk G.ideal (X s - C (c s)) * b j)) := by
  have h : q (1 ⊗ₜ[R] (Ideal.Quotient.mk G.ideal (X s - C (c s)))) =
      Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s))) := by
    rw [quotientBaseChangeEquiv_one_tmul_mk, map_sub, map_X, map_C]
    rfl
  rw [← h, residualSublineChartBasis_apply]
  let x : A := Ideal.Quotient.mk G.ideal (X s - C (c s))
  exact (map_mul (q) (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] b j)).symm.trans
    (congrArg (fun y : T ⊗[R] A ↦ q y) (by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]))

/-- Coefficient extension preserves the coordinate matrix of the shifted multiplication action. -/
theorem residualSublineChartBasis_shift_mul_coordinates (z : AT) (s : σ) (i : ι) :
    (B).equivFun (Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s))) * z) i =
      ∑ j, algebraMap R T (residualSublineShiftMatrix G c b s i j) * (B).equivFun z j := by
  let x := (B).equivFun z
  have h : z = ∑ j, x j • B j := by
    rw [← Module.Basis.equivFun_symm_apply]
    exact ((B).equivFun.symm_apply_apply z).symm
  calc
    _ = (B).equivFun (Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s))) *
        (∑ j, x j • B j)) i := congrArg (fun w : AT ↦ (B).equivFun
          (Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s))) * w) i) h
    _ = _ := by
      simp only [Finset.mul_sum, map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      let a : AT := Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s)))
      change (B).equivFun (a * (x j • B j)) i = _
      have hmul : a * (x j • B j) = x j • (a * B j) :=
        @Algebra.mul_smul_comm T AT _ _ _ (x j) a (B j)
      rw [hmul, map_smul, Pi.smul_apply, smul_eq_mul,
        show a * B j = _ from residualSublineChartBasis_shift_mul G c b T s j,
        residualSublineChartBasis_equivFun_one_tmul]
      exact mul_comm _ _

private theorem normalized_iff_linearEquations (z : AT) :
    (residualSublineChartFunctional G b ℓ T z = 1 ∧
      ∀ s, Ideal.Quotient.mk (AffineFamily.ideal GT) (X s - C (algebraMap R T (c s))) * z = 0) ↔
    ((∑ j, algebraMap R T (ℓ (b j)) * (B).equivFun z j) = 1 ∧
      ∀ s i, (∑ j, algebraMap R T (residualSublineShiftMatrix G c b s i j) * (B).equivFun z j) = 0) := by
  have hℓ : residualSublineChartFunctional G b ℓ T z =
      ∑ j, algebraMap R T (ℓ (b j)) * (B).equivFun z j := by
    unfold residualSublineChartFunctional
    rw [Module.Basis.constr_apply_fintype]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  let hE := residualSublineChartBasis_shift_mul_coordinates G c b T z
  rw [hℓ]
  constructor
  · rintro ⟨h, hz⟩
    exact ⟨h, fun s i ↦ by rw [← hE, hz, map_zero, Pi.zero_apply]⟩
  · rintro ⟨h, hz⟩
    refine ⟨h, fun s ↦ (B).equivFun.injective ?_⟩
    funext i
    rw [hE, hz, map_zero, Pi.zero_apply]

/-- A functional chart on the actual residual sublines represents the points
of the stated affine algebra over arbitrary coefficient rings. -/
def residualSublineAffineChartPointEquiv :
    {L : ResidualSubline GT ct //
      Function.Bijective ((residualSublineChartFunctional G b ℓ T).comp L.line.subtype)} ≃
      (ResidualSublineAffineRing G c b ℓ →ₐ[R] T) :=
  (residualSublineNormalizedEquiv GT ct (residualSublineChartFunctional G b ℓ T)).trans
    (((B).equivFun.toEquiv.subtypeEquiv (normalized_iff_linearEquations G c b ℓ T)).trans
      (residualLinearChartPointEquiv _ _ T))

/-- A test point's line is the span of the normalized generator obtained by evaluation. -/
theorem residualSublineAffineChartPointEquiv_symm_line
    (g : ResidualSublineAffineRing G c b ℓ →ₐ[R] T) :
    ((residualSublineAffineChartPointEquiv G c b ℓ T).symm g).val.line =
      Submodule.span T {(B).equivFun.symm (fun i ↦ g (Ideal.Quotient.mk _ (X i)))} :=
  rfl

variable {T} {U : Type*} [CommRing U] [Algebra R U]

private theorem residualSublineChartCoefficientMap_ideal (f : T →ₐ[R] U) :
    (AffineFamily.ideal GT) ≤
      ((G.baseChange (algebraMap R U)).ideal).comap (MvPolynomial.map f.toRingHom) := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [baseChange_ideal, baseChange_ideal, Ideal.map_map]
  have h : (MvPolynomial.map (σ := σ) f.toRingHom).comp (MvPolynomial.map (algebraMap R T)) =
      MvPolynomial.map (algebraMap R U) := by
    apply RingHom.ext
    intro p
    change MvPolynomial.map f.toRingHom (MvPolynomial.map (algebraMap R T) p) =
      MvPolynomial.map (algebraMap R U) p
    rw [MvPolynomial.map_map]
    exact congrArg (fun h : R →+* U ↦ MvPolynomial.map h p) f.comp_algebraMap
  rw [h]

/-- The scalar extension map between the two ambient quotient algebras. -/
def residualSublineChartCoefficientMap (f : T →ₐ[R] U) :
    AT →+* (MvPolynomial σ U ⧸ (G.baseChange (algebraMap R U)).ideal) :=
  Ideal.quotientMap _ (MvPolynomial.map f.toRingHom) (residualSublineChartCoefficientMap_ideal G f)

@[simp]
theorem residualSublineChartCoefficientMap_mk (f : T →ₐ[R] U) (p : MvPolynomial σ T) :
    residualSublineChartCoefficientMap G f (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (MvPolynomial.map f.toRingHom p) :=
  Ideal.quotientMap_mk

theorem residualSublineChartCoefficientMap_smul (f : T →ₐ[R] U) (a : T) (z : AT) :
    residualSublineChartCoefficientMap G f (a • z) =
      f a • residualSublineChartCoefficientMap G f z := by
  let Q := MvPolynomial σ U ⧸ (G.baseChange (algebraMap R U)).ideal
  rw [@Algebra.smul_def T AT _ _ _ a z, map_mul,
    @Algebra.smul_def U Q _ _ _ (f a) (residualSublineChartCoefficientMap G f z)]
  change residualSublineChartCoefficientMap G f (Ideal.Quotient.mk (AffineFamily.ideal GT) (C a)) * _ =
    Ideal.Quotient.mk (G.baseChange (algebraMap R U)).ideal (C (f a)) * _
  rw [residualSublineChartCoefficientMap_mk, MvPolynomial.map_C]
  rfl

omit [Fintype ι] in
theorem residualSublineChartCoefficientMap_basis (f : T →ₐ[R] U) (i : ι) :
    residualSublineChartCoefficientMap G f (residualSublineChartBasis G b T i) =
      residualSublineChartBasis G b U i := by
  rw [residualSublineChartBasis_apply, residualSublineChartBasis_apply]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (b i)
  rw [← hp]
  rw [quotientBaseChangeEquiv_one_tmul_mk, quotientBaseChangeEquiv_one_tmul_mk]
  change residualSublineChartCoefficientMap G f (Ideal.Quotient.mk (AffineFamily.ideal GT)
    (MvPolynomial.map (algebraMap R T) p)) =
    Ideal.Quotient.mk (G.baseChange (algebraMap R U)).ideal (MvPolynomial.map (algebraMap R U) p)
  rw [residualSublineChartCoefficientMap_mk, MvPolynomial.map_map]
  exact congrArg (fun h : R →+* U ↦ Ideal.Quotient.mk _ (MvPolynomial.map h p)) f.comp_algebraMap

theorem residualSublineChartCoefficientMap_coordinates (f : T →ₐ[R] U) (v : ι → T) :
    residualSublineChartCoefficientMap G f ((residualSublineChartBasis G b T).equivFun.symm v) =
      (residualSublineChartBasis G b U).equivFun.symm (fun i ↦ f (v i)) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [residualSublineChartCoefficientMap_smul, residualSublineChartCoefficientMap_basis]

end Relative

end QtSelection.Geometry.AffineFamily
