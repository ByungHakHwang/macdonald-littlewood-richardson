import QtSelection.Geometry.Character.KoszulPointTor

/-!
# The conormal fibre of a weakly regular sequence

At a point where the equations vanish, the degree-one Koszul generators
give a basis of the ideal after tensoring with the coefficient algebra.
This identifies the coordinate exterior power computing Tor with the
exterior power of the actual conormal fibre.
-/

noncomputable section

open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Koszul

open CategoryTheory CategoryTheory.MonoidalCategory RingTheory.Sequence

variable {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
variable {n : ℕ} (a : Fin n → R)

local notation "J" => Ideal.span (Set.range (finEquations a))

/-- The map from the degree-one Koszul module onto the equation ideal. -/
def equationIdealMap : grade R (KoszulFin.{u} n) 1 →ₗ[R] J :=
  (gradeZeroEquiv.toLinearMap.comp (gradeBoundary (finEquations a) 0)).codRestrict
    (J : Submodule R R) fun v ↦ by
      rw [← range_gradeZeroEquiv_comp_boundary (finEquations a)]
      exact LinearMap.mem_range_self _ v

private theorem equationIdealMap_surjective : Function.Surjective (equationIdealMap a) := by
  intro y
  have hy : y.val ∈ LinearMap.range
      (gradeZeroEquiv.toLinearMap.comp (gradeBoundary (finEquations a) 0)) := by
    rw [range_gradeZeroEquiv_comp_boundary]
    exact y.prop
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

private theorem equationIdealMap_ker :
    LinearMap.ker (equationIdealMap a) = LinearMap.ker (gradeBoundary (finEquations a) 0) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hx
    apply gradeZeroEquiv.injective
    rw [map_zero]
    exact congrArg Subtype.val hx
  · intro hx
    apply Subtype.ext
    change gradeZeroEquiv (gradeBoundary (finEquations a) 0 x) = 0
    rw [hx, map_zero]

private theorem equationIdealMap_exact (ha : IsWeaklyRegular R (List.ofFn a)) :
    Function.Exact (gradeBoundary (finEquations a) 1) (equationIdealMap a) := by
  apply LinearMap.exact_iff.mpr
  rw [equationIdealMap_ker]
  exact (range_gradeBoundary_eq_ker_of_isWeaklyRegular a ha 0).symm

private theorem lTensor_gradeBoundary_one_eq_zero
    (h : ∀ i, algebraMap R A (a i) = 0) :
    (gradeBoundary (finEquations a) 1).lTensor A = 0 := by
  have ht := congrArg (fun f : (tensorComplex a (ModuleCat.of R A)).X 2 ⟶
      (tensorComplex a (ModuleCat.of R A)).X 1 ↦ f.hom)
    (tensorComplex_d_eq_zero_at_point A a h 2 1)
  rw [tensorComplex_d_hom, ModuleCat.hom_zero] at ht
  exact ht

private theorem lTensor_injective_of_exact_of_zero
    {L M N : Type u} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module R L] [Module R M] [Module R N] {f : L →ₗ[R] M} {g : M →ₗ[R] N}
    (hexact : Function.Exact f g) (hsurj : Function.Surjective g)
    (hzero : f.lTensor A = 0) : Function.Injective (g.lTensor A) := by
  have hker := LinearMap.exact_iff.mp (lTensor_exact A hexact hsurj)
  rw [hzero, LinearMap.range_zero] at hker
  exact LinearMap.ker_eq_bot.mp hker

/-- Base-changing the map from Koszul generators onto the ideal is an
isomorphism at any coefficient algebra killing the equations. -/
def equationIdealBaseChangeEquiv (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) :
    A ⊗[R] grade R (KoszulFin.{u} n) 1 ≃ₗ[A] A ⊗[R] J := by
  apply LinearEquiv.ofBijective ((equationIdealMap a).baseChange A)
  change Function.Bijective ((equationIdealMap a).lTensor A)
  refine ⟨?_, LinearMap.lTensor_surjective A (equationIdealMap_surjective a)⟩
  let exactProof := @lTensor_injective_of_exact_of_zero R _ A _ _
    (grade R (KoszulFin.{u} n) 2) (grade R (KoszulFin.{u} n) 1) (↥J)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (gradeBoundary (finEquations a) 1) (equationIdealMap a)
  exact exactProof (equationIdealMap_exact a ha) (equationIdealMap_surjective a)
    (lTensor_gradeBoundary_one_eq_zero A a h)

private def oneSubsetEquiv (I : Type u) [DecidableEq I] :
    I ≃ {s : Finset I // s.card = 1} :=
  Equiv.ofBijective (fun i ↦ ⟨{i}, Finset.card_singleton i⟩) <| by
    constructor
    · intro i j hij
      exact Finset.singleton_injective (congrArg Subtype.val hij)
    · intro s
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.property
      exact ⟨i, Subtype.ext hi.symm⟩

private theorem equationIdealMap_gradeBasis_singleton (i : (KoszulFin.{u} n)) :
    equationIdealMap a (gradeBasis R (KoszulFin.{u} n) 1 (oneSubsetEquiv (KoszulFin.{u} n) i)) =
      ⟨finEquations a i, Ideal.subset_span ⟨i, rfl⟩⟩ := by
  apply Subtype.ext
  have hx : (gradeBasis R (KoszulFin.{u} n) 1 (oneSubsetEquiv (KoszulFin.{u} n) i)).val = Finsupp.single {i} 1 :=
    Finsupp.supportedEquivFinsupp_symm_single _ _ _
  change gradeZeroEquiv (gradeBoundary (finEquations a) 0
    (gradeBasis R (KoszulFin.{u} n) 1 (oneSubsetEquiv (KoszulFin.{u} n) i))) = finEquations a i
  simp [gradeZeroEquiv_apply, gradeBoundary_coe, hx, boundary_single, basisBoundary,
    deleteCoefficient, lowerCard, Finset.filter_singleton]

/-- A basis of the conormal fibre at a coefficient algebra point, indexed by
the chosen weakly regular equations. -/
def pointConormalBasis (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) : Module.Basis (KoszulFin.{u} n) A (A ⊗[R] J) :=
  (((gradeBasis R (KoszulFin.{u} n) 1).reindex (oneSubsetEquiv (KoszulFin.{u} n)).symm).baseChange A).map
    (equationIdealBaseChangeEquiv A a ha h)

@[simp] theorem pointConormalBasis_apply (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) (i : (KoszulFin.{u} n)) :
    pointConormalBasis A a ha h i =
      (1 : A) ⊗ₜ[R] (⟨finEquations a i, Ideal.subset_span ⟨i, rfl⟩⟩ : J) := by
  simp only [pointConormalBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm]
  change (equationIdealMap a).baseChange A
    ((1 : A) ⊗ₜ[R] gradeBasis R (KoszulFin.{u} n) 1 (oneSubsetEquiv (KoszulFin.{u} n) i)) = _
  rw [LinearMap.baseChange_tmul, equationIdealMap_gradeBasis_singleton]

/-- Coordinate vectors identify with the conormal fibre by the actual
equation classes. -/
def pointConormalCoordinateEquiv (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) : ((KoszulFin.{u} n) → A) ≃ₗ[A] A ⊗[R] J :=
  (Pi.basisFun A (KoszulFin.{u} n)).equiv (pointConormalBasis A a ha h) (Equiv.refl _)

@[simp] theorem pointConormalCoordinateEquiv_single (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) (i : (KoszulFin.{u} n)) :
    pointConormalCoordinateEquiv A a ha h (Pi.single i 1) =
      (1 : A) ⊗ₜ[R] (⟨finEquations a i, Ideal.subset_span ⟨i, rfl⟩⟩ : J) := by
  rw [← Pi.basisFun_apply, pointConormalCoordinateEquiv, Module.Basis.equiv_apply,
    Equiv.refl_apply, pointConormalBasis_apply]

theorem pointConormalCoordinateEquiv_intertwines (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0)
    (f : (KoszulFin.{u} n → A) →ₗ[A] (KoszulFin.{u} n → A))
    (g : (A ⊗[R] J) →ₗ[A] (A ⊗[R] J))
    (hg : ∀ i : KoszulFin.{u} n, g ((1 : A) ⊗ₜ[R]
      (⟨finEquations a i, Ideal.subset_span ⟨i, rfl⟩⟩ : J)) =
      pointConormalCoordinateEquiv A a ha h (f (Pi.single i 1))) :
    g.comp (pointConormalCoordinateEquiv A a ha h).toLinearMap =
      (pointConormalCoordinateEquiv A a ha h).toLinearMap.comp f := by
  apply (Pi.basisFun A (KoszulFin.{u} n)).ext
  intro i
  simpa only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    pointConormalCoordinateEquiv_single] using hg i

/-- The exterior action of a linear equivalence is a linear equivalence. -/
def exteriorLinearEquiv {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] (e : M ≃ₗ[S] N) (p : ℕ) :
    ⋀[S]^p M ≃ₗ[S] ⋀[S]^p N :=
  LinearEquiv.ofLinearMap (exteriorPower.map p e.toLinearMap)
    (exteriorPower.map p e.symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

/-- When weakly regular equations vanish at a point, actual Tor identifies
with the exterior power of the conormal fibre of their ideal. -/
def torPointIsoConormalExterior (ha : IsWeaklyRegular R (List.ofFn a))
    (h : ∀ i, algebraMap R A (a i) = 0) (p : ℕ) :
    ((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R A)).obj
        (ModuleCat.of R (R ⧸ J)) ≅
      ModuleCat.of R (⋀[A]^p (A ⊗[R] J)) :=
  torPointIsoExterior A a ha h p ≪≫
    ((exteriorLinearEquiv (pointConormalCoordinateEquiv A a ha h) p).restrictScalars R).toModuleIso

end QtSelection.Geometry.Koszul
