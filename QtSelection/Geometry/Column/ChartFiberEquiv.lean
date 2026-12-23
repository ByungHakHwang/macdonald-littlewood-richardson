import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartFiberCoordinates

/-!
# Transport of a labelled chart fibre over an isomorphism

An isomorphism between reduced ordered charts transports the fibre at a
compatible point. The transport retains the ordered coordinates, including
on the fibre with its original scheme-theoretic structure.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

open MvPolynomial Representable

universe u

variable (K : Type u) [CommRing K] {n : ℕ}
variable (D E : FerrersIndex.{u} n)

local notation "C" => CoordinateRing K (ferrersWords D)
local notation "C'" => CoordinateRing K (ferrersWords E)
local notation "R" => reducedOrderedChartRing K D
local notation "R'" => reducedOrderedChartRing K E

/-- A chart fibre with its coefficient map specified as an algebra homomorphism. -/
abbrev chartFiberAt (p : C →ₐ[K] K) :=
  @orderedChartFiberRing K _ n D K _ p.toRingHom.toAlgebra

/-- The coordinate of a label in a chart fibre over the given point. -/
abbrev chartFiberAtCoordinate (p : C →ₐ[K] K) (i : OrderedLabel.{u} n × Bool) : chartFiberAt K D p :=
  @orderedChartFiberCoordinate K _ n D K _ p.toRingHom.toAlgebra i

variable (p : CoordinateRing K (ferrersWords D) →ₐ[K] K)
variable (q : CoordinateRing K (ferrersWords E) →ₐ[K] K)

local notation "F" => chartFiberAt K D p
local notation "G" => chartFiberAt K E q

private def chartFiberHom (f : C' →ₐ[K] C) (g : R' →+* R) (hp : p.comp f = q)
    (h : ∀ a, g (algebraMap C' R' a) = algebraMap C R (f a)) : G →ₐ[K] F := by
  let _ : Algebra C K := p.toRingHom.toAlgebra
  let _ : Algebra C' K := q.toRingHom.toAlgebra
  let incl : R →ₐ[C] F := Algebra.TensorProduct.includeRight
  let g' : R' →ₐ[C'] F :=
    { __ := incl.toRingHom.comp g
      commutes' a := by
        change incl (g (algebraMap C' R' a)) = algebraMap C' F a
        rw [h, incl.commutes, IsScalarTower.algebraMap_apply C K F,
          IsScalarTower.algebraMap_apply C' K F]
        exact congrArg (algebraMap K F) (DFunLike.congr_fun hp a) }
  exact AlgHom.liftEquiv C' K R' F g'

private theorem chartFiberHom_coordinate
    (f : C' →ₐ[K] C) (g : R' →+* R) (hp : p.comp f = q)
    (h : ∀ a, g (algebraMap C' R' a) = algebraMap C R (f a))
    {i j : OrderedLabel.{u} n × Bool}
    (hg : g (orderedProjectionRingHom K E (X i)) = orderedProjectionRingHom K D (X j)) :
    chartFiberHom K D E p q f g hp h (chartFiberAtCoordinate K E q i) =
      chartFiberAtCoordinate K D p j := by
  let _ : Algebra C K := p.toRingHom.toAlgebra
  let _ : Algebra C' K := q.toRingHom.toAlgebra
  change chartFiberHom K D E p q f g hp h (1 ⊗ₜ[C'] orderedProjectionRingHom K E (X i)) =
    1 ⊗ₜ[C] orderedProjectionRingHom K D (X j)
  unfold chartFiberHom
  rw [AlgHom.liftEquiv_tmul, one_smul]
  change (1 ⊗ₜ[C] g (orderedProjectionRingHom K E (X i))) = _
  rw [hg]

private theorem chartFiberAt_hom_ext {A : Type u} [CommRing A] [Algebra K A]
    {f g : F →ₐ[K] A} (h : ∀ i, f (chartFiberAtCoordinate K D p i) =
      g (chartFiberAtCoordinate K D p i)) : f = g := by
  let _ : Algebra C K := p.toRingHom.toAlgebra
  have he : f.comp (orderedChartFiberEval K D K) = g.comp (orderedChartFiberEval K D K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, orderedChartFiberEval, MvPolynomial.aeval_X]
    exact h i
  apply AlgHom.ext
  intro a
  obtain ⟨r, rfl⟩ := orderedChartFiberEval_surjective K D K a
  exact DFunLike.congr_fun he r

/-- Isomorphic reduced charts have isomorphic fibres at compatible points,
with the given permutation of ordered coordinate generators. -/
def chartFiberAtEquiv (f : C' ≃ₐ[K] C) (g : R' ≃+* R) (hp : p.comp f.toAlgHom = q)
    (h : ∀ a, g (algebraMap C' R' a) = algebraMap C R (f a))
    (π : Equiv.Perm (OrderedLabel.{u} n × Bool))
    (hπ : ∀ i, g (orderedProjectionRingHom K E (X i)) =
      orderedProjectionRingHom K D (X (π i))) : G ≃ₐ[K] F := by
  have hp' : q.comp f.symm.toAlgHom = p := by
    apply AlgHom.ext
    intro a
    have he := DFunLike.congr_fun hp (f.symm a)
    change p (f (f.symm a)) = q (f.symm a) at he
    rw [f.apply_symm_apply] at he
    exact he.symm
  have h' (a : C) : g.symm (algebraMap C R a) = algebraMap C' R' (f.symm a) := by
    apply g.injective
    rw [g.apply_symm_apply, h, f.apply_symm_apply]
  have hπ' (i : OrderedLabel.{u} n × Bool) :
      g.symm (orderedProjectionRingHom K D (X i)) = orderedProjectionRingHom K E (X (π.symm i)) := by
    apply g.injective
    rw [g.apply_symm_apply, hπ, π.apply_symm_apply]
  let u := chartFiberHom K D E p q f.toAlgHom g.toRingHom hp h
  let v := chartFiberHom K E D q p f.symm.toAlgHom g.symm.toRingHom hp' h'
  have hu (i : OrderedLabel.{u} n × Bool) :
      u (chartFiberAtCoordinate K E q i) = chartFiberAtCoordinate K D p (π i) :=
    chartFiberHom_coordinate K D E p q f.toAlgHom g.toRingHom hp h (hπ i)
  have hv (i : OrderedLabel.{u} n × Bool) :
      v (chartFiberAtCoordinate K D p i) = chartFiberAtCoordinate K E q (π.symm i) :=
    chartFiberHom_coordinate K E D q p f.symm.toAlgHom g.symm.toRingHom hp' h' (hπ' i)
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply chartFiberAt_hom_ext K D p
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hv, hu, π.apply_symm_apply]
  · apply chartFiberAt_hom_ext K E q
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hu, hv, π.symm_apply_apply]

@[simp]
theorem chartFiberAtEquiv_coordinate (f : C' ≃ₐ[K] C) (g : R' ≃+* R) (hp : p.comp f.toAlgHom = q)
    (h : ∀ a, g (algebraMap C' R' a) = algebraMap C R (f a))
    (π : Equiv.Perm (OrderedLabel.{u} n × Bool))
    (hπ : ∀ i, g (orderedProjectionRingHom K E (X i)) =
      orderedProjectionRingHom K D (X (π i))) (i : OrderedLabel.{u} n × Bool) :
    chartFiberAtEquiv K D E p q f g hp h π hπ (chartFiberAtCoordinate K E q i) =
      chartFiberAtCoordinate K D p (π i) :=
  chartFiberHom_coordinate K D E p q f.toAlgHom g.toRingHom hp h (hπ i)

end QtSelection.Geometry.MonomialChart.Atlas
