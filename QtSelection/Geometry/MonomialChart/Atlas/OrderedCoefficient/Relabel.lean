import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient

/-!
# Relabelling the ordered coefficient fibre product
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

universe u

variable {n : ℕ}

theorem orderedCycle_comp_perm {R : Type u} (p : OrderedLabel.{u} n → R × R)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) : orderedCycle (p ∘ σ) = orderedCycle p := by
  unfold orderedCycle
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv σ]

theorem orderedPointForm_comp_perm {R : Type u} [CommRing R] (p : OrderedLabel.{u} n → R × R)
    (σ : Equiv.Perm (OrderedLabel.{u} n)) : orderedPointForm (p ∘ σ) = orderedPointForm p :=
  congrArg CycleForm.cyclePolynomial (orderedCycle_comp_perm p σ)

variable (S : Type u) [CommRing S]

/-- The ordered point morphism induced by relabelling the two coordinates of every point. -/
def orderedPointRelabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedPointSpace S n ⟶ orderedPointSpace S n :=
  Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename (R := S) fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)).toRingHom)

@[simp]
theorem orderedPointRelabel_one :
    orderedPointRelabel S (1 : Equiv.Perm (OrderedLabel.{u} n)) = 𝟙 (orderedPointSpace S n) := by
  unfold orderedPointRelabel
  have e : MvPolynomial.rename (R := S) (fun i : OrderedLabel.{u} n × Bool ↦
      ((1 : Equiv.Perm (OrderedLabel.{u} n)) i.1, i.2)) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [e]
  exact Spec.map_id _

theorem orderedPointRelabel_mul (σ τ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedPointRelabel S (σ * τ) = orderedPointRelabel S σ ≫ orderedPointRelabel S τ := by
  let ren (e : Equiv.Perm (OrderedLabel.{u} n)) :
      OrderedCoordinateRing S n →ₐ[S] OrderedCoordinateRing S n :=
    MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (e i.1, i.2))
  have he : ren (σ * τ) = (ren σ).comp (ren τ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [ren, Equiv.Perm.mul_apply]
  exact (congrArg (fun f : _ →ₐ[S] _ ↦ Spec.map (CommRingCat.ofHom f.toRingHom)) he).trans
    (spec_algHom_comp (ren σ) (ren τ)).symm

@[reassoc]
theorem orderedPointRelabel_comp_orderedCycleMap (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedPointRelabel S σ ≫ orderedCycleMap S n = orderedCycleMap S n := by
  have hEval : MvPolynomial.rename (fun i : OrderedLabel.{u} n × Bool ↦ (σ i.1, i.2)) =
      orderedPointEval S (universalOrderedPoint S ∘ σ) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [orderedPointEval, universalOrderedPoint]
  unfold orderedPointRelabel orderedCycleMap
  rw [spec_algHom_comp, hEval, eval_orderedCycleCoefficientHom, orderedPointForm_comp_perm]
  rfl

/-- A relabelling of the coefficient fibre product fixes the underlying Hilbert point. -/
def orderedCoefficientRelabel (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedCoefficientFiberProduct S hn ⟶ orderedCoefficientFiberProduct S hn :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ orderedPointRelabel S σ)
    (by rw [Category.assoc, orderedPointRelabel_comp_orderedCycleMap, pullback.condition])

@[reassoc (attr := simp)]
theorem orderedCoefficientRelabel_fst (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedCoefficientRelabel S hn σ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem orderedCoefficientRelabel_snd (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedCoefficientRelabel S hn σ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ orderedPointRelabel S σ :=
  pullback.lift_snd _ _ _

@[simp]
theorem orderedCoefficientRelabel_one (hn : 0 < n) :
    orderedCoefficientRelabel S hn (1 : Equiv.Perm (OrderedLabel.{u} n)) =
      𝟙 (orderedCoefficientFiberProduct S hn) := by
  apply pullback.hom_ext <;> simp

theorem orderedCoefficientRelabel_mul (hn : 0 < n) (σ τ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedCoefficientRelabel S hn (σ * τ) =
      orderedCoefficientRelabel S hn σ ≫ orderedCoefficientRelabel S hn τ := by
  apply pullback.hom_ext
  · simp
  · simp [orderedPointRelabel_mul, Category.assoc]

/-- The relabelling automorphism, with inverse given by the inverse permutation. -/
def orderedCoefficientRelabelIso (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedCoefficientFiberProduct S hn ≅ orderedCoefficientFiberProduct S hn where
  hom := orderedCoefficientRelabel S hn σ
  inv := orderedCoefficientRelabel S hn σ⁻¹
  hom_inv_id := by rw [← orderedCoefficientRelabel_mul, mul_inv_cancel, orderedCoefficientRelabel_one]
  inv_hom_id := by rw [← orderedCoefficientRelabel_mul, inv_mul_cancel, orderedCoefficientRelabel_one]

end QtSelection.Geometry.MonomialChart.Atlas
