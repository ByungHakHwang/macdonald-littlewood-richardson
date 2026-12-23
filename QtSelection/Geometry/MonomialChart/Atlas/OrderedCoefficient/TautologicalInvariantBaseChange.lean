import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalAveraging

/-!
# Fixed subalgebras commute with base change

When a finite group has invertible order, the averaging operator commutes
with tensoring by an arbitrary coefficient algebra. Its image is the
fixed subalgebra before and after base change.
-/

open scoped TensorProduct

namespace QtSelection.Geometry.MonomialChart.Atlas

variable {R C G : Type*} [CommRing R] [CommRing C] [Algebra R C] [Group G]

/-- Change the coefficient algebra of a group action by algebra endomorphisms. -/
def baseChangedAlgebraAction (T : Type*) [CommRing T] [Algebra R T]
    (act : G →* (C →ₐ[R] C)) :
    G →* ((T ⊗[R] C) →ₐ[T] (T ⊗[R] C)) where
  toFun g := Algebra.TensorProduct.map (AlgHom.id T T) (act g)
  map_one' := by
    change Algebra.TensorProduct.map (AlgHom.id T T) (act 1) = AlgHom.id T _
    rw [map_one]
    exact Algebra.TensorProduct.map_id
  map_mul' g h := by
    change Algebra.TensorProduct.map (AlgHom.id T T) (act (g * h)) =
      (Algebra.TensorProduct.map (AlgHom.id T T) (act g)).comp
        (Algebra.TensorProduct.map (AlgHom.id T T) (act h))
    rw [map_mul]
    exact Algebra.TensorProduct.map_id_comp _ _

@[simp]
theorem baseChangedAlgebraAction_tmul (T : Type*) [CommRing T] [Algebra R T]
    (act : G →* (C →ₐ[R] C)) (g : G) (t : T) (c : C) :
    baseChangedAlgebraAction T act g (t ⊗ₜ[R] c) = t ⊗ₜ[R] act g c := rfl

/-- The natural map from the base change of a fixed algebra to the new fixed algebra. -/
def fixedSubalgebraBaseChangeHom (T : Type*) [CommRing T] [Algebra R T]
    (act : G →* (C →ₐ[R] C)) :
    T ⊗[R] fixedSubalgebra act →ₐ[T] fixedSubalgebra (baseChangedAlgebraAction T act) := by
  let j := Algebra.TensorProduct.map (AlgHom.id T T) (fixedSubalgebra act).val
  refine j.codRestrict _ (fun x ↦ (mem_fixedSubalgebra _).mpr (fun g ↦ ?_))
  change ((Algebra.TensorProduct.map (AlgHom.id T T) (act g)).comp j) x = j x
  have h : (act g).comp (fixedSubalgebra act).val = (fixedSubalgebra act).val :=
    AlgHom.ext fun b ↦ (mem_fixedSubalgebra act).mp b.property g
  dsimp only [j]
  rw [← Algebra.TensorProduct.map_id_comp, h]

@[simp]
theorem coe_fixedSubalgebraBaseChangeHom_apply (T : Type*) [CommRing T] [Algebra R T]
    (act : G →* (C →ₐ[R] C)) (x : T ⊗[R] fixedSubalgebra act) :
    (fixedSubalgebraBaseChangeHom T act x : T ⊗[R] C) =
      Algebra.TensorProduct.map (AlgHom.id T T) (fixedSubalgebra act).val x := rfl

variable [Fintype G]

omit [Group G] in
private theorem card_isUnit_baseChange (T : Type*) [CommRing T] [Algebra R T]
    (hcard : IsUnit (Fintype.card G : R)) : IsUnit (Fintype.card G : T) := by
  simpa only [map_natCast] using hcard.map (algebraMap R T)

omit [Group G] in
private theorem map_inv_card_unit (T : Type*) [CommRing T] [Algebra R T]
    (hcard : IsUnit (Fintype.card G : R)) :
    algebraMap R T (↑(hcard.unit⁻¹) : R) = (↑((card_isUnit_baseChange T hcard).unit⁻¹) : T) := by
  have h : Units.map (algebraMap R T).toMonoidHom hcard.unit =
      (card_isUnit_baseChange T hcard).unit := by
    apply Units.ext
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, IsUnit.unit_spec,
      map_natCast]
  rw [← h, Units.coe_map_inv]
  rfl

/-- Tensoring with any coefficient algebra commutes with fixed points when the
group order is invertible. -/
noncomputable def fixedSubalgebraBaseChangeEquiv (T : Type*) [CommRing T] [Algebra R T]
    (act : G →* (C →ₐ[R] C)) (hcard : IsUnit (Fintype.card G : R)) :
    T ⊗[R] fixedSubalgebra act ≃ₐ[T] fixedSubalgebra (baseChangedAlgebraAction T act) := by
  let j := Algebra.TensorProduct.map (AlgHom.id T T) (fixedSubalgebra act).val
  let q := TensorProduct.AlgebraTensorModule.map (LinearMap.id : T →ₗ[T] T)
    (averagingRetraction act hcard)
  have hleft : Function.LeftInverse q j := by
    have hlinear :
        (averagingRetraction act hcard).comp (fixedSubalgebra act).val.toLinearMap = LinearMap.id :=
      LinearMap.ext (averagingRetraction_leftInverse act hcard)
    have hcomp : q.comp j.toLinearMap = LinearMap.id := by
      dsimp only [q, j]
      rw [Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
        ← TensorProduct.AlgebraTensorModule.map_comp, LinearMap.id_comp, hlinear,
        TensorProduct.AlgebraTensorModule.map_id]
    exact fun x ↦ LinearMap.congr_fun hcomp x
  let actT := baseChangedAlgebraAction T act
  let hcardT := card_isUnit_baseChange T hcard
  have havg : j.toLinearMap.comp q =
      (fixedSubalgebra actT).val.toLinearMap.comp (averagingRetraction actT hcardT) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro t c
    change t ⊗ₜ[R] (averagingRetraction act hcard c : C) =
      (averagingRetraction actT hcardT (t ⊗ₜ[R] c) : T ⊗[R] C)
    rw [coe_averagingRetraction_apply, coe_averagingRetraction_apply, TensorProduct.tmul_smul,
      TensorProduct.tmul_sum, ← IsScalarTower.algebraMap_smul T, map_inv_card_unit T hcard]
    simp only [actT, baseChangedAlgebraAction_tmul]
  refine AlgEquiv.ofBijective (fixedSubalgebraBaseChangeHom T act) ⟨?_, ?_⟩
  · intro x y h
    apply hleft.injective
    exact congrArg Subtype.val h
  · intro x
    refine ⟨q (x : T ⊗[R] C), Subtype.ext ?_⟩
    change j (q (x : T ⊗[R] C)) = (x : T ⊗[R] C)
    have h := LinearMap.congr_fun havg (x : T ⊗[R] C)
    apply h.trans
    exact congrArg Subtype.val (averagingRetraction_leftInverse actT hcardT x)

@[simp]
theorem coe_fixedSubalgebraBaseChangeEquiv_apply (T : Type*) [CommRing T] [Algebra R T]
    (act : G →* (C →ₐ[R] C)) (hcard : IsUnit (Fintype.card G : R))
    (x : T ⊗[R] fixedSubalgebra act) :
    (fixedSubalgebraBaseChangeEquiv T act hcard x : T ⊗[R] C) =
      Algebra.TensorProduct.map (AlgHom.id T T) (fixedSubalgebra act).val x := rfl

end QtSelection.Geometry.MonomialChart.Atlas
