module

public import QtSelection.Hook

/-!
# Simultaneous parameter inversion

Invert the variables in the monomial localization first, where they are
units. The resulting involution extends to the fraction field.
-/

public section

namespace QtSelection

private noncomputable def monomials : Submonoid QTPolynomial :=
  Submonoid.closure (Set.range (MvPolynomial.X : Fin 2 → QTPolynomial))

private theorem variable_mem_monomials (i : Fin 2) : MvPolynomial.X i ∈ monomials :=
  Submonoid.subset_closure (Set.mem_range_self i)

private theorem monomials_le_nonZeroDivisors :
    monomials ≤ nonZeroDivisors QTPolynomial := by
  refine Submonoid.closure_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero i)

private abbrev LaurentParameters := Localization monomials

private noncomputable def variableUnit (i : Fin 2) : LaurentParametersˣ :=
  (IsLocalization.map_units LaurentParameters
    (⟨MvPolynomial.X i, variable_mem_monomials i⟩ : monomials)).unit

private theorem variableUnit_val (i : Fin 2) :
    (variableUnit i : LaurentParameters) =
      algebraMap QTPolynomial LaurentParameters (MvPolynomial.X i) :=
  IsUnit.unit_spec _

private noncomputable def invertPoly : QTPolynomial →+* LaurentParameters :=
  MvPolynomial.eval₂Hom ((algebraMap QTPolynomial LaurentParameters).comp MvPolynomial.C)
    (fun i ↦ ↑((variableUnit i)⁻¹))

private theorem invertPoly_C (r : ℚ) :
    invertPoly (MvPolynomial.C r) = algebraMap QTPolynomial LaurentParameters (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem invertPoly_X (i : Fin 2) :
    invertPoly (MvPolynomial.X i) = ↑((variableUnit i)⁻¹) :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem invertPoly_maps_units (p : monomials) : IsUnit (invertPoly p) := by
  have hle : monomials ≤ (IsUnit.submonoid LaurentParameters).comap invertPoly.toMonoidHom := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change IsUnit (invertPoly (MvPolynomial.X i))
    rw [invertPoly_X]
    exact ((variableUnit i)⁻¹).isUnit
  exact hle p.property

private noncomputable def invertLaurent : LaurentParameters →+* LaurentParameters :=
  IsLocalization.lift invertPoly_maps_units

private theorem invertLaurent_algebraMap (p : QTPolynomial) :
    invertLaurent (algebraMap QTPolynomial LaurentParameters p) = invertPoly p :=
  IsLocalization.lift_eq invertPoly_maps_units p

private theorem invertLaurent_variableUnit (i : Fin 2) :
    Units.map invertLaurent.toMonoidHom (variableUnit i) = (variableUnit i)⁻¹ := by
  apply Units.ext
  change invertLaurent (variableUnit i) = _
  rw [variableUnit_val, invertLaurent_algebraMap, invertPoly_X]

private theorem invertLaurent_involutive : Function.Involutive invertLaurent := by
  have h : invertLaurent.comp invertLaurent = RingHom.id _ := by
    apply IsLocalization.ringHom_ext monomials
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply, invertLaurent_algebraMap, invertPoly_C]
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply, invertLaurent_algebraMap, invertPoly_X]
      change (↑(Units.map invertLaurent.toMonoidHom ((variableUnit i)⁻¹)) : LaurentParameters) = _
      rw [map_inv, invertLaurent_variableUnit, inv_inv, variableUnit_val]
  intro x
  exact RingHom.congr_fun h x

private theorem algebraMap_toField_maps_units (p : monomials) :
    IsUnit (algebraMap QTPolynomial QTField p) :=
  isUnit_iff_ne_zero.mpr <|
    (map_ne_zero_iff _ (IsFractionRing.injective QTPolynomial QTField)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp (monomials_le_nonZeroDivisors p.property))

private noncomputable def laurentToField : LaurentParameters →+* QTField :=
  IsLocalization.lift algebraMap_toField_maps_units

private theorem laurentToField_algebraMap (p : QTPolynomial) :
    laurentToField (algebraMap QTPolynomial LaurentParameters p) =
      algebraMap QTPolynomial QTField p :=
  IsLocalization.lift_eq algebraMap_toField_maps_units p

private theorem laurentToField_injective : Function.Injective laurentToField :=
  (IsLocalization.lift_injective_iff algebraMap_toField_maps_units).2 fun _ _ ↦
    (IsLocalization.injective LaurentParameters monomials_le_nonZeroDivisors).eq_iff.trans
      (IsFractionRing.injective QTPolynomial QTField).eq_iff.symm

private noncomputable def invertPolyToField : QTPolynomial →+* QTField :=
  laurentToField.comp (invertLaurent.comp (algebraMap QTPolynomial LaurentParameters))

private theorem invertPolyToField_injective : Function.Injective invertPolyToField :=
  laurentToField_injective.comp (invertLaurent_involutive.injective.comp
    (IsLocalization.injective LaurentParameters monomials_le_nonZeroDivisors))

private noncomputable def invertField : QTField →+* QTField :=
  IsFractionRing.lift invertPolyToField_injective

private theorem invertField_C (r : ℚ) :
    invertField (algebraMap QTPolynomial QTField (MvPolynomial.C r)) =
      algebraMap QTPolynomial QTField (MvPolynomial.C r) := by
  rw [invertField, IsFractionRing.lift_algebraMap, invertPolyToField]
  simp only [RingHom.comp_apply, invertLaurent_algebraMap, invertPoly_C, laurentToField_algebraMap]

private theorem invertField_X (i : Fin 2) :
    invertField (algebraMap QTPolynomial QTField (MvPolynomial.X i)) =
      (algebraMap QTPolynomial QTField (MvPolynomial.X i))⁻¹ := by
  rw [invertField, IsFractionRing.lift_algebraMap, invertPolyToField]
  simp only [RingHom.comp_apply, invertLaurent_algebraMap, invertPoly_X, map_units_inv,
    variableUnit_val, laurentToField_algebraMap]

private theorem invertField_involutive : Function.Involutive invertField := by
  have h : invertField.comp invertField = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := QTPolynomial)
    have hpoly : (invertField.comp invertField).comp (algebraMap QTPolynomial QTField) =
        (RingHom.id QTField).comp (algebraMap QTPolynomial QTField) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, RingHom.id_apply, invertField_C]
      · intro i
        simp only [RingHom.comp_apply, RingHom.id_apply, invertField_X, map_inv₀, inv_inv]
    exact RingHom.congr_fun hpoly
  intro x
  exact RingHom.congr_fun h x

/-- The field automorphism taking each of `q` and `t` to its inverse. -/
noncomputable def invertQTParameters : QTField ≃+* QTField :=
  RingEquiv.ofBijective invertField invertField_involutive.bijective

@[simp] theorem invertQTParameters_C (r : ℚ) :
    invertQTParameters (algebraMap QTPolynomial QTField (MvPolynomial.C r)) =
      algebraMap QTPolynomial QTField (MvPolynomial.C r) :=
  invertField_C r

@[simp] theorem invertQTParameters_q : invertQTParameters qParameter = qParameter⁻¹ :=
  invertField_X 0

@[simp] theorem invertQTParameters_t : invertQTParameters tParameter = tParameter⁻¹ :=
  invertField_X 1

end QtSelection
