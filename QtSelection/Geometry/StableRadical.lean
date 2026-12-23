import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Radicals of derivation-stable ideals

The smoothness induction uses an infinitesimal action on ideals. When a
derivation preserves an ideal in a rational algebra, it also preserves the
radical, so it induces a derivation on the reduced vanishing locus.
-/

namespace QtSelection.Geometry

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Infinitesimal action of a derivation, `x + εy ↦ x + ε(y + D x)`. -/
def derivationAutomorphism (D : Derivation K A A) : DualNumber A ≃ₐ[K] DualNumber A where
  toFun v := ⟨v.fst, v.snd + D v.fst⟩
  invFun v := ⟨v.fst, v.snd - D v.fst⟩
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp
  map_add' u v := by
    apply TrivSqZeroExt.ext
    · rfl
    · change u.snd + v.snd + D (u.fst + v.fst) =
        (u.snd + D u.fst) + (v.snd + D v.fst)
      rw [map_add]
      abel
  map_mul' u v := by
    apply TrivSqZeroExt.ext
    · rfl
    · change u.fst * v.snd + u.snd * v.fst + D (u.fst * v.fst) =
        u.fst * (v.snd + D v.fst) + (u.snd + D u.fst) * v.fst
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      ring
  commutes' c := by
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    apply TrivSqZeroExt.ext
    · rfl
    · change 0 + D (algebraMap K A c) = 0
      simp [D.map_algebraMap]

@[simp] theorem derivationAutomorphism_fst (D : Derivation K A A) (v : DualNumber A) :
    (derivationAutomorphism D v).fst = v.fst :=
  rfl

@[simp] theorem derivationAutomorphism_snd (D : Derivation K A A) (v : DualNumber A) :
    (derivationAutomorphism D v).snd = v.snd + D v.fst :=
  rfl

@[simp] theorem derivationAutomorphism_eps (D : Derivation K A A) :
    derivationAutomorphism D (DualNumber.eps : DualNumber A) = DualNumber.eps := by
  apply TrivSqZeroExt.ext <;> simp

/-- Extension of the scalar map from `K` to `K[ε]`. -/
def dualScalarMap : DualNumber K →ₐ[K] DualNumber A :=
  DualNumber.lift ⟨(Algebra.ofId K (DualNumber A), DualNumber.eps),
    DualNumber.eps_mul_eps, fun _ => DualNumber.commute_eps_left _⟩

/-- The infinitesimal action fixes the dual numbers of the base ring. -/
theorem derivationAutomorphism_comp_dualScalarMap (D : Derivation K A A) :
    (derivationAutomorphism D).toAlgHom.comp (dualScalarMap (K := K) (A := A)) =
      dualScalarMap := by
  apply DualNumber.algHom_ext
  simp [dualScalarMap]

private def dualIdeal (I : Ideal A) : Ideal (DualNumber A) where
  carrier := {v | v.fst ∈ I ∧ v.snd ∈ I}
  zero_mem' := ⟨I.zero_mem, I.zero_mem⟩
  add_mem' {u v} hu hv := ⟨I.add_mem hu.1 hv.1, I.add_mem hu.2 hv.2⟩
  smul_mem' u _ hv := by
    change u.fst * _ ∈ I ∧ u.fst * _ + u.snd * _ ∈ I
    exact ⟨I.mul_mem_left _ hv.1, I.add_mem (I.mul_mem_left _ hv.2) (I.mul_mem_left _ hv.1)⟩

/-- An element of the extended ideal in the dual numbers has both coefficients in the ideal. -/
theorem mem_dualBaseChange_iff (I : Ideal A) (v : DualNumber A) :
    v ∈ I.map (algebraMap A (DualNumber A)) ↔ v.fst ∈ I ∧ v.snd ∈ I := by
  constructor
  · have hle : I.map (algebraMap A (DualNumber A)) ≤ dualIdeal I :=
      Ideal.map_le_iff_le_comap.mpr fun x hx => ⟨hx, I.zero_mem⟩
    exact fun hv => hle hv
  · rintro ⟨hfst, hsnd⟩
    let J := I.map (algebraMap A (DualNumber A))
    have hf : (TrivSqZeroExt.inl v.fst : DualNumber A) ∈ J :=
      Ideal.mem_map_of_mem (algebraMap A (DualNumber A)) hfst
    have hs : (TrivSqZeroExt.inl v.snd : DualNumber A) ∈ J :=
      Ideal.mem_map_of_mem (algebraMap A (DualNumber A)) hsnd
    rw [← v.inl_fst_add_inr_snd_eq]
    apply J.add_mem hf
    convert J.mul_mem_right (DualNumber.eps : DualNumber A) hs using 1
    apply TrivSqZeroExt.ext <;> simp

private theorem quotientDerivation_lift_condition (D : Derivation K A A) (I : Ideal A)
    (stable : ∀ ⦃x⦄, x ∈ I → D x ∈ I) (x : A) :
    Ideal.Quotient.mkₐ K I x = 0 → Ideal.Quotient.mkₐ K I (D x) = 0 := fun hx =>
  Ideal.Quotient.eq_zero_iff_mem.mpr (stable (Ideal.Quotient.eq_zero_iff_mem.mp hx))

/-- A derivation preserving an ideal descends to its quotient. -/
noncomputable def quotientDerivation (D : Derivation K A A) (I : Ideal A)
    (stable : ∀ ⦃x⦄, x ∈ I → D x ∈ I) : Derivation K (A ⧸ I) (A ⧸ I) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective K I)
    (d := D) (quotientDerivation_lift_condition D I stable)

@[simp] theorem quotientDerivation_mk (D : Derivation K A A) (I : Ideal A)
    (stable : ∀ ⦃x⦄, x ∈ I → D x ∈ I) (x : A) :
    quotientDerivation D I stable (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (D x) :=
  Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective K I)
    (quotientDerivation_lift_condition D I stable) x

/-- The commutator with a derivation on the module of maps from an ideal to its quotient.
The two Leibniz terms involving the scalar derivative cancel, giving an `A`-linear map. -/
noncomputable def derivationCommutator (D : Derivation K A A) (I : Ideal A)
    (stable : ∀ ⦃x⦄, x ∈ I → D x ∈ I) (φ : I →ₗ[A] A ⧸ I) : I →ₗ[A] A ⧸ I where
  toFun f := quotientDerivation D I stable (φ f) - φ ⟨D f, stable f.prop⟩
  map_add' f g := by
    change quotientDerivation D I stable (φ (f + g)) -
      φ ⟨D ((f : A) + g), _⟩ = _
    have hsum : (⟨D ((f : A) + g), stable (I.add_mem f.prop g.prop)⟩ : I) =
        ⟨D f, stable f.prop⟩ + ⟨D g, stable g.prop⟩ :=
      Subtype.ext (map_add D (f : A) (g : A))
    rw [hsum]
    simp only [map_add]
    abel
  map_smul' a f := by
    have hleibniz : (⟨D (a * f), stable (I.mul_mem_left a f.prop)⟩ : I) =
        a • ⟨D f, stable f.prop⟩ + D a • f := by
      apply Subtype.ext
      change D (a * f) = a * D f + D a * f
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (f : A)]
    have hquot : quotientDerivation D I stable (a • φ f) =
        a • quotientDerivation D I stable (φ f) + D a • φ f := by
      change quotientDerivation D I stable (Ideal.Quotient.mk I a * φ f) =
        Ideal.Quotient.mk I a * quotientDerivation D I stable (φ f) +
          Ideal.Quotient.mk I (D a) * φ f
      rw [(quotientDerivation D I stable).leibniz, smul_eq_mul, smul_eq_mul,
        quotientDerivation_mk, mul_comm (φ f)]
    change quotientDerivation D I stable (φ (a • f)) -
      φ ⟨D (a * f), _⟩ =
      a • (quotientDerivation D I stable (φ f) - φ ⟨D f, stable f.prop⟩)
    simp only [hleibniz, map_smul, hquot, map_add, smul_sub]
    abel

@[simp] theorem derivationCommutator_apply (D : Derivation K A A) (I : Ideal A)
    (stable : ∀ ⦃x⦄, x ∈ I → D x ∈ I) (φ : I →ₗ[A] A ⧸ I) (f : I) :
    derivationCommutator D I stable φ f =
      quotientDerivation D I stable (φ f) - φ ⟨D f, stable f.prop⟩ :=
  rfl

theorem derivationCommutator_apply_of_mul (D : Derivation K A A) (I : Ideal A)
    (stable : ∀ ⦃x⦄, x ∈ I → D x ∈ I) (φ : I →ₗ[A] A ⧸ I) (f : I) {c : A}
    (h : D f = c * f) :
    derivationCommutator D I stable φ f = quotientDerivation D I stable (φ f) - c • φ f := by
  rw [derivationCommutator_apply]
  have h' : (⟨D f, stable f.prop⟩ : I) = c • f := Subtype.ext h
  rw [h', map_smul]

end QtSelection.Geometry
