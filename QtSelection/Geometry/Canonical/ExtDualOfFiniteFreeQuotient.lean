import QtSelection.Geometry.Canonical.ExtOfFiniteFreeQuotient

/-!
# Basis-independent Ext duality for a finite free quotient module
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "B₀" => ModuleCat.of R B
local notation "E₀" => ModuleCat.of R E
set_option hygiene true

variable {R B W E : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup W] [Module R W] [Module B W] [IsScalarTower R B W] [SMulCommClass B R W]
  [AddCommGroup E] [Module R E] [Module B E] [IsScalarTower R B E] [SMulCommClass B R E]

private def extSpanHom : E →ₗ[R] (B₀ ⟶ E₀) where
  toFun x := ModuleCat.ofHom ((LinearMap.toSpanSingleton B E x).restrictScalars R)
  map_add' x y := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    exact smul_add b x y
  map_smul' r x := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    exact smul_comm b r x

variable {L : ModuleCat.{u} R} {d : ℕ}

/-- Evaluate an Ext class on a vector by precomposing with the
corresponding map from the quotient algebra. This comparison is linear
over the quotient, independently of a basis of its module. -/
def extAlongQuotientSpan (hB : Function.Surjective (algebraMap R B))
    (e : Ext B₀ L d ≃ₗ[R] W) : Ext E₀ L d →ₗ[R] (E →ₗ[B] W) where
  toFun (ξ : Ext E₀ L d) :=
    { toFun := fun x ↦ e ((Ext.mk₀ (extSpanHom x)).comp ξ (zero_add d))
      map_add' := fun x y ↦ by
        simp only [map_add, Ext.mk₀_add, Ext.add_comp]
      map_smul' := fun b x ↦ by
        obtain ⟨r, rfl⟩ := hB b
        change e ((Ext.mk₀ (extSpanHom ((algebraMap R B r) • x))).comp ξ (zero_add d)) =
          (algebraMap R B r) • e ((Ext.mk₀ (extSpanHom x)).comp ξ (zero_add d))
        rw [algebraMap_smul, algebraMap_smul, map_smul, Ext.mk₀_smul, Ext.smul_comp, map_smul] }
  map_add' (ξ η : Ext E₀ L d) := by
    apply LinearMap.ext
    intro x
    change e ((Ext.mk₀ (extSpanHom x)).comp (ξ + η) (zero_add d)) =
      e ((Ext.mk₀ (extSpanHom x)).comp ξ (zero_add d)) +
      e ((Ext.mk₀ (extSpanHom x)).comp η (zero_add d))
    rw [Ext.comp_add, map_add]
  map_smul' (r : R) (ξ : Ext E₀ L d) := by
    apply LinearMap.ext
    intro x
    change e ((Ext.mk₀ (extSpanHom x)).comp (r • ξ) (zero_add d)) =
      r • e ((Ext.mk₀ (extSpanHom x)).comp ξ (zero_add d))
    rw [Ext.comp_smul, map_smul]

/-- If the first argument is finite free over the quotient, evaluation
along quotient spans is an equivalence. The basis verifies bijectivity. -/
def extDualOfFiniteFreeQuotient (hB : Function.Surjective (algebraMap R B))
    (e : Ext B₀ L d ≃ₗ[R] W) {ι : Type u} [Fintype ι] (b : Module.Basis ι B E) :
    Ext E₀ L d ≃ₗ[R] (E →ₗ[B] W) := by
  let f : Ext E₀ L d →ₗ[R] (E →ₗ[B] W) := extAlongQuotientSpan hB e
  let c : (E →ₗ[B] W) ≃ₗ[R] (ι → W) := (b.constr (M' := W) R).symm
  have hf : ⇑c ∘ ⇑f =
      fun ξ i ↦ e (extOfFiniteFreeAlgebraLinearEquiv b L d ξ i) := by
    funext ξ i
    simp only [Function.comp_apply, c, Module.Basis.constr_symm_apply,
      extOfFiniteFreeAlgebraLinearEquiv_apply]
    rfl
  have h : Function.Bijective (⇑c ∘ ⇑f) := by
    rw [hf]
    exact (Equiv.piCongrRight (fun _ : ι ↦ e.toEquiv)).bijective.comp
      (extOfFiniteFreeAlgebraLinearEquiv b L d).bijective
  exact LinearEquiv.ofBijective f ⟨fun x y hxy ↦ h.injective (congrArg c hxy), fun y ↦ by
    obtain ⟨x, hx⟩ := h.surjective (c y)
    exact ⟨x, c.injective hx⟩⟩

@[simp]
theorem extDualOfFiniteFreeQuotient_apply (hB : Function.Surjective (algebraMap R B))
    (e : Ext B₀ L d ≃ₗ[R] W) {ι : Type u} [Fintype ι] (b : Module.Basis ι B E)
    (ξ : Ext E₀ L d) (x : E) :
    extDualOfFiniteFreeQuotient (W := W) (E := E) (L := L) (d := d) hB e b ξ x =
      e ((Ext.mk₀ (ModuleCat.ofHom ((LinearMap.toSpanSingleton B E x).restrictScalars R))).comp
        ξ (zero_add d)) := rfl

/-- In particular changing the free basis does not change the dual comparison. -/
theorem extDualOfFiniteFreeQuotient_basis_independent (hB : Function.Surjective (algebraMap R B))
    (e : Ext B₀ L d ≃ₗ[R] W) {ι κ : Type u} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι B E) (c : Module.Basis κ B E) :
    extDualOfFiniteFreeQuotient (W := W) (E := E) (L := L) (d := d) hB e b =
      extDualOfFiniteFreeQuotient (W := W) (E := E) (L := L) (d := d) hB e c := by
  ext ξ x
  rfl

/-- Actual precomposition in the first argument becomes precomposition
of the quotient-linear functionals. -/
theorem extAlongQuotientSpan_precomp (hB : Function.Surjective (algebraMap R B))
    (e : Ext B₀ L d ≃ₗ[R] W) {D : Type u} [AddCommGroup D] [Module R D] [Module B D]
    [IsScalarTower R B D] [SMulCommClass B R D] (a : D →ₗ[B] E) (ξ : Ext E₀ L d) :
    extAlongQuotientSpan (W := W) (E := D) (L := L) (d := d) hB e
        ((Ext.mk₀ (ModuleCat.ofHom (a.restrictScalars R))).comp ξ (zero_add d)) =
      (extAlongQuotientSpan (W := W) (E := E) (L := L) (d := d) hB e ξ).comp a := by
  ext x
  change e ((Ext.mk₀ (extSpanHom x)).comp
      ((Ext.mk₀ (ModuleCat.ofHom (a.restrictScalars R))).comp ξ _) _) =
    e ((Ext.mk₀ (extSpanHom (a x))).comp ξ _)
  rw [Ext.mk₀_comp_mk₀_assoc]
  congr 3
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  exact a.map_smul b x

end QtSelection.Geometry.Canonical
