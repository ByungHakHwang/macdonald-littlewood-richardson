import QtSelection.Geometry.Canonical.SchemeModuleStalkRegularExt

/-!
# Cohomology concentration from the native stalk comparison
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CochainComplex

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}}

/-- Ext from a zero module vanishes, including in degree zero. -/
theorem ext_subsingleton_of_isZero_left {R : Type u} [CommRing R]
    {A : ModuleCat.{u} R} (hA : IsZero A) (N : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Ext A N n) := by
  refine subsingleton_of_forall_eq 0 (fun α ↦ ?_)
  have h := Ext.mk₀_id_comp α
  rw [(IsZero.iff_id_eq_zero A).mp hA, Ext.mk₀_zero, Ext.zero_comp] at h
  exact h.symm

/-- The reflected dual cohomology vanishes at any point where the
augmentation has zero stalk. -/
theorem schemeModuleStalkExt_isZero_of_isZero
    (x : X) (K : CochainComplex X.Modules ℤ) (A N : X.Modules) (d : ℤ)
    (π : K ⟶ (CochainComplex.singleFunctor X.Modules 0).obj A) [QuasiIso π]
    [CochainComplex.IsStrictlyLE (((schemeModuleStalkFunctor X x).mapHomologicalComplex (.up ℤ)).obj K) d]
    [∀ i : ℤ, Projective (schemeModuleStalk (K.X i) x)]
    (v : schemeModuleStalk N x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hEval : ∀ i : ℤ, Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x))
    (hA : IsZero (schemeModuleStalk A x)) (n : ℕ) :
    IsZero (schemeModuleStalk ((schemeModuleReflectedInternalHom K N).homology n) x) := by
  let _ := ext_subsingleton_of_isZero_left hA (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) n
  let _ := (schemeModuleStalkExtEquiv x K A N d π v hEval n).symm.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- The sheaf dual complex is cohomologically concentrated in degree
`q` when the off-degree Ext modules vanish at every point of the
augmentation support. For regular immersions the local input follows
from the regular-sequence Koszul comparison. -/
theorem schemeModuleReflectedInternalHom_concentrated
    (K : CochainComplex X.Modules ℤ) [K.IsStrictlyLE 0] (A N : X.Modules)
    (π : K ⟶ (CochainComplex.singleFunctor X.Modules 0).obj A) [QuasiIso π]
    (hProj : ∀ (x : X) (i : ℤ), Projective (schemeModuleStalk (K.X i) x))
    (v : ∀ x : X, schemeModuleStalk N x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x)
    (hEval : ∀ (x : X) (i : ℤ), Function.Bijective (schemeModuleInternalHomStalkEval (K.X i) N x))
    (q : ℕ)
    (hExt : ∀ (x : X) (n : ℕ), n ≠ q → ¬ IsZero (schemeModuleStalk A x) →
      Subsingleton (Ext (schemeModuleStalk A x)
        (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) n)) :
    (schemeModuleReflectedInternalHom K N).IsGE q ∧ (schemeModuleReflectedInternalHom K N).IsLE q := by
  let D := schemeModuleReflectedInternalHom K N
  let _ : D.IsStrictlyGE 0 := by
    simpa only [neg_zero] using schemeModuleReflectedInternalHom_isStrictlyGE K N 0
  have hVan (i : ℤ) (hi : i ≠ (q : ℤ)) : IsZero (D.homology i) := by
    by_cases hNat : 0 ≤ i
    · let n := i.toNat
      have hn : (n : ℤ) = i := Int.toNat_of_nonneg hNat
      have hnq : n ≠ q := fun h ↦ hi (hn.symm.trans (congrArg (fun m : ℕ ↦ (m : ℤ)) h))
      rw [← hn]
      apply schemeModuleIsZero_of_stalk_isZero
      intro x
      let F := schemeModuleStalkFunctor X x
      let Kₓ : CochainComplex (ModuleCat.{u} (X.presheaf.stalk x)) ℤ :=
        (F.mapHomologicalComplex (.up ℤ)).obj K
      let _ : Kₓ.IsStrictlyLE 0 := (isStrictlyLE_iff Kₓ 0).mpr fun j hj ↦
        F.map_isZero (K.isZero_of_isStrictlyLE 0 j hj)
      let _ (j : ℤ) : Projective (schemeModuleStalk (K.X j) x) := hProj x j
      by_cases hA : IsZero (schemeModuleStalk A x)
      · exact schemeModuleStalkExt_isZero_of_isZero x K A N 0 π (v x) (hEval x) hA n
      · let _ := hExt x n hnq hA
        let _ := (schemeModuleStalkExtEquiv x K A N 0 π (v x) (hEval x) n).symm.injective.subsingleton
        exact ModuleCat.isZero_of_subsingleton _
    · exact D.isZero_of_isGE 0 i (lt_of_not_ge hNat)
  exact ⟨(isGE_iff D q).mpr fun i hi ↦
    (D.exactAt_iff_isZero_homology i).mpr (hVan i (ne_of_lt hi)),
    (isLE_iff D q).mpr fun i hi ↦
      (D.exactAt_iff_isZero_homology i).mpr (hVan i (ne_of_gt hi))⟩

end QtSelection.Geometry.Canonical
