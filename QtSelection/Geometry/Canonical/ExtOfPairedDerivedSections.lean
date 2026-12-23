import QtSelection.Geometry.Canonical.ExtOfPairedCechTotalsNaturality
import QtSelection.Geometry.Canonical.AffineCoinductionExtDegreeZero

/-!
# Ext via paired resolutions on a finite affine-intersection cover

When an acyclic global section module is represented by a bounded sheaf
complex and its paired dual complex has concentrated sheaf cohomology,
the Ext groups are the derived global sections of the dual cohomology
sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CochainComplex HomologicalComplex Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Canonical

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  (U : X.OrderedAffineCover)
  (hInter : ∀ p (x : IncreasingCech.Index U.ι p), IsAffineOpen (inter U.U x.val))

local notation "T" => orderedSchemeCechTotal f U.U
local notation "Γ" => schemeLinearSections f ⊤

/-- Vanishing of the positive base-linear derived global sections. -/
def HasAcyclicLinearGlobalSections (M : X.Modules) : Prop :=
  ∀ k : ℕ, 0 < k → IsZero (((Γ).rightDerived k).obj M)

include hInter in
/-- A complex with only degree-zero sheaf homology and acyclic global
sections has total Čech cohomology concentrated in degree zero. -/
theorem orderedSchemeCechTotal_isZero_of_acyclicGlobalSections
    (K : CochainComplex X.Modules ℤ)
    (hTerm : ∀ p, (K.X p).IsQuasicoherent) (hH : (K.homology 0).IsQuasicoherent)
    (h0 : ∀ p, p ≠ 0 → IsZero (K.homology p))
    (hA : HasAcyclicLinearGlobalSections f (K.homology 0))
    (i : ℤ) (hi : i ≠ 0) : IsZero ((T K).homology i) := by
  by_cases hneg : i < 0
  · let Z := (orderedSchemeCechIntFunctor f U.U).obj (K.homology 0)
    have hz : IsZero (Z.homology (i - 0)) := ExactAt.isZero_homology (ExactAt.of_isZero
      (orderedSchemeCechInt_isZero_neg f U.U (K.homology 0) (i - 0) (by omega)))
    exact hz.of_iso (orderedSchemeCechTotalHomologyIsoOfConcentrated f U.U hInter K 0 i hTerm hH h0)
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hneg)
    have h := orderedSchemeCechTotalLinearDerivedIsoOfConcentrated f U hInter K 0 j hTerm hH h0
    exact (hA j (by omega)).of_iso (by simpa only [add_zero] using h)

def orderedSchemeCechTotalGlobalSectionsIsoOfConcentratedAt
    (K : CochainComplex X.Modules ℤ) (p n : ℤ)
    (hTerm : ∀ i, (K.X i).IsQuasicoherent) (hHp : (K.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) (hn : n = p) :
    (T K).homology n ≅ (Γ).obj (K.homology p) := by
  subst n
  exact orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f U hInter K p hTerm hHp hK

section Paired

variable (K L : CochainComplex X.Modules ℤ) (a b c d q : ℤ)
  [K.IsStrictlyGE a] [K.IsStrictlyLE b] [L.IsStrictlyGE c] [L.IsStrictlyLE d]
  (hCol : ∀ p r, r ≠ q → IsZero (((orderedSchemeCechBicomplex f U.U K).X p).homology r))
  (hCol' : ∀ p r, r ≠ 0 → IsZero (((orderedSchemeCechBicomplex f U.U L).X p).homology r))
  (hProj : ∀ p, Projective ((bicomplexColumnCohomology (orderedSchemeCechBicomplex f U.U K) q).X p))
  (e : bicomplexColumnCohomology (orderedSchemeCechBicomplex f U.U L) 0 ≅
    cochainLinearDual (bicomplexColumnCohomology (orderedSchemeCechBicomplex f U.U K) q))
  (hTerm : ∀ p, (K.X p).IsQuasicoherent) (hTerm' : ∀ p, (L.X p).IsQuasicoherent)
  (hH : (K.homology 0).IsQuasicoherent) (hH' : (L.homology q).IsQuasicoherent)
  (h0 : ∀ p, p ≠ 0 → IsZero (K.homology p))
  (h0' : ∀ p, p ≠ q → IsZero (L.homology p))
  (A : ModuleCat.{u} R) (hA : (schemeLinearSections f ⊤).obj (K.homology 0) ≅ A)
  (hAcyc : HasAcyclicLinearGlobalSections f (K.homology 0))

include hInter in
private def pairedExtBase (n : ℕ) : Ext A (ModuleCat.of R R) n ≃ₗ[R] (T L).homology ((n : ℤ) + q) :=
  @extLinearEquivOfPairedCechTotals R _ X f U.ι U.instLinearOrder U.U
    K L a b c d q _ _ _ _ hCol hCol' hProj e A
    ((orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f U hInter K 0 hTerm hH h0).trans hA)
    (orderedSchemeCechTotal_isZero_of_acyclicGlobalSections f U hInter K hTerm hH h0 hAcyc) n

include hInter in
/-- Ext of the acyclic module of global sections is computed by the
base-linear derived sections of the paired cohomology sheaf. -/
def extLinearEquivOfPairedDerivedSections (n : ℕ) :
    Ext A (ModuleCat.of R R) n ≃ₗ[R] ((Γ).rightDerived n).obj (L.homology q) :=
  (pairedExtBase f U hInter K L a b c d q hCol hCol' hProj e hTerm hH h0 A hA hAcyc n).trans
    (orderedSchemeCechTotalLinearDerivedIsoOfConcentrated f U hInter L q n hTerm' hH' h0').toLinearEquiv

include hInter in
/-- In degree zero the Ext pairing takes values in ordinary global sections. -/
def extZeroLinearEquivOfPairedGlobalSections :
    Ext A (ModuleCat.of R R) 0 ≃ₗ[R] (Γ).obj (L.homology q) :=
  (pairedExtBase f U hInter K L a b c d q hCol hCol' hProj e hTerm hH h0 A hA hAcyc 0).trans
    (orderedSchemeCechTotalGlobalSectionsIsoOfConcentratedAt f U hInter L q ((0 : ℤ) + q)
      hTerm' hH' h0' (zero_add q)).toLinearEquiv

end Paired
end QtSelection.Geometry.Canonical
