import QtSelection.Geometry.Canonical.ExtOfPairedDerivedSections

/-!
# Naturality of degree-zero Ext by paired derived sections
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

local notation "B" => orderedSchemeCechBicomplex f U.U
local notation "T" => orderedSchemeCechTotal f U.U
local notation "Γ" => schemeLinearSections f ⊤
local notation "Q" => fun M q => bicomplexColumnCohomology (B M) q

private theorem totalGlobalSectionsIsoAt_naturality
    {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L) (p n : ℤ)
    (hK : ∀ i, (K.X i).IsQuasicoherent) (hL : ∀ i, (L.X i).IsQuasicoherent)
    (hKp : (K.homology p).IsQuasicoherent) (hLp : (L.homology p).IsQuasicoherent)
    (hK0 : ∀ i, i ≠ p → IsZero (K.homology i)) (hL0 : ∀ i, i ≠ p → IsZero (L.homology i))
    (hn : n = p) :
    homologyMap (orderedSchemeCechTotalMap f U.U φ) n ≫
        (orderedSchemeCechTotalGlobalSectionsIsoOfConcentratedAt f U hInter L p n hL hLp hL0 hn).hom =
      (orderedSchemeCechTotalGlobalSectionsIsoOfConcentratedAt f U hInter K p n hK hKp hK0 hn).hom ≫
        (Γ).map (homologyMap φ p) := by
  subst n
  exact orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated_naturality f U hInter φ p hK hL hKp hLp hK0 hL0

private abbrev pairedSectionRowMap {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (q : ℤ) :
    (Q K q) ⟶ (Q L q) :=
  bicomplexColumnCohomologyMap (orderedSchemeCechBicomplexMap f U.U g) q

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

/-- An endomorphism of a paired resolution gives the action by precomposition
on degree-zero Ext and the dual action on ordinary global sections. -/
theorem extZeroLinearEquivOfPairedGlobalSections_precomp
    (φ : K ⟶ K) (ψ : L ⟶ L) (g : A ⟶ A)
    (hg : (Γ).map (homologyMap φ 0) ≫ hA.hom = hA.hom ≫ g)
    (he : @Eq ((Q L 0) ⟶ cochainLinearDual (Q K q)) (pairedSectionRowMap f U ψ 0 ≫ e.hom)
      (e.hom ≫ cochainLinearDualMap (R := R) (K := Q K q) (L := Q K q) (pairedSectionRowMap f U φ q)))
    (x : Ext A (ModuleCat.of R R) 0) :
    extZeroLinearEquivOfPairedGlobalSections f U hInter K L a b c d q
        hCol hCol' hProj e hTerm hTerm' hH hH' h0 h0' A hA hAcyc
        ((Ext.mk₀ g).comp x (by omega)) =
      (Γ).map (homologyMap ψ q)
        (extZeroLinearEquivOfPairedGlobalSections f U hInter K L a b c d q
          hCol hCol' hProj e hTerm hTerm' hH hH' h0 h0' A hA hAcyc x) := by
  let eK := orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated f U hInter K 0 hTerm hH h0
  let hK (i : ℤ) (hi : i ≠ 0) : IsZero ((T K).homology i) :=
    orderedSchemeCechTotal_isZero_of_acyclicGlobalSections (f := f) (U := U) (hInter := hInter)
      (K := K) (hTerm := hTerm) (hH := hH) (h0 := h0) (hA := hAcyc) i hi
  let eL := orderedSchemeCechTotalGlobalSectionsIsoOfConcentratedAt f U hInter L q ((0 : ℤ) + q) hTerm' hH' h0' (zero_add q)
  have hA' : homologyMap (orderedSchemeCechTotalMap f U.U φ) 0 ≫ (eK ≪≫ hA).hom =
      (eK ≪≫ hA).hom ≫ g := by
    simp only [eK, Iso.trans_hom, Category.assoc]
    rw [orderedSchemeCechTotalGlobalSectionsIsoOfConcentrated_naturality_assoc, hg]
  have h := extLinearEquivOfPairedCechTotals_precomp f U.U K K L L a b a b c d c d q
    hCol hCol hCol' hCol' hProj hProj e e A A (eK ≪≫ hA) (eK ≪≫ hA) hK hK φ ψ g hA' he 0 x
  let E := extLinearEquivOfPairedCechTotals f U.U K L a b c d q hCol hCol' hProj e A (eK ≪≫ hA) hK 0
  have hL := totalGlobalSectionsIsoAt_naturality f U hInter ψ q ((0 : ℤ) + q)
    hTerm' hTerm' hH' hH' h0' h0' (zero_add q)
  change eL.hom (E ((Ext.mk₀ g).comp x (by omega))) =
    (eL.hom ≫ (Γ).map (homologyMap ψ q)) (E x)
  rw [h]
  exact congrArg (fun v => v (E x)) hL

end Paired

end QtSelection.Geometry.Canonical
