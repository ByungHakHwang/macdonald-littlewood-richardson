import QtSelection.LR.Horn.Spectra.DiagramFlagTensorDecomposition
import QtSelection.LR.Horn.Spectra.FlagTripleSemiInvariant
import QtSelection.LR.Horn.SpectralHiveCaps

/-!
# Hermitian realization of positive integral LR boundaries

A positive coefficient supplies an actual output summand of the
two input flag representations. Its projection realizes the three
prescribed Hermitian spectra.
-/

noncomputable section

open scoped Matrix MonoidAlgebra
open QtSelection.LR

namespace QtSelection.LR.Horn

variable {n : ℕ}

private abbrev Frame (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
private abbrev MatAlgebra (n : ℕ) := ℂ[Frame n]

private theorem hermitianSpectra_of_flagSummand {D E F : YoungDiagram} (hD : D.colLen 0 ≤ n+1)
    (hE : E.colLen 0 ≤ n+1) (hF : F.colLen 0 ≤ n+1)
    (hTr : TraceCondition (diagramSpectrum (n := n+1) D) (diagramSpectrum (n := n+1) E)
      (diagramSpectrum (n := n+1) F))
    {m : ℕ} (label : Fin m → BoundedFlagShape (n+1) (D.card+E.card)) (j : Fin m)
    (hLabel : F = YoungDiagram.ofPartition (label j).val)
    (e : (Π₀ i, (boundedFlagRepresentation (label i)).asModule) ≃ₗ[MatAlgebra n]
      ((diagramFlagRepresentation D hD).tprod (diagramFlagRepresentation E hE)).asModule) :
    HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F) := by
  subst F
  let ρ := (diagramFlagRepresentation D hD).tprod (diagramFlagRepresentation E hE)
  let τ (i : Fin m) := boundedFlagRepresentation (label i)
  let p : ρ.asModule →ₗ[MatAlgebra n] (τ j).asModule :=
    (DFinsupp.lapply j).comp e.symm.toLinearMap
  let L := (τ j).asModuleEquiv.toLinearMap.comp ((p.restrictScalars ℂ).comp ρ.asModuleEquiv.symm.toLinearMap)
  have hSurj : Function.Surjective L := by
    intro w
    refine ⟨ρ.asModuleEquiv (e (DFinsupp.single j ((τ j).asModuleEquiv.symm w))), ?_⟩
    simp [L, p]
  have hL (G : Frame n) (z) : L (ρ G z) = τ j G (L z) := by
    change (τ j).asModuleEquiv (p (ρ.asModuleEquiv.symm (ρ G z))) =
      τ j G ((τ j).asModuleEquiv (p (ρ.asModuleEquiv.symm z)))
    rw [ρ.asModuleEquiv_symm_map_rho, map_smul, (τ j).asModuleEquiv_map_smul, (τ j).asAlgebraHom_of]
  exact hermitianSpectra_of_diagramFlagQuotient D E _ hD hE hF hTr L hSurj hL

/-- Positivity of the LR coefficient gives Hermitian matrices with
the integral boundary spectra. -/
theorem hermitianSpectra_of_positive_coefficient (D E F : YoungDiagram)
    (hD : D.colLen 0 ≤ n+1) (hE : E.colLen 0 ≤ n+1) (hF : F.colLen 0 ≤ n+1)
    (hCoeff : 0 < coefficient D E F) :
    HermitianSpectra (diagramSpectrum (n := n+1) D) (diagramSpectrum E) (diagramSpectrum F) := by
  have hCard (Y : YoungDiagram) (hY : Y.colLen 0 ≤ n+1) :
      (∑ i : Fin (n+1), Y.rowLen i) = Y.card := by
    rw [YoungDiagram.card_eq_sum_range_rowLen _ hY, Fin.sum_univ_eq_sum_range]
  have hDegree : F.card = D.card + E.card := by
    by_contra h
    exact hCoeff.ne' (coefficient_eq_zero_of_card_ne h)
  have hTr : TraceCondition (diagramSpectrum (n := n+1) D) (diagramSpectrum (n := n+1) E)
      (diagramSpectrum (n := n+1) F) := by
    have hNat : (∑ i : Fin (n+1), D.rowLen i) + (∑ i : Fin (n+1), E.rowLen i) =
        ∑ i : Fin (n+1), F.rowLen i := by
      simpa only [hCard D hD, hCard E hE, hCard F hF] using hDegree.symm
    unfold TraceCondition diagramSpectrum
    exact_mod_cast hNat
  let ν : BoundedFlagShape (n+1) (D.card+E.card) :=
    ⟨F.toPartition hDegree, by rwa [YoungDiagram.ofPartition_toPartition]⟩
  have hν : YoungDiagram.ofPartition ν.val = F := YoungDiagram.ofPartition_toPartition hDegree
  obtain ⟨m,label,⟨e⟩,hc⟩ := exists_diagramFlag_tensor_decomposition hD hE
  have hPos : 0 < Nat.card {i : Fin m // label i = ν} := by
    rwa [← hc ν,hν]
  obtain ⟨j⟩ := (Nat.card_pos_iff.mp hPos).1
  exact hermitianSpectra_of_flagSummand hD hE hF hTr label j.val
    ((congrArg (fun p : BoundedFlagShape (n+1) (D.card+E.card) ↦ YoungDiagram.ofPartition p.val) j.property).trans hν).symm
    e

/-- Integral LR boundaries have Hermitian realizations in every rank. -/
theorem integralHornRealization (n : ℕ) : IntegralHornRealization n := by
  cases n with
  | zero =>
    intro D E F _ _ _ _
    have h (Z : YoungDiagram) : diagramSpectrum (n := 0) Z = 0 :=
      funext fun i ↦ Fin.elim0 i
    rw [h D,h E,h F]
    exact hermitianSpectra_zero_right_iff.mpr ⟨antitone_const, rfl⟩
  | succ n =>
    exact hermitianSpectra_of_positive_coefficient

theorem twoBlockIntegralSpectralRealization (p q : ℕ) : TwoBlockIntegralSpectralRealization p q :=
  twoBlockIntegralSpectralRealization_of_integralHorn (integralHornRealization (p+q))

theorem twoBlockHiveToSpectral (p q : ℕ) : TwoBlockHiveToSpectral p q :=
  twoBlockHiveToSpectral_iff_integralSpectralRealization.mpr (twoBlockIntegralSpectralRealization p q)

end QtSelection.LR.Horn
