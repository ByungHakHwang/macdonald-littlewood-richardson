import QtSelection.Geometry.Canonical.KaehlerTransitivity

/-!
# A basis in cotangent transitivity
-/

noncomputable section

open KaehlerDifferential Module

namespace QtSelection.Geometry.Canonical

variable (K R A : Type*) [CommRing K] [CommRing R] [CommRing A]
  [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A] [Algebra.FormallySmooth R A]
  {d e : ℕ} (b : Basis (Fin d) R Ω[R⁄K]) (c : Basis (Fin e) A Ω[A⁄R])
  (w : Fin e → Ω[A⁄K]) (hw : ∀ j : Fin e, KaehlerDifferential.map K R A A (w j) = c j)

open scoped TensorProduct in
/-- The base vectors followed by lifts of a relative basis form a basis
of the absolute differential module. -/
def kaehlerTransitivityBasis : Basis (Fin (d + e)) A Ω[A⁄K] :=
  (((b.baseChange A).prod c).reindex finSumFinEquiv).map
    (kaehlerTransitivitySplit K R A c w hw).symm

open scoped TensorProduct in
theorem kaehlerTransitivityBasis_eq_append :
    ⇑(kaehlerTransitivityBasis K R A b c w hw) =
      Fin.append (fun j => KaehlerDifferential.map K K R A (b j)) w := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [kaehlerTransitivityBasis, Basis.map_apply, Basis.reindex_apply,
      finSumFinEquiv_symm_apply_castAdd, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply,
      Fin.append_left, kaehlerTransitivitySplit_symm_inl, Basis.baseChange_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul]
  · simp only [kaehlerTransitivityBasis, Basis.map_apply, Basis.reindex_apply,
      finSumFinEquiv_symm_apply_natAdd, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply,
      Fin.append_right, kaehlerTransitivitySplit_symm_inr]

end QtSelection.Geometry.Canonical
