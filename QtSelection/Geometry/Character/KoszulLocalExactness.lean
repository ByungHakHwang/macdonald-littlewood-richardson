import QtSelection.Geometry.Character.KoszulBaseChange
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.LocalProperties.Exactness

/-!
# Koszul exactness detected at localizations
-/

open CategoryTheory

universe u

namespace QtSelection.Geometry.Koszul

variable {R ι : Type u} [CommRing R] [LinearOrder ι]

/-- Exactness in a positive degree of the bundle complex is ordinary
exactness of the two subset-basis differentials. -/
theorem complex_exactAt_succ_iff_gradeBoundary_exact (a : ι → R) (p : ℕ) :
    (complex a).ExactAt (p + 1) ↔
      Function.Exact (gradeBoundary a (p + 1)) (gradeBoundary a p) := by
  have hp : (ComplexShape.down ℕ).prev (p + 1) = (p + 1) + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hn : (ComplexShape.down ℕ).next (p + 1) = p :=
    (ComplexShape.down ℕ).next_eq' (by rfl)
  rw [(complex a).exactAt_iff' _ _ _ hp hn, ShortComplex.moduleCat_exact_iff_range_eq_ker,
    LinearMap.exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, complex, ChainComplex.of_d, ModuleCat.hom_ofHom]
  exact eq_comm

/-- Exactness of the actual subset-basis Koszul complex in positive degrees
can be checked after localizing at every maximal ideal. -/
theorem complex_exactAt_succ_of_localizations (a : ι → R) (p : ℕ)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      (complex (algebraMap R (Localization.AtPrime P) ∘ a)).ExactAt (p + 1)) :
    (complex a).ExactAt (p + 1) := by
  apply (complex_exactAt_succ_iff_gradeBoundary_exact a p).mpr
  let A (P : Ideal R) [P.IsMaximal] := Localization.AtPrime P
  let G (q : ℕ) (P : Ideal R) [P.IsMaximal] : Type u := grade (A P) ι q
  let c (q : ℕ) (P : Ideal R) [P.IsMaximal] : grade R ι q →ₗ[R] G q P :=
    gradeCoefficientMap (A P) q
  refine exact_of_isLocalized_maximal (G (p + 2)) (c (p + 2))
    (G (p + 1)) (c (p + 1)) (G p) (c p) (gradeBoundary a (p + 1)) (gradeBoundary a p) ?_
  intro P _
  change Function.Exact
    (IsLocalizedModule.map P.primeCompl (gradeCoefficientMap (A P) (p + 2))
      (gradeCoefficientMap (A P) (p + 1)) (gradeBoundary a (p + 1)))
    (IsLocalizedModule.map P.primeCompl (gradeCoefficientMap (A P) (p + 1))
      (gradeCoefficientMap (A P) p) (gradeBoundary a p))
  rw [localized_gradeBoundary, localized_gradeBoundary]
  exact (complex_exactAt_succ_iff_gradeBoundary_exact (algebraMap R (Localization.AtPrime P) ∘ a) p).mp (h P)

end QtSelection.Geometry.Koszul
