import QtSelection.LR.Horn.Spectra.HomogeneousRepresentationCoefficients
import QtSelection.LR.Horn.Spectra.SimpleRepresentationDensity
import Mathlib.RepresentationTheory.Intertwining

/-!
# Independent matrix coefficient copies of a simple representation

For a complex simple module each dual basis vector gives a right
equivariant coefficient copy in the degree polynomial representation.
The sum is injective by the full endomorphism algebra theorem.
-/

noncomputable section

open Module
open scoped Matrix MonoidAlgebra

namespace QtSelection.LR.Horn

variable {m V α : Type*} [Fintype m] [DecidableEq m] [AddCommGroup V] [Module ℂ V]

private abbrev Mat (m : Type*) := Matrix m m ℂ
private abbrev PolyRep (m : Type*) [Fintype m] [DecidableEq m] (d : ℕ) :=
  rightHomogeneousMatrixPolynomialRepresentation (m := m) d

/-- A fixed-functional polynomial coefficient as a monoid-algebra map. -/
def representationCoefficientAsModuleMap {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (f : Module.Dual ℂ V) :
    ρ.asModule →ₗ[ℂ[Mat m]] (PolyRep m d).asModule :=
  Representation.IntertwiningMap.equivLinearMapAsModule ρ (PolyRep m d)
    { toLinearMap := representationCoefficientLinearMap h f
      isIntertwining' := fun B ↦ LinearMap.ext fun v ↦ representationCoefficientLinearMap_intertwines h f B v }

variable [Fintype α] [DecidableEq α]

/-- The right-equivariant sum of all fixed dual-basis coefficient copies. -/
def simpleCoefficientCopies {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (b : Basis α ℂ V) :
    (Π₀ _ : α, ρ.asModule) →ₗ[ℂ[Mat m]] (PolyRep m d).asModule :=
  DFinsupp.lsum ℂ (fun i ↦ representationCoefficientAsModuleMap h (b.coord i))

private theorem eval_simpleCoefficientCopies {ρ : Representation ℂ (Mat m) V} {d : ℕ}
    (h : HasHomogeneousMatrixCoefficients ρ d) (b : Basis α ℂ V) (u : Π₀ _ : α, ρ.asModule) (G : Mat m) :
    matrixPolynomialEval G (((PolyRep m d).asModuleEquiv (simpleCoefficientCopies h b u)).val) =
      ∑ i : α, b.coord i (ρ G (ρ.asModuleEquiv (u i))) := by
  classical
  refine DFinsupp.induction (p := fun u ↦
    matrixPolynomialEval G (((PolyRep m d).asModuleEquiv (simpleCoefficientCopies h b u)).val) =
      ∑ i : α, b.coord i (ρ G (ρ.asModuleEquiv (u i)))) u ?_ ?_
  · simp
  · intro i v w _ _ hW
    rw [map_add, map_add]
    change matrixPolynomialEval G (((PolyRep m d).asModuleEquiv (simpleCoefficientCopies h b (DFinsupp.single i v))).val +
      ((PolyRep m d).asModuleEquiv (simpleCoefficientCopies h b w)).val) = _
    rw [show matrixPolynomialEval G (_ + _) = matrixPolynomialEval G _ + matrixPolynomialEval G _ from
      map_add (MvPolynomial.eval (fun z : m × m ↦ G z.1 z.2)) _ _, hW]
    have hOne : matrixPolynomialEval G
        (((PolyRep m d).asModuleEquiv (simpleCoefficientCopies h b (DFinsupp.single i v))).val) =
        b.coord i (ρ G (ρ.asModuleEquiv v)) := by
      rw [simpleCoefficientCopies, DFinsupp.lsum_single]
      exact matrixPolynomialEval_representationCoefficientPolynomial h (b.coord i) (ρ.asModuleEquiv v) G
    rw [hOne]
    simp only [DFinsupp.add_apply, map_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [DFinsupp.single_eq_of_ne hji, map_zero, map_zero, map_zero]
    · simp

/-- The copies of a simple representation indexed by a dual basis
form an independent family of polynomial matrix coefficients. -/
theorem simpleCoefficientCopies_injective [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (Mat m) V} {d : ℕ} (h : HasHomogeneousMatrixCoefficients ρ d)
    (hSimple : IsSimpleModule ℂ[Mat m] ρ.asModule) (b : Basis α ℂ V) :
    Function.Injective (simpleCoefficientCopies h b) := by
  classical
  let T := simpleCoefficientCopies h b
  have hKer : ∀ u, T u = 0 → u = 0 := by
    intro u hu
    change simpleCoefficientCopies h b u = 0 at hu
    let L : (V →ₗ[ℂ] V) →ₗ[ℂ] ℂ :=
      { toFun := fun T ↦ ∑ i : α, b.coord i (T (ρ.asModuleEquiv (u i)))
        map_add' := by intro T S; simp [Finset.sum_add_distrib]
        map_smul' := by intro c T; simp [Finset.mul_sum, smul_eq_mul] }
    have hAct (G : Mat m) : L (ρ G) = 0 := by
      have hEval := eval_simpleCoefficientCopies h b u G
      rw [hu, map_zero, Submodule.coe_zero] at hEval
      change 0 = _ at hEval
      exact hEval.symm
    have hAlgebra (a : ℂ[Mat m]) : L (ρ.asAlgebraHom a) = 0 := by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha,hb]
      | single G c => simp [Representation.asAlgebraHom_single,hAct]
    have hAll (T : V →ₗ[ℂ] V) : L T = 0 := by
      obtain ⟨a,rfl⟩ := representation_asAlgebraHom_surjective_of_simple ρ hSimple T
      exact hAlgebra a
    apply DFinsupp.ext
    intro i
    apply ρ.asModuleEquiv.injective
    apply b.repr.injective
    ext j
    have hRankOne := hAll ((b.coord j).smulRight (b i))
    change (∑ k : α, b.coord k ((b.coord j (ρ.asModuleEquiv (u k))) • b i)) = 0 at hRankOne
    rw [Finset.sum_eq_single i] at hRankOne
    · simpa using hRankOne
    · intro k _ hki
      have hZero : b.coord k (b i) = 0 := by
        rw [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hki]
      rw [map_smul, hZero, smul_zero]
    · simp
  intro u v huv
  apply sub_eq_zero.mp
  exact hKer (u-v) (by rw [map_sub, huv, sub_self])

end QtSelection.LR.Horn
