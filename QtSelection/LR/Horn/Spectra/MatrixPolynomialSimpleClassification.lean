import QtSelection.LR.Horn.Spectra.DiagramFlagRepresentation
import QtSelection.LR.Horn.Spectra.MatrixPolynomialCauchyDimension
import QtSelection.LR.Horn.Spectra.RepresentationDirectSumTrace
import QtSelection.LR.Horn.Spectra.SimpleModuleCopiesRange
import QtSelection.LR.Horn.Spectra.SimpleModuleDimensionDecomposition
import QtSelection.LR.Horn.Spectra.SimpleCoefficientCopies

/-!
# Simple homogeneous polynomial representations of the matrix monoid

The coefficient spaces of the bounded flag modules form independent
isotypic pieces. The degree term of the Cauchy identity exhausts the
right polynomial module by their dimensions. Every simple homogeneous
polynomial representation embeds in that module by a nonzero coefficient.
-/

noncomputable section

open scoped Matrix MonoidAlgebra
open TauCeti

namespace QtSelection.LR.Horn

variable {n d : ℕ}

private abbrev BoundedShape (n d : ℕ) :=
  {μ : d.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ n}

private abbrev A (n : ℕ) := ℂ[Matrix (Fin n) (Fin n) ℂ]

private abbrev shapeRepresentation (μ : BoundedShape n d) :=
  diagramFlagRepresentation (YoungDiagram.ofPartition μ.val) μ.property

private abbrev rightPolynomialModule (n d : ℕ) :=
  (rightHomogeneousMatrixPolynomialRepresentation (m := Fin n) d).asModule

local instance {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix (Fin n) (Fin n) ℂ) V) (S : Submodule (A n) ρ.asModule) : AddCommGroup S :=
  Submodule.addCommGroup (R := A n) (M := ρ.asModule) S

private theorem finite_rightPolynomialModule (n d : ℕ) : Module.Finite ℂ (rightPolynomialModule n d) := by
  have h : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin n × Fin n) ℂ d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  exact Module.Finite.equiv (rightHomogeneousMatrixPolynomialRepresentation (m := Fin n) d).asModuleEquiv.symm

private theorem shapeRepresentation_nonisomorphic :
    Pairwise fun μ ν : BoundedShape n d ↦
      ¬Nonempty ((shapeRepresentation μ).asModule ≃ₗ[A n] (shapeRepresentation ν).asModule) := by
  classical
  intro μ ν hne ⟨e⟩
  have hPoly : diagramSchurPoly n ℂ (YoungDiagram.ofPartition μ.val) =
      diagramSchurPoly n ℂ (YoungDiagram.ofPartition ν.val) := by
    apply MvPolynomial.funext
    intro u
    simpa only [shapeRepresentation, trace_diagramFlagRepresentation_diagonal] using
      trace_eq_of_asModule_linearEquiv (shapeRepresentation μ) (shapeRepresentation ν) e (Matrix.diagonal u)
  let idx (η : BoundedShape n d) : {p : d.Partition // p.parts.card ≤ Fintype.card (Fin n)} :=
    ⟨η.val, by simpa only [Fintype.card_fin, YoungDiagram.colLen_zero_ofPartition] using η.property⟩
  have hBasis : schurPolyBasis (Fin n) ℂ d (idx μ) = schurPolyBasis (Fin n) ℂ d (idx ν) := by
    apply Subtype.ext
    simpa only [coe_schurPolyBasis, idx, schurPoly_eq_rename, rename_diagramSchurPoly] using hPoly
  exact hne (Subtype.ext (congrArg (fun p ↦ p.val : _ → d.Partition)
    ((schurPolyBasis (Fin n) ℂ d).injective hBasis)))

private theorem shapeRepresentation_degree (μ : BoundedShape n d) :
    HasHomogeneousMatrixCoefficients (shapeRepresentation μ) d := by
  simpa only [YoungDiagram.card_ofPartition] using
    hasHomogeneousMatrixCoefficients_diagramFlagRepresentation (YoungDiagram.ofPartition μ.val) μ.property

private abbrev ShapeCopyIndex (μ : BoundedShape n d) :=
  Fin (Module.finrank ℂ (diagramFlagSpace (YoungDiagram.ofPartition μ.val) μ.property))

private def shapeCoefficientMap (μ : BoundedShape n d) :
    (Π₀ _ : ShapeCopyIndex μ, (shapeRepresentation μ).asModule) →ₗ[A n] rightPolynomialModule n d :=
  simpleCoefficientCopies (shapeRepresentation_degree μ) (Module.finBasis ℂ _)

private theorem shapeCoefficientMap_injective (μ : BoundedShape n d) : Function.Injective (shapeCoefficientMap μ) :=
  simpleCoefficientCopies_injective (shapeRepresentation_degree μ)
    (isSimpleModule_diagramFlagRepresentation (YoungDiagram.ofPartition μ.val) μ.property) (Module.finBasis ℂ _)

private abbrev shapeCoefficientRange (μ : BoundedShape n d) : Submodule (A n) (rightPolynomialModule n d) :=
  LinearMap.range (shapeCoefficientMap μ)

private theorem shapeCoefficientRange_isotypic (μ : BoundedShape n d) :
    IsSemisimpleModule (A n) (shapeCoefficientRange μ) ∧
      IsIsotypicOfType (A n) (shapeCoefficientRange μ) (shapeRepresentation μ).asModule := by
  let _ : IsSimpleModule (A n) (shapeRepresentation μ).asModule :=
    isSimpleModule_diagramFlagRepresentation (YoungDiagram.ofPartition μ.val) μ.property
  exact semisimple_isotypic_range_of_injective_simple_copies (K := ℂ) (A := A n)
    (V := (shapeRepresentation μ).asModule) (W := rightPolynomialModule n d)
    (ι := ShapeCopyIndex μ) (shapeCoefficientMap μ) (shapeCoefficientMap_injective μ)

private theorem finrank_shapeCoefficientRange (μ : BoundedShape n d) :
    Module.finrank ℂ ((shapeCoefficientRange μ).restrictScalars ℂ) =
      (Module.finrank ℂ (flagMinorSpan ℂ μ.property))^2 := by
  calc
    _ = Fintype.card (ShapeCopyIndex μ) * Module.finrank ℂ (shapeRepresentation μ).asModule :=
      finrank_range_of_injective_simple_copies (K := ℂ) (A := A n)
        (V := (shapeRepresentation μ).asModule) (W := rightPolynomialModule n d)
        (ι := ShapeCopyIndex μ) (shapeCoefficientMap μ) (shapeCoefficientMap_injective μ)
    _ = _ := by rw [Fintype.card_fin, pow_two, ← (shapeRepresentation μ).asModuleEquiv.finrank_eq,
      finrank_diagramFlagRepresentation]

private theorem iSup_shapeCoefficientRange :
    (⨆ μ : BoundedShape n d, shapeCoefficientRange μ) = ⊤ := by
  classical
  let _ := finite_rightPolynomialModule n d
  have hInd := iSupIndep_of_pairwise_nonisomorphic_isotypic (A := A n) (V := rightPolynomialModule n d)
    shapeCoefficientRange
    (fun μ : BoundedShape n d ↦ (shapeRepresentation μ).asModule)
    (fun μ ↦ (shapeCoefficientRange_isotypic μ).1) (fun μ ↦ (shapeCoefficientRange_isotypic μ).2)
    shapeRepresentation_nonisomorphic
  apply iSup_eq_top_of_iSupIndep_of_sum_finrank_eq (K := ℂ) (A := A n) (V := rightPolynomialModule n d)
    shapeCoefficientRange hInd
  simp_rw [finrank_shapeCoefficientRange]
  rw [(rightHomogeneousMatrixPolynomialRepresentation (m := Fin n) d).asModuleEquiv.finrank_eq,
    finrank_homogeneousMatrixPolynomial_eq_sum_sq_flagMinorSpan]

private theorem isSemisimpleModule_rightPolynomialModule (n d : ℕ) :
    IsSemisimpleModule (A n) (rightPolynomialModule n d) :=
  isSemisimpleModule_of_isSemisimpleModule_submodule' (R := A n) (M := rightPolynomialModule n d)
    (p := shapeCoefficientRange) (fun μ ↦ (shapeCoefficientRange_isotypic μ).1) iSup_shapeCoefficientRange

/-- Every finite-dimensional homogeneous polynomial matrix representation
is semisimple. Its coefficient maps into a finite product of right
polynomial modules jointly detect vectors by evaluation at the identity. -/
theorem isSemisimpleRepresentation_of_homogeneous {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Matrix (Fin n) (Fin n) ℂ) V)
    (hPoly : HasHomogeneousMatrixCoefficients ρ d) : Representation.IsSemisimpleRepresentation ρ := by
  classical
  let b := Module.finBasis ℂ V
  let F : ρ.asModule →ₗ[A n] (Fin (Module.finrank ℂ V) → rightPolynomialModule n d) :=
    LinearMap.pi fun i ↦ representationCoefficientAsModuleMap hPoly (b.coord i)
  have hInj : Function.Injective F := by
    intro v w hEq
    apply ρ.asModuleEquiv.injective
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    change b.coord i (ρ.asModuleEquiv v) = b.coord i (ρ.asModuleEquiv w)
    let Q := rightHomogeneousMatrixPolynomialRepresentation (m := Fin n) d
    have h := congrArg (fun x : Fin (Module.finrank ℂ V) → rightPolynomialModule n d ↦
      matrixPolynomialEval 1 (Q.asModuleEquiv (x i)).val) hEq
    change matrixPolynomialEval 1 (representationCoefficientPolynomial hPoly (b.coord i) (ρ.asModuleEquiv v)) =
      matrixPolynomialEval 1 (representationCoefficientPolynomial hPoly (b.coord i) (ρ.asModuleEquiv w)) at h
    simpa only [matrixPolynomialEval_representationCoefficientPolynomial,map_one,Module.End.one_apply] using h
  let _ := isSemisimpleModule_rightPolynomialModule n d
  apply (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mpr
  exact IsSemisimpleModule.of_injective (R := A n) (N := ρ.asModule)
    (M := Fin (Module.finrank ℂ V) → rightPolynomialModule n d) F hInj

/-- Every simple submodule of a homogeneous polynomial representation
is the cyclic flag module of a partition of its degree and bounded height. -/
theorem exists_diagramFlag_moduleEquiv_of_simple_homogeneous {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix (Fin n) (Fin n) ℂ) V) (hPoly : HasHomogeneousMatrixCoefficients ρ d)
    (S : Submodule (A n) ρ.asModule) (hSimple : IsSimpleModule (A n) S) :
    ∃ μ : BoundedShape n d, Nonempty (S ≃ₗ[A n] (shapeRepresentation μ).asModule) := by
  classical
  let _ : IsSimpleModule (A n) S := hSimple
  let _ : Nontrivial S := IsSimpleModule.nontrivial (A n) S
  obtain ⟨v,hv⟩ := exists_ne (0 : S)
  have hv' : ρ.asModuleEquiv v.val ≠ 0 := fun h ↦
    hv (Subtype.ext (ρ.asModuleEquiv.injective (h.trans ρ.asModuleEquiv.map_zero.symm)))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv'
  let T := (representationCoefficientAsModuleMap hPoly f).comp S.subtype
  have hT : T ≠ 0 := by
    intro hZero
    have hEv := matrixPolynomialEval_representationCoefficientPolynomial hPoly f (ρ.asModuleEquiv v.val) 1
    have hTv : (rightHomogeneousMatrixPolynomialRepresentation (m := Fin n) d).asModuleEquiv (T v) = 0 := by
      rw [hZero, LinearMap.zero_apply, map_zero]
    change matrixPolynomialEval 1
      ((rightHomogeneousMatrixPolynomialRepresentation (m := Fin n) d).asModuleEquiv (T v)).val = _ at hEv
    rw [hTv, Submodule.coe_zero, map_one, Module.End.one_apply] at hEv
    exact hf hEv.symm
  have hInjective : Function.Injective T :=
    LinearMap.injective_of_ne_zero (R := A n) (M := S) (N := rightPolynomialModule n d) (f := T) hT
  let e := LinearEquiv.ofInjective T hInjective
  let _ : IsSimpleModule (A n) (LinearMap.range T) := IsSimpleModule.congr e.symm
  obtain ⟨μ,⟨e'⟩⟩ := exists_simple_equiv_of_le_iSup_isotypic (A := A n) (V := rightPolynomialModule n d)
    shapeCoefficientRange
    (fun μ : BoundedShape n d ↦ (shapeRepresentation μ).asModule)
    (fun μ ↦ (shapeCoefficientRange_isotypic μ).1) (fun μ ↦ (shapeCoefficientRange_isotypic μ).2)
    (LinearMap.range T) (by
      rw [iSup_shapeCoefficientRange]
      exact le_top)
  exact ⟨μ,⟨e.trans e'⟩⟩

end QtSelection.LR.Horn
