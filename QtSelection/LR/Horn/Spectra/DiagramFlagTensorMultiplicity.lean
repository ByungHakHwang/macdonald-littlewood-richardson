import QtSelection.LR.Horn.Spectra.DiagramFlagRepresentation
import QtSelection.LR.Horn.Spectra.FlagCharacterMultiplicity
import QtSelection.LR.Horn.Spectra.RepresentationDirectSumTrace
import QtSelection.LR.Horn.Spectra.RepresentationDualComponents

/-!
# Littlewood–Richardson multiplicities of the flag tensor

For a decomposition into the actual diagram flag representations,
the character computation determines the multiplicity of each shape.
For a semisimple tensor action, classification of the simple
constituents provides the decomposition.
-/

noncomputable section

open scoped Matrix MonoidAlgebra TensorProduct
open TauCeti QtSelection.LR

namespace QtSelection.LR.Horn

/-- Partitions of a fixed degree fitting within the alphabet height. -/
abbrev BoundedFlagShape (n d : ℕ) := {p : d.Partition // (YoungDiagram.ofPartition p).colLen 0 ≤ n}

/-- The cyclic flag model attached to a bounded partition. -/
abbrev boundedFlagRepresentation {n d : ℕ} (p : BoundedFlagShape n d) :=
  diagramFlagRepresentation (YoungDiagram.ofPartition p.val) p.property

private abbrev MatrixAlgebra (n : ℕ) := ℂ[Matrix (Fin n) (Fin n) ℂ]

private abbrev HasDiagramFlagClassification {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Matrix (Fin n) (Fin n) ℂ) V) (d : ℕ) : Prop :=
  ∀ S : Submodule (MatrixAlgebra n) ρ.asModule, IsSimpleModule (MatrixAlgebra n) S →
    ∃ ν : BoundedFlagShape n d, Nonempty (S ≃ₗ[MatrixAlgebra n] (boundedFlagRepresentation ν).asModule)

private theorem exists_dfinsupp_boundedFlag_equiv {n d : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ (Matrix (Fin n) (Fin n) ℂ) V)
    (hSimple : Representation.IsSemisimpleRepresentation ρ) (hClass : HasDiagramFlagClassification ρ d) :
    ∃ (r : ℕ) (label : Fin r → BoundedFlagShape n d),
      Nonempty ((Π₀ i, (boundedFlagRepresentation (label i)).asModule) ≃ₗ[MatrixAlgebra n] ρ.asModule) := by
  let _ : IsSemisimpleModule (MatrixAlgebra n) ρ.asModule :=
    (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).mp hSimple
  let _ : Module.Finite (MatrixAlgebra n) ρ.asModule := Module.Finite.of_restrictScalars_finite ℂ _ _
  obtain ⟨r,S,e,hSimple⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (MatrixAlgebra n) ρ.asModule
  choose label hLabel using fun i ↦ hClass (S i) (hSimple i)
  exact ⟨r,label,⟨(DFinsupp.mapRange.linearEquiv fun i ↦ (hLabel i).some.symm).trans e.symm⟩⟩

/-- The LR coefficient counts the labels in any actual equivariant
decomposition of the corresponding tensor of flag representations. -/
theorem coefficient_eq_card_of_diagramFlag_tensor_decomposition {n : ℕ} {A B : YoungDiagram}
    (hA : A.colLen 0 ≤ n) (hB : B.colLen 0 ≤ n) {ι : Type*} [Fintype ι]
    (label : ι → BoundedFlagShape n (A.card + B.card))
    (e : (Π₀ i, (boundedFlagRepresentation (label i)).asModule) ≃ₗ[MatrixAlgebra n]
      ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)).asModule)
    (ν : BoundedFlagShape n (A.card + B.card)) :
    coefficient A B (YoungDiagram.ofPartition ν.val) = Nat.card {i : ι // label i = ν} := by
  refine coefficient_eq_card_of_schur_character_decomposition A B label (fun x _ ↦ ?_) ν
  have h := trace_eq_sum_of_asModule_dfinsupp_equiv
    ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB))
    (fun i ↦ boundedFlagRepresentation (label i)) e (Matrix.diagonal x)
  simpa only [Representation.tprod_apply, LinearMap.trace_tensorProduct',
    trace_diagramFlagRepresentation_diagonal] using h

/-- Classification of the individual simple submodules yields a
finite flag tensor decomposition with the exact LR multiplicities. -/
theorem exists_diagramFlag_tensor_decomposition_of_classification {n : ℕ} {A B : YoungDiagram}
    (hA : A.colLen 0 ≤ n) (hB : B.colLen 0 ≤ n)
    (hSemisimple : Representation.IsSemisimpleRepresentation
      ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)))
    (hClass : HasDiagramFlagClassification ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB))
      (A.card + B.card)) :
    ∃ (r : ℕ) (label : Fin r → BoundedFlagShape n (A.card + B.card)),
      Nonempty ((Π₀ i, (boundedFlagRepresentation (label i)).asModule) ≃ₗ[MatrixAlgebra n]
        ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)).asModule) ∧
      ∀ ν : BoundedFlagShape n (A.card + B.card),
        coefficient A B (YoungDiagram.ofPartition ν.val) = Nat.card {i : Fin r // label i = ν} := by
  let ρ := (diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)
  obtain ⟨r,label,⟨e⟩⟩ := exists_dfinsupp_boundedFlag_equiv (d := A.card + B.card) ρ hSemisimple hClass
  exact ⟨r,label,⟨e⟩,coefficient_eq_card_of_diagramFlag_tensor_decomposition hA hB label e⟩

/-- A nonzero tensor functional has a nonzero component of positive
LR multiplicity, with all its pullback eigenrelations. -/
theorem exists_simpleSummand_dual_eigen {n : ℕ} {A B : YoungDiagram}
    (hA : A.colLen 0 ≤ n) (hB : B.colLen 0 ≤ n) {ι : Type*} [Fintype ι]
    (label : ι → BoundedFlagShape n (A.card + B.card))
    (e : (Π₀ i, (boundedFlagRepresentation (label i)).asModule) ≃ₗ[MatrixAlgebra n]
      ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)).asModule)
    (f : Module.Dual ℂ (diagramFlagSpace A hA ⊗[ℂ] diagramFlagSpace B hB)) (hf : f ≠ 0) :
    ∃ ν : BoundedFlagShape n (A.card + B.card), 0 < coefficient A B (YoungDiagram.ofPartition ν.val) ∧
      ∃ q : Module.Dual ℂ (diagramFlagSpace (YoungDiagram.ofPartition ν.val) ν.property), q ≠ 0 ∧
        ∀ (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ),
          (∀ v, f (((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB)) G v) = c * f v) →
          ∀ w, q (boundedFlagRepresentation ν G w) = c * q w := by
  obtain ⟨i,q,hq,hEigen⟩ := exists_dual_component_of_asModule_dfinsupp_equiv
    ((diagramFlagRepresentation A hA).tprod (diagramFlagRepresentation B hB))
    (fun j ↦ boundedFlagRepresentation (label j)) e f hf
  refine ⟨label i,?_,q,hq,hEigen⟩
  rw [coefficient_eq_card_of_diagramFlag_tensor_decomposition hA hB label e]
  let _ : Nonempty {j : ι // label j = label i} := ⟨⟨i,rfl⟩⟩
  exact Nat.card_pos

end QtSelection.LR.Horn
