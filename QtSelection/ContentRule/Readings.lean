import QtSelection.ContentRule.Transposition
import QtSelection.Geometry.Replication.EmptyInputGeometry
import QtSelection.Geometry.Replication.Exponents
import QtSelection.Geometry.MonomialTangent.TracePairingFamily
import QtSelection.Geometry.RowPolynomial.TransposeGraphTangent

/-!
# Readings, row spaces and the form `E`

Vectors are indexed by the cells of a hook or by the rows of the three diagrams.
Both kinds of indices have a position, which consists of a diagram and a row. The
predecessor of an output position is the next one below it, the predecessor of an
input position is the next one above it, and the first input positions follow the
first output position. The form `E` and the right projections depend only on the
positions.
-/

noncomputable section

namespace QtSelection.ContentRule

open MvPolynomial Geometry Geometry.MonomialTangent Geometry.MonomialChart.Atlas
  Geometry.HamiltonianFlow Geometry.Replication

section Form

/-- A diagram and a row. -/
abbrev Position := Role × ℕ

/-- The strict order of the positions along the chains that go up in the output and
then down in one of the inputs. -/
def Precedes : Position → Position → Prop
  | (.output, i), (.output, j) => j < i
  | (.output, _), (_, _) => True
  | (r, i), (r', j) => r = r' ∧ i < j

instance (p q : Position) : Decidable (Precedes p q) := by
  obtain ⟨r, i⟩ := p
  obtain ⟨r', j⟩ := q
  cases r <;> cases r' <;> unfold Precedes <;> infer_instance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (pos : ι → Position)

/-- The index `j` is the predecessor of the index `i`. -/
def IsPredecessor (j i : ι) : Prop :=
  Precedes (pos j) (pos i) ∧ ∀ k, Precedes (pos k) (pos i) → ¬ Precedes (pos j) (pos k)

instance (j i : ι) : Decidable (IsPredecessor pos j i) := by
  unfold IsPredecessor; infer_instance

/-- The form `E(v,w) = ∑ i, v i * (w i - w (pr i))`, where `pr i` is the predecessor. -/
def rowForm (K : Type*) [CommRing K] : LinearMap.BilinForm K (ι → K) :=
  Matrix.toBilin' (.of fun i j ↦ (if i = j then 1 else 0) - if IsPredecessor pos j i then 1 else 0)

/-- The map `Q` is the right projection onto `X` for the bilinear form `B`. -/
structure IsRightProjection {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (X : Submodule K V) (Q : V →ₗ[K] V) : Prop where
  mem : ∀ w, Q w ∈ X
  fixed : ∀ v ∈ X, Q v = v
  adjoint : ∀ v ∈ X, ∀ w, B v (Q w) = B v w

end Form

section Spaces

variable (K : Type*) [Field K] (T : DiagramTriple)

/-- The position of a cell of hook `(a,l)`. -/
def cellPosition {a l : ℕ} (s : hookCells T a l) : Position := (s.1.1, s.1.2.1)

/-- The position of a row, where the diagrams are padded to `N` rows. -/
def rowPosition {N : ℕ} (p : Role × Fin N) : Position := (p.1, p.2)

/-- The readings of a tangent family at the cells of hook `(a,l)`. -/
def cellReading (a l : ℕ) : DiagramTangentFamily K T.diagram →ₗ[K] (hookCells T a l → K) where
  toFun φ s := rowReading K (T.diagram s.1.1) (a + 1) l (φ s.1.1) s.1.2.1
  map_add' _ _ := funext fun _ ↦ rowReading_add ..
  map_smul' _ _ := funext fun _ ↦ rowReading_smul ..

variable (V : Submodule K (DiagramTangentFamily K T.diagram))

/-- The space of readings of the vectors of `V` of degree `(-a-1,l)`. -/
def readingSpace (a l : ℕ) : Submodule K (hookCells T a l → K) :=
  (V ⊓ tangentFamilySector K T.diagram (-((a + 1 : ℕ) : ℤ)) l).map (cellReading K T a l)

/-- The row space `W_j` of `V` at the leg `l`. The coordinates at the rows with
`j ≤ η_i - η_{i+l}` are arbitrary, where `η_i` is the length of the row `i` of the diagram `η`. -/
def rowSpace (N l j : ℕ) : Submodule K (Role × Fin N → K) where
  carrier := {w | ∃ φ ∈ V ⊓ tangentFamilySector K T.diagram (-(j : ℤ)) l, ∀ p : Role × Fin N,
    (T.diagram p.1).rowLen p.2 - (T.diagram p.1).rowLen (p.2 + l) < j →
      w p = rowReading K (T.diagram p.1) j l (φ p.1) p.2}
  zero_mem' := ⟨0, zero_mem _, fun p _ ↦ by
    simpa using (rowReading_smul K (T.diagram p.1) j l 0 0 p.2).symm⟩
  add_mem' := by
    rintro v w ⟨φ, hφ, hv⟩ ⟨ψ, hψ, hw⟩
    refine ⟨φ + ψ, add_mem hφ hψ, fun p hp ↦ ?_⟩
    rw [Pi.add_apply, Pi.add_apply, rowReading_add, hv p hp, hw p hp]
  smul_mem' := by
    rintro c w ⟨φ, hφ, hw⟩
    refine ⟨c • φ, Submodule.smul_mem _ c hφ, fun p hp ↦ ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, rowReading_smul, hw p hp]

/-- Exchange of the two coordinates on the tangent families of a triple. -/
def transposeFamily :
    DiagramTangentFamily K T.diagram ≃ₗ[K] DiagramTangentFamily K T.transpose.diagram :=
  LinearEquiv.piCongrRight fun
    | .left => transposeTangent K T.left
    | .right => transposeTangent K T.right
    | .output => transposeTangent K T.output

/-- The triple with the two inputs exchanged. -/
def swapInputs (T : DiagramTriple) : DiagramTriple := ⟨T.right, T.left, T.output⟩

/-- Exchange of the two inputs on the tangent families of a triple. -/
def swapFamily :
    DiagramTangentFamily K T.diagram ≃ₗ[K] DiagramTangentFamily K (swapInputs T).diagram where
  toFun φ
    | .left => φ .right
    | .right => φ .left
    | .output => φ .output
  invFun φ
    | .left => φ .right
    | .right => φ .left
    | .output => φ .output
  left_inv _ := funext fun r ↦ by cases r <;> rfl
  right_inv _ := funext fun r ↦ by cases r <;> rfl
  map_add' _ _ := funext fun r ↦ by cases r <;> rfl
  map_smul' _ _ := funext fun r ↦ by cases r <;> rfl

end Spaces

section Graph

open AlgebraicGeometry CategoryTheory

/-- A family of tangent vectors at the monomial point of the triple is tangent to the
union graph. An input may be empty. -/
def GraphTangent (T : DiagramTriple) (φ : DiagramTangentFamily ℂ T.diagram) : Prop :=
  ∃ h : T.output.card = T.left.card + T.right.card,
    let f := hilbertUnionGraphMap ℂ T.left.card T.right.card
    ∃ a : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ f.image, a ≫ f.imageι =
      hilbertFamilyTriple ℂ (namedTangentAffineFamily ℂ T.left (φ .left))
        (namedTangentAffineFamily ℂ T.right (φ .right))
        (h ▸ namedTangentAffineFamily ℂ T.output (φ .output))

/-- The tangent space of the union graph at the monomial point of the triple. -/
def graphTangentSpace (T : DiagramTriple) : Submodule ℂ (DiagramTangentFamily ℂ T.diagram) :=
  Submodule.span ℂ {φ | GraphTangent T φ}

end Graph

end QtSelection.ContentRule
