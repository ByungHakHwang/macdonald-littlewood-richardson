import QtSelection.Geometry.MonomialTangent.TraceBridge
import QtSelection.Geometry.MonomialTangent.WeightCount

/-!
# The Ferrers monomial point in the commuting matrix chart

The diagram ideal in the two indexed variables and the chart ideal in
the named plane variables have identical ideal tangent Hom spaces.
-/

noncomputable section

namespace QtSelection.Geometry.TraceBridge

open MvPolynomial MonomialTangent
open scoped Matrix
open QuadraticChart (Plane PlaneVar)
open MonomialChart (ChartIdeal word)
open MonomialChart.Representable (MatrixPoint)

section Transport

variable {K B C : Type*} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
  (e : B ≃ₐ[K] C) (J : Ideal B)

local notation "J'" => J.map e.toRingHom

private def transportIdeal : J ≃ₗ[K] J' where
  toFun p := ⟨e p, Ideal.mem_map_of_mem e.toRingHom p.prop⟩
  invFun p := ⟨e.symm p,
    (Ideal.symm_apply_mem_of_equiv_iff (f := e.toRingEquiv)).mpr p.prop⟩
  left_inv p := Subtype.ext (e.symm_apply_apply p)
  right_inv p := Subtype.ext (e.apply_symm_apply p)
  map_add' p q := Subtype.ext (map_add e (p : B) (q : B))
  map_smul' r p := Subtype.ext (e.toLinearEquiv.map_smul r (p : B))

private def transportQuotient : (B ⧸ J) ≃ₐ[K] (C ⧸ J') :=
  Ideal.quotientEquivAlg J J' e rfl

private theorem transportIdeal_smul (f : B) (p : J) :
    transportIdeal e J (f • p) = e f • transportIdeal e J p :=
  Subtype.ext (map_mul e f p)

private theorem transportIdeal_symm_smul (f : C) (p : J') :
    (transportIdeal e J).symm (f • p) = e.symm f • (transportIdeal e J).symm p :=
  Subtype.ext (map_mul e.symm f p)

private theorem transportQuotient_smul (f : B) (p : B ⧸ J) :
    transportQuotient e J (f • p) = e f • transportQuotient e J p := by
  change transportQuotient e J (Ideal.Quotient.mk J f * p) =
    Ideal.Quotient.mk J' (e f) * transportQuotient e J p
  rw [map_mul]
  rfl

private theorem transportQuotient_symm_smul (f : C) (p : C ⧸ J') :
    (transportQuotient e J).symm (f • p) =
      e.symm f • (transportQuotient e J).symm p := by
  change (transportQuotient e J).symm (Ideal.Quotient.mk J' f * p) =
    Ideal.Quotient.mk J (e.symm f) * (transportQuotient e J).symm p
  rw [map_mul]
  rfl

private def transportTangentForward (φ : J →ₗ[B] B ⧸ J) : J' →ₗ[C] C ⧸ J' where
  toFun p := transportQuotient e J (φ ((transportIdeal e J).symm p))
  map_add' p q := by
    rw [(transportIdeal e J).symm.map_add, φ.map_add]
    exact map_add (transportQuotient e J) _ _
  map_smul' a p := by
    rw [transportIdeal_symm_smul, map_smul, transportQuotient_smul, e.apply_symm_apply,
      RingHom.id_apply]

private def transportTangentBackward (φ : J' →ₗ[C] C ⧸ J') : J →ₗ[B] B ⧸ J where
  toFun p := (transportQuotient e J).symm (φ (transportIdeal e J p))
  map_add' p q := by
    rw [(transportIdeal e J).map_add, φ.map_add]
    exact map_add (transportQuotient e J).symm _ _
  map_smul' a p := by
    rw [transportIdeal_smul, map_smul, transportQuotient_symm_smul, e.symm_apply_apply,
      RingHom.id_apply]

/-- A coefficient-algebra isomorphism transports the ideal tangent Hom space. -/
def tangentTransportEquiv : (J →ₗ[B] B ⧸ J) ≃ₗ[K] (J' →ₗ[C] C ⧸ J') where
  toFun := transportTangentForward e J
  invFun := transportTangentBackward e J
  left_inv φ := by
    apply LinearMap.ext
    intro p
    change (transportQuotient e J).symm
      (transportQuotient e J (φ ((transportIdeal e J).symm (transportIdeal e J p)))) = φ p
    rw [(transportIdeal e J).symm_apply_apply, (transportQuotient e J).symm_apply_apply]
  right_inv φ := by
    apply LinearMap.ext
    intro p
    change transportQuotient e J
      ((transportQuotient e J).symm (φ (transportIdeal e J ((transportIdeal e J).symm p)))) = φ p
    rw [(transportIdeal e J).apply_symm_apply, (transportQuotient e J).apply_symm_apply]
  map_add' φ ψ := by
    apply LinearMap.ext
    intro p
    exact map_add (transportQuotient e J) _ _
  map_smul' a φ := by
    apply LinearMap.ext
    intro p
    exact (transportQuotient e J).toLinearEquiv.map_smul a _

private def tangentTransportSymmAt (L : Ideal C) (hL : L = J') :
    (L →ₗ[C] C ⧸ L) ≃ₗ[K] (J →ₗ[B] B ⧸ J) := by
  subst L
  exact (tangentTransportEquiv e J).symm

/-- Move a tangent of a renamed ideal back to the original coordinates,
including the identification of its given chart ideal. -/
abbrev transportRenamedIdealTangent (L : Ideal C) (hL : L = J') :
    (L →ₗ[C] C ⧸ L) ≃ₗ[K] (J →ₗ[B] B ⧸ J) :=
  tangentTransportSymmAt e J L hL

private theorem tangentTransportSymmAt_apply (L : Ideal C) (hL : L = J')
    (φ : L →ₗ[C] C ⧸ L) (p : J) :
    Ideal.quotientEquivAlg J L e hL (tangentTransportSymmAt e J L hL φ p) =
      φ ⟨e p, hL ▸ Ideal.mem_map_of_mem e.toRingHom p.prop⟩ := by
  subst L
  change transportQuotient e J
    ((transportQuotient e J).symm (φ (transportIdeal e J p))) = _
  exact (transportQuotient e J).apply_symm_apply _


private theorem tangentTransportSymmAt_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → ℕ × ℕ} (P : MatrixPoint K E)
    (e : B ≃ₐ[K] Plane (R := K)) (J : Ideal B)
    (h : P.toOperators.ideal = J.map e.toRingHom)
    (d : Matrix ι ι K × Matrix ι ι K) (hd : closedPair P d) (p : J) :
    P.toOperators.quotientEquiv
      (Ideal.quotientEquivAlg J P.toOperators.ideal e h
        (tangentTransportSymmAt e J P.toOperators.ideal h (idealTangent P d hd) p)) =
      matrixDerivative P d hd (e p) *ᵥ P.vector := by
  rw [tangentTransportSymmAt_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Transport a closed matrix direction to a tangent of the renamed ideal. -/
def transportIdealTangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → ℕ × ℕ} (P : MatrixPoint K E)
    (J : Ideal B)
    (T : (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) ≃ₗ[K]
      (J →ₗ[B] B ⧸ J))
    (d : Matrix ι ι K × Matrix ι ι K) (hd : closedPair P d) :
    J →ₗ[B] B ⧸ J :=
  T (idealTangent P d hd)

/-- The linear transport of commuting deformations to a renamed ideal tangent. -/
def transportCommutingDeformation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → ℕ × ℕ} (P : MatrixPoint K E) (J : Ideal B)
    (T : (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) ≃ₗ[K]
      (J →ₗ[B] B ⧸ J)) :
    SymplecticReduction.commutingDeformations P.x P.y →ₗ[K] (J →ₗ[B] B ⧸ J) where
  toFun d := transportIdealTangent P J T d.val
    ((closedPair_iff P _).mpr (LinearMap.mem_ker.mp d.prop))
  map_add' := (T.toLinearMap.comp (commutingDeformationToIdealTangent P)).map_add
  map_smul' := (T.toLinearMap.comp (commutingDeformationToIdealTangent P)).map_smul

@[simp] theorem transportCommutingDeformation_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → ℕ × ℕ} (P : MatrixPoint K E) (J : Ideal B)
    (T : (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) ≃ₗ[K]
      (J →ₗ[B] B ⧸ J)) (d : SymplecticReduction.commutingDeformations P.x P.y) :
    transportCommutingDeformation P J T d = transportIdealTangent P J T d.val
      ((closedPair_iff P _).mpr (LinearMap.mem_ker.mp d.prop)) :=
  rfl

theorem transportCommutingDeformation_eq_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → ℕ × ℕ} (P : MatrixPoint K E) (J : Ideal B)
    (T : (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) ≃ₗ[K]
      (J →ₗ[B] B ⧸ J)) :
    transportCommutingDeformation P J T = T.toLinearMap.comp (commutingDeformationToIdealTangent P) :=
  LinearMap.ext fun _ ↦ rfl

private theorem tangentTransportSymmAt_coefficients {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → ℕ × ℕ} (P : MatrixPoint K E)
    (e : B ≃ₐ[K] Plane (R := K)) (J : Ideal B)
    (h : P.toOperators.ideal = J.map e.toRingHom)
    (T : (P.toOperators.ideal →ₗ[Plane (R := K)] Plane (R := K) ⧸ P.toOperators.ideal) ≃ₗ[K]
      (J →ₗ[B] B ⧸ J))
    (hT : T = tangentTransportSymmAt e J P.toOperators.ideal h)
    (coefficients : (J →ₗ[B] B ⧸ J) → J → (ι → K))
    (hc : ∀ φ q, P.toOperators.quotientEquiv
      (Ideal.quotientEquivAlg J P.toOperators.ideal e h (φ q)) = coefficients φ q)
    (d : Matrix ι ι K × Matrix ι ι K) (hd : closedPair P d) (p : J) :
    coefficients (transportIdealTangent P J T d hd) p =
      matrixDerivative P d hd (e p) *ᵥ P.vector := by
  subst T
  unfold transportIdealTangent
  exact (hc _ _).symm.trans (tangentTransportSymmAt_evaluation P e J h d hd p)

end Transport

/-- The standard-monomial coefficients of an ideal tangent evaluated on an ideal element. -/
def monomialTangentCoefficients {K : Type*} [CommRing K] (μ : YoungDiagram)
    (φ : diagramIdeal K μ →ₗ[MvPolynomial (Fin 2) K]
      MvPolynomial (Fin 2) K ⧸ diagramIdeal K μ) (p : diagramIdeal K μ) :=
  quotientCoefficients K μ (φ p)

section Chart

variable (K : Type*) [Field K] (μ : YoungDiagram)

private def coordinateNames : Fin 2 ≃ PlaneVar where
  toFun i := if i = 0 then .x else .y
  invFun
    | .x => 0
    | .y => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

/-- The coordinate algebra with named variables (x,y). -/
def diagramPlaneEquiv : MvPolynomial (Fin 2) K ≃ₐ[K] Plane (R := K) :=
  renameEquiv K coordinateNames

@[simp] theorem diagramPlaneEquiv_X_zero : diagramPlaneEquiv K (X 0) = X .x := by
  rw [diagramPlaneEquiv, renameEquiv_apply, rename_X]
  rfl

@[simp] theorem diagramPlaneEquiv_X_one : diagramPlaneEquiv K (X 1) = X .y := by
  rw [diagramPlaneEquiv, renameEquiv_apply, rename_X]
  rfl

/-- Renaming a cell monomial gives its chart word. -/
theorem diagramPlaneEquiv_monomial (c : ℕ × ℕ) :
    diagramPlaneEquiv K (monomial (cellExponent c) 1) = word c.swap := by
  have h : (X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ c.2 * X 1 ^ c.1 =
      monomial (cellExponent c) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rfl
  rw [← h, map_mul, map_pow, map_pow, diagramPlaneEquiv_X_zero, diagramPlaneEquiv_X_one]
  rfl

local notation "I" => diagramIdeal K μ

/-- The diagram ideal with its two variables named. -/
abbrev renamedDiagramIdeal : Ideal (Plane (R := K)) :=
  Ideal.map (diagramPlaneEquiv K).toRingHom I

local notation "I'" => renamedDiagramIdeal K μ
local notation "E" => (fun c : StandardCell μ ↦ Prod.swap (Subtype.val c))

/-- The monomial point in the chart indexed by its own Ferrers cells. -/
def diagramChartIdeal : ChartIdeal K E := by
  let q := Ideal.quotientEquivAlg I I' (diagramPlaneEquiv K) rfl
  refine ⟨I', (standardMonomialBasis K μ).map q.toLinearEquiv, ?_⟩
  intro c
  rw [Module.Basis.map_apply, standardMonomialBasis_apply]
  change Ideal.Quotient.mk I' (diagramPlaneEquiv K (monomial (cellExponent c.val) 1)) =
    Ideal.Quotient.mk I' (word c.val.swap)
  rw [diagramPlaneEquiv_monomial]

/-- The coordinate multiplication matrices at the monomial point. -/
def diagramMatrixPoint : MatrixPoint K E :=
  MatrixPoint.ofOperators ((diagramChartIdeal K μ).toOperators (Pi.basisFun K (StandardCell μ)))

theorem diagramMatrixPoint_ideal : (diagramMatrixPoint K μ).toOperators.ideal = I' := by
  rw [diagramMatrixPoint, show (MatrixPoint.ofOperators
      ((diagramChartIdeal K μ).toOperators (Pi.basisFun K (StandardCell μ)))).toOperators =
      (diagramChartIdeal K μ).toOperators (Pi.basisFun K (StandardCell μ))
    from MatrixPoint.equivOperators.apply_symm_apply _]
  exact (diagramChartIdeal K μ).ideal_toOperators _

/-- The ideal tangent space of the matrix chart is the ambient monomial tangent space. -/
def diagramMatrixTangentEquiv :
    ((diagramMatrixPoint K μ).toOperators.ideal →ₗ[Plane (R := K)]
      Plane (R := K) ⧸ (diagramMatrixPoint K μ).toOperators.ideal) ≃ₗ[K]
        (I →ₗ[MvPolynomial (Fin 2) K] MvPolynomial (Fin 2) K ⧸ I) :=
  tangentTransportSymmAt (diagramPlaneEquiv K) I (diagramMatrixPoint K μ).toOperators.ideal
    (diagramMatrixPoint_ideal K μ)

theorem diagramMatrixTangentEquiv_eq_transportRenamedIdealTangent :
    diagramMatrixTangentEquiv K μ =
      transportRenamedIdealTangent (diagramPlaneEquiv K) I _ (diagramMatrixPoint_ideal K μ) := rfl

theorem finrank_diagramMatrixTangent :
    Module.finrank K ((diagramMatrixPoint K μ).toOperators.ideal →ₗ[Plane (R := K)]
      Plane (R := K) ⧸ (diagramMatrixPoint K μ).toOperators.ideal) =
      2 * Fintype.card (StandardCell μ) := by
  rw [(diagramMatrixTangentEquiv K μ).finrank_eq, finrank_monomialTangent]
  congr 1
  exact (Fintype.card_ofFinset μ.cells (fun _ ↦ Iff.rfl)).symm

private abbrev diagramQuotientRename :
    (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] (Plane (R := K) ⧸ I') :=
  Ideal.quotientEquivAlg I I' (diagramPlaneEquiv K) rfl

private theorem diagramChart_coordinates (p : MvPolynomial (Fin 2) K ⧸ I) :
    (diagramChartIdeal K μ).basisEquiv (Pi.basisFun K (StandardCell μ))
      (diagramQuotientRename K μ p) = quotientCoefficients K μ p := by
  let L := ((diagramChartIdeal K μ).basisEquiv (Pi.basisFun K (StandardCell μ))).toLinearMap
  let R := (quotientCoefficients K μ).toLinearMap
  suffices h : L.comp (diagramQuotientRename K μ).toLinearEquiv.toLinearMap = R from
    DFunLike.congr_fun h p
  apply (standardMonomialBasis K μ).ext
  intro c
  change (diagramChartIdeal K μ).basisEquiv (Pi.basisFun K (StandardCell μ))
      (diagramQuotientRename K μ (standardMonomialBasis K μ c)) =
    quotientCoefficients K μ (standardMonomialBasis K μ c)
  have hLeft : diagramQuotientRename K μ (standardMonomialBasis K μ c) =
      (diagramChartIdeal K μ).basis c := by
    rw [standardMonomialBasis_apply, ChartIdeal.basis_apply]
    change Ideal.Quotient.mk I' (diagramPlaneEquiv K (monomial (cellExponent c.val) 1)) =
      Ideal.Quotient.mk I' (word c.val.swap)
    rw [diagramPlaneEquiv_monomial]
  rw [hLeft, ChartIdeal.basisEquiv_apply]
  simp [standardMonomialBasis]

private theorem diagramChart_action (p : MvPolynomial (Fin 2) K) (c : StandardCell μ) :
    (diagramChartIdeal K μ).action (Pi.basisFun K (StandardCell μ)) (diagramPlaneEquiv K p)
      (Pi.single c 1) =
    quotientCoefficients K μ
      (Ideal.Quotient.mk I (p * monomial (cellExponent c.val) 1)) := by
  let e := diagramQuotientRename K μ
  let b := (diagramChartIdeal K μ).basisEquiv (Pi.basisFun K (StandardCell μ))
  let q := Ideal.Quotient.mk I (monomial (cellExponent c.val) 1)
  have hOne : b (e q) = Pi.single c 1 := by
    rw [show b (e q) = quotientCoefficients K μ q from diagramChart_coordinates K μ q,
      show q = standardMonomialBasis K μ c from (standardMonomialBasis_apply K μ c).symm]
    simp [standardMonomialBasis, Pi.basisFun_apply]
  rw [← hOne, ChartIdeal.action_apply, show (b.symm (b (e q))) = e q from b.symm_apply_apply _]
  rw [← diagramChart_coordinates, map_mul, map_mul]
  rfl

private theorem X_zero_mul_cell (c : ℕ × ℕ) :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) K) * monomial (cellExponent c) 1 =
      monomial (cellExponent (c.1, c.2 + 1)) 1 := by
  have h : Finsupp.single (0 : Fin 2) 1 + cellExponent c =
      cellExponent (c.1, c.2 + 1) := by
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp [Finsupp.add_apply, Nat.add_comm]
  rw [MvPolynomial.X, monomial_mul_monomial, one_mul, h]

private theorem X_one_mul_cell (c : ℕ × ℕ) :
    (X (1 : Fin 2) : MvPolynomial (Fin 2) K) * monomial (cellExponent c) 1 =
      monomial (cellExponent (c.1 + 1, c.2)) 1 := by
  have h : Finsupp.single (1 : Fin 2) 1 + cellExponent c =
      cellExponent (c.1 + 1, c.2) := by
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp [Finsupp.add_apply, Nat.add_comm]
  rw [MvPolynomial.X, monomial_mul_monomial, one_mul, h]

/-- Multiplication by (x) advances the column, with coefficient one. -/
theorem diagramMatrixPoint_x_apply (target source : StandardCell μ) :
    (diagramMatrixPoint K μ).x target source =
      if (source.val.1, source.val.2 + 1) = target.val then 1 else 0 := by
  change LinearMap.toMatrixAlgEquiv'
    ((diagramChartIdeal K μ).action (Pi.basisFun K (StandardCell μ)) (X .x)) target source = _
  rw [LinearMap.toMatrixAlgEquiv'_apply, ← diagramPlaneEquiv_X_zero, diagramChart_action,
    X_zero_mul_cell, quotientCoefficients_monomial]
  simp only [cellExponent_injective.eq_iff]

/-- Multiplication by (y) advances the row, with coefficient one. -/
theorem diagramMatrixPoint_y_apply (target source : StandardCell μ) :
    (diagramMatrixPoint K μ).y target source =
      if (source.val.1 + 1, source.val.2) = target.val then 1 else 0 := by
  change LinearMap.toMatrixAlgEquiv'
    ((diagramChartIdeal K μ).action (Pi.basisFun K (StandardCell μ)) (X .y)) target source = _
  rw [LinearMap.toMatrixAlgEquiv'_apply, ← diagramPlaneEquiv_X_one, diagramChart_action,
    X_one_mul_cell, quotientCoefficients_monomial]
  simp only [cellExponent_injective.eq_iff]

/-- The cyclic vector is the class of the origin monomial. -/
theorem diagramMatrixPoint_vector_apply (target : StandardCell μ) :
    (diagramMatrixPoint K μ).vector target = if (0, 0) = target.val then 1 else 0 := by
  change (diagramChartIdeal K μ).basisEquiv (Pi.basisFun K (StandardCell μ)) 1 target = _
  let m : MvPolynomial (Fin 2) K := monomial (cellExponent (0, 0)) 1
  have hm : m = 1 := by simp [m, cellExponent, ← MvPolynomial.one_def]
  have hOne : diagramQuotientRename K μ (Ideal.Quotient.mk I m) = 1 := by
    rw [hm, map_one, map_one]
  have h := diagramChart_coordinates K μ (Ideal.Quotient.mk I m)
  rw [hOne] at h
  calc
    _ = quotientCoefficients K μ (Ideal.Quotient.mk I m) target := congrFun h target
    _ = _ := by
      simp only [m, quotientCoefficients_monomial, cellExponent_injective.eq_iff]

private abbrev matrixPointQuotientRename :
    (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K]
      (Plane (R := K) ⧸ (diagramMatrixPoint K μ).toOperators.ideal) :=
  Ideal.quotientEquivAlg I (diagramMatrixPoint K μ).toOperators.ideal (diagramPlaneEquiv K)
    (diagramMatrixPoint_ideal K μ)

private theorem diagramMatrixPoint_coordinates (p : MvPolynomial (Fin 2) K ⧸ I) :
    (diagramMatrixPoint K μ).toOperators.quotientEquiv (matrixPointQuotientRename K μ p) =
      quotientCoefficients K μ p := by
  let P := (diagramMatrixPoint K μ).toOperators
  let L := P.quotientEquiv.toLinearMap
  let R := (quotientCoefficients K μ).toLinearMap
  suffices h : L.comp (matrixPointQuotientRename K μ).toLinearEquiv.toLinearMap = R from
    DFunLike.congr_fun h p
  apply (standardMonomialBasis K μ).ext
  intro c
  change P.quotientEquiv (matrixPointQuotientRename K μ (standardMonomialBasis K μ c)) =
    quotientCoefficients K μ (standardMonomialBasis K μ c)
  have hWord : matrixPointQuotientRename K μ (standardMonomialBasis K μ c) =
      Ideal.Quotient.mk P.ideal (word c.val.swap) := by
    rw [standardMonomialBasis_apply]
    change Ideal.Quotient.mk P.ideal (diagramPlaneEquiv K (monomial (cellExponent c.val) 1)) =
      Ideal.Quotient.mk P.ideal (word c.val.swap)
    rw [diagramPlaneEquiv_monomial]
  rw [hWord, MonomialChart.Operators.quotientEquiv_mk, MonomialChart.Operators.orbit_word]
  simp [standardMonomialBasis]

/-- The chart deformation transported to the tangent of the Ferrers ideal. -/
def diagramIdealTangent
    (d : Matrix (StandardCell μ) (StandardCell μ) K × Matrix (StandardCell μ) (StandardCell μ) K)
    (hd : closedPair (diagramMatrixPoint K μ) d) :=
  transportIdealTangent (diagramMatrixPoint K μ) I (diagramMatrixTangentEquiv K μ) d hd

/-- Coefficients of the transported ideal tangent are evaluated in the
deformed matrices on the chart's cyclic vector. -/
theorem diagramMatrixTangent_coordinates
    (d : Matrix (StandardCell μ) (StandardCell μ) K × Matrix (StandardCell μ) (StandardCell μ) K)
    (hd : closedPair (diagramMatrixPoint K μ) d) (p : I) :
    monomialTangentCoefficients μ (diagramIdealTangent K μ d hd) p =
      matrixDerivative (diagramMatrixPoint K μ) d hd (diagramPlaneEquiv K p) *ᵥ
        (diagramMatrixPoint K μ).vector :=
  tangentTransportSymmAt_coefficients (diagramMatrixPoint K μ)
    (diagramPlaneEquiv K) I (diagramMatrixPoint_ideal K μ) (diagramMatrixTangentEquiv K μ) rfl
    (monomialTangentCoefficients μ) (fun φ q ↦ diagramMatrixPoint_coordinates K μ (φ q))
    d hd p

end Chart

end QtSelection.Geometry.TraceBridge
