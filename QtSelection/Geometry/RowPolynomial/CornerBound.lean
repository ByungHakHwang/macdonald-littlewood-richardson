import QtSelection.Geometry.RowPolynomial.CornerChart
import QtSelection.LR.Cone.Face
import QtSelection.LR.Hive.Bridge
import QtSelection.LR.Hive.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The corner tangent dimension bound from active row equations

At a monomial triple, the corner tangent space maps injectively into the
three padded lists of row readings. Active Horn conditions become linear
conditions on the readings, and active weak decrease and nonnegativity
conditions already hold on every corner tangent. A complete halfspace
presentation by these rows therefore gives the corresponding face bound.
-/

noncomputable section

namespace QtSelection.Geometry.RowPolynomials

open MonomialTangent LR

/-- The three ambient monomial corner sectors. -/
abbrev CornerTriple (k : Type*) [CommRing k] (T : DiagramTriple) :=
  lowerSector k T.left 1 0 × lowerSector k T.right 1 0 × lowerSector k T.output 1 0

/-- Read one corner direction on the first `n` rows. -/
def cornerReadingsFin {k : Type*} [CommRing k] (n : ℕ) (μ : YoungDiagram) :
    lowerSector k μ 1 0 →ₗ[k] (Fin n → k) where
  toFun φ i := rowReading k μ 1 0 φ.val i
  map_add' φ ψ := by
    ext i
    exact rowReading_add k μ 1 0 φ.val ψ.val i
  map_smul' a φ := by
    ext i
    exact rowReading_smul k μ 1 0 a φ.val i

@[simp] theorem cornerReadingsFin_apply {k : Type*} [CommRing k]
    (n : ℕ) (μ : YoungDiagram) (φ : lowerSector k μ 1 0) (i : Fin n) :
    cornerReadingsFin n μ φ i = rowReading k μ 1 0 φ.val i := rfl

private theorem rowReading_eq_zero_of_rowLen_eq_zero {k : Type*} [CommRing k]
    {μ : YoungDiagram} (φ : lowerSector k μ 1 0) (i : ℕ) (hi : μ.rowLen i = 0) :
    rowReading k μ 1 0 φ.val i = 0 :=
  rowReading_of_not_eligible k μ 1 0 φ.val (fun hj ↦ by have h := hj.1; omega)

private theorem cornerReadingsFin_injective {k : Type*} [CommRing k] [IsDomain k]
    {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) :
    Function.Injective (cornerReadingsFin (k := k) n μ) := by
  intro φ ψ hφ
  apply (lowerSectorEquivReadings k μ 1 0).injective
  apply Subtype.ext
  funext i
  change rowReading k μ 1 0 φ.val i = rowReading k μ 1 0 ψ.val i
  by_cases hi : i < n
  · exact congrFun hφ ⟨i, hi⟩
  · have hz := rowLen_eq_zero_of_height μ (h.trans (Nat.le_of_not_gt hi))
    rw [rowReading_eq_zero_of_rowLen_eq_zero φ i hz, rowReading_eq_zero_of_rowLen_eq_zero ψ i hz]

/-- The three reading lists, viewed as a hive boundary with the same row coordinates. -/
def cornerBoundary {k : Type*} [CommRing k] (n : ℕ) (T : DiagramTriple) :
    CornerTriple k T →ₗ[k] HiveBoundary n k :=
  (cornerReadingsFin n T.left).prodMap
    ((cornerReadingsFin n T.right).prodMap (cornerReadingsFin n T.output))

/-- Padding by zeros gives an injective map from the ambient corner triple. -/
theorem cornerBoundary_injective {k : Type*} [CommRing k] [IsDomain k]
    {n : ℕ} {T : DiagramTriple} (hl : T.left.colLen 0 ≤ n)
    (hm : T.right.colLen 0 ≤ n) (hn : T.output.colLen 0 ≤ n) :
    Function.Injective (cornerBoundary (k := k) n T) := by
  intro φ ψ h
  apply Prod.ext (cornerReadingsFin_injective hl (congrArg Prod.fst h))
  apply Prod.ext (cornerReadingsFin_injective hm (congrArg (fun p ↦ p.2.1) h))
  exact cornerReadingsFin_injective hn (congrArg (fun p ↦ p.2.2) h)

/-- Retrieve the reading of one diagram from the corner triple. -/
def cornerDirection {k : Type*} [CommRing k] {T : DiagramTriple} (v : CornerTriple k T) :
    (r : Role) → lowerSector k (T.diagram r) 1 0
  | .left => v.1
  | .right => v.2.1
  | .output => v.2.2

/-- The linear coordinate for a single row of a boundary triple. -/
def boundaryRow {k : Type*} [CommRing k] {n : ℕ} (r : Role) (i : Fin n) :
    HiveBoundary n k →ₗ[k] k :=
  match r with
  | .left => (LinearMap.proj i).comp (LinearMap.fst _ _ _)
  | .right => (LinearMap.proj i).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  | .output => (LinearMap.proj i).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))

/-- The padded row lengths of the base diagram triple. -/
def monomialBoundary (n : ℕ) (T : DiagramTriple) : HiveBoundary n ℝ :=
  Hive.realBoundary (Hive.shapeBoundary n T.left T.right T.output)

@[simp] theorem boundaryRow_monomialBoundary {n : ℕ} (T : DiagramTriple) (r : Role) (i : Fin n) :
    boundaryRow r i (monomialBoundary n T) = ((T.diagram r).rowLen i : ℝ) := by
  cases r <;> simp [boundaryRow, monomialBoundary, Hive.realBoundary, Hive.shapeBoundary]

@[simp] theorem boundaryRow_cornerBoundary {k : Type*} [CommRing k]
    {n : ℕ} {T : DiagramTriple} (v : CornerTriple k T) (r : Role) (i : Fin n) :
    boundaryRow r i (cornerBoundary n T v) =
      rowReading k (T.diagram r) 1 0 (cornerDirection v r).val i := by
  cases r <;> rfl

/-- The linear rows used in the active-constraint description of a padded Horn cone. -/
inductive BoundaryConstraint (n : ℕ) where
  | nonnegative (r : Role) (i : Fin n)
  | weakDecrease (r : Role) (i j : Fin n) (h : j.val = i.val + 1)
  | rowSum (I J K : Finset (Fin n))

/-- A row sum has the output on the positive side, as in the Horn inequality. -/
def BoundaryConstraint.toLinearMap {k : Type*} [CommRing k] {n : ℕ} :
    BoundaryConstraint n → HiveBoundary n k →ₗ[k] k
  | .nonnegative r i => boundaryRow r i
  | .weakDecrease r i j _ => boundaryRow r i - boundaryRow r j
  | .rowSum I J K =>
      (∑ k ∈ K, boundaryRow .output k) - ((∑ i ∈ I, boundaryRow .left i) +
        (∑ j ∈ J, boundaryRow .right j))

private theorem boundaryRow_active_nonnegative {k : Type*} [CommRing k]
    {n : ℕ} {T : DiagramTriple} (v : CornerTriple k T) (r : Role) (i : Fin n)
    (hi : boundaryRow r i (monomialBoundary n T) = 0) :
    boundaryRow r i (cornerBoundary n T v) = 0 := by
  rw [boundaryRow_monomialBoundary] at hi
  rw [boundaryRow_cornerBoundary]
  exact rowReading_eq_zero_of_rowLen_eq_zero (cornerDirection v r) i (by exact_mod_cast hi)

private theorem boundaryRow_active_weakDecrease {k : Type*} [CommRing k] [IsDomain k]
    {n : ℕ} {T : DiagramTriple} (v : CornerTriple k T) (r : Role) (i j : Fin n) (hij : j.val = i.val + 1)
    (hactive : boundaryRow r i (monomialBoundary n T) = boundaryRow r j (monomialBoundary n T)) :
    boundaryRow r i (cornerBoundary n T v) = boundaryRow r j (cornerBoundary n T v) := by
  rw [boundaryRow_monomialBoundary, boundaryRow_monomialBoundary] at hactive
  rw [boundaryRow_cornerBoundary, boundaryRow_cornerBoundary]
  let μ := T.diagram r
  let φ := cornerDirection v r
  have h : μ.rowLen i = μ.rowLen j := by exact_mod_cast hactive
  change rowReading k μ 1 0 φ.val i = rowReading k μ 1 0 φ.val j
  by_cases hz : μ.rowLen i = 0
  · rw [rowReading_eq_zero_of_rowLen_eq_zero φ i hz,
      rowReading_eq_zero_of_rowLen_eq_zero φ j (h.symm.trans hz)]
  · have hlink : Link μ 1 0 i := by
      change 1 ≤ μ.rowLen i ∧ μ.rowLen i - 1 < μ.rowLen (i.val + 1)
      rw [← hij, ← h]
      omega
    rw [hij]
    exact lowerSector_reading_eq_next k μ 1 0 φ i hlink

/-- Use either orientation of an equation when it is part of a cone presentation. -/
def BoundaryConstraint.toSignedMap {k : Type*} [CommRing k] {n : ℕ}
    (A : BoundaryConstraint n) (flip : Bool) : HiveBoundary n k →ₗ[k] k :=
  if flip then -A.toLinearMap else A.toLinearMap

@[simp] theorem BoundaryConstraint.toSignedMap_apply_eq_zero {k : Type*} [CommRing k] {n : ℕ}
    (A : BoundaryConstraint n) (flip : Bool) (b : HiveBoundary n k) : A.toSignedMap flip b = 0 ↔ A.toLinearMap b = 0 := by
  cases flip <;> simp [BoundaryConstraint.toSignedMap]

/-- The explicit dual-number row chart of one corner tangent. -/
def cornerChart {k : Type*} [CommRing k] [IsDomain k]
    (μ : YoungDiagram) (φ : lowerSector k μ 1 0) :
    RowPolynomials (DualNumber k) (μ.colLen 0) :=
  ofCornerReadings μ (lowerSectorEquivReadings k μ 1 0 φ)

@[simp] theorem cornerChart_map_dualResidue {k : Type*} [CommRing k] [IsDomain k]
    (μ : YoungDiagram) (φ : lowerSector k μ 1 0) (i : ℕ) :
    ((cornerChart μ φ).polynomial i).map dualResidue = Polynomial.X ^ μ.rowLen i :=
  ofCornerReadings_map_residue _ _ _

@[simp] theorem tangentHom_cornerChart {k : Type*} [CommRing k] [IsDomain k]
    (μ : YoungDiagram) (φ : lowerSector k μ 1 0) :
    (cornerChart μ φ).tangentHom (cornerChart_map_dualResidue μ φ) = φ.val := by
  change (ofCornerReadings μ (lowerSectorEquivReadings k μ 1 0 φ)).tangentHom
    (ofCornerReadings_map_residue _ _) = φ.val
  rw [tangentHom_ofCornerReadings, LinearEquiv.symm_apply_apply]

private theorem boundaryRow_active_sum {k : Type*} [CommRing k] [IsDomain k]
    {n : ℕ} {T : DiagramTriple} (v : CornerTriple k T)
    (I J K : Finset (Fin n))
    (hactive : (BoundaryConstraint.rowSum I J K).toLinearMap (monomialBoundary n T) = 0)
    (hdiv : (cornerChart T.left v.1).rowProduct (I.map Fin.valEmbedding) *
        (cornerChart T.right v.2.1).rowProduct (J.map Fin.valEmbedding) ∣
          (cornerChart T.output v.2.2).rowProduct (K.map Fin.valEmbedding)) :
    (BoundaryConstraint.rowSum I J K).toLinearMap (cornerBoundary n T v) = 0 := by
  simp only [BoundaryConstraint.toLinearMap, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.sum_apply, boundaryRow_monomialBoundary, DiagramTriple.diagram_left,
    DiagramTriple.diagram_right, DiagramTriple.diagram_output, sub_eq_zero] at hactive
  have hn : (∑ i ∈ I.map Fin.valEmbedding, T.left.rowLen i) +
        (∑ j ∈ J.map Fin.valEmbedding, T.right.rowLen j) =
          ∑ k ∈ K.map Fin.valEmbedding, T.output.rowLen k := by
    simp only [Finset.sum_map, Fin.valEmbedding_apply]
    exact_mod_cast hactive.symm
  have hv := sum_rowReadings_tangentHom_eq_of_active_dvd
    (cornerChart T.left v.1) (cornerChart T.right v.2.1) (cornerChart T.output v.2.2)
    _ _ _ (cornerChart_map_dualResidue _ _) (cornerChart_map_dualResidue _ _)
    (cornerChart_map_dualResidue _ _) hdiv hn
  simp only [tangentHom_cornerChart, Finset.sum_map, Fin.valEmbedding_apply] at hv
  simp only [BoundaryConstraint.toLinearMap, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.sum_apply, boundaryRow_cornerBoundary, DiagramTriple.diagram_left,
    DiagramTriple.diagram_right, DiagramTriple.diagram_output, cornerDirection, sub_eq_zero]
  exact hv.symm

/-- A subspace of corner directions obeys the active row equations when every row sum in
its presentation comes from a divisibility on the corresponding dual-number row chart. -/
def HasActiveRowDivisibilities {k : Type*} [CommRing k] [IsDomain k]
    {n : ℕ} {ι : Type*} (T : DiagramTriple)
    (S : Submodule k (CornerTriple k T)) (A : ι → BoundaryConstraint n) : Prop :=
  ∀ v ∈ S, ∀ a I J K, A a = .rowSum I J K →
    (A a).toLinearMap (monomialBoundary n T) = 0 →
    (cornerChart T.left v.1).rowProduct (I.map Fin.valEmbedding) *
      (cornerChart T.right v.2.1).rowProduct (J.map Fin.valEmbedding) ∣
        (cornerChart T.output v.2.2).rowProduct (K.map Fin.valEmbedding)

private theorem signedMap_cornerBoundary_eq_zero_of_active {k : Type*}
    [CommRing k] [IsDomain k] {n : ℕ} {ι : Type*} {T : DiagramTriple}
    {S : Submodule k (CornerTriple k T)} {A : ι → BoundaryConstraint n}
    (hdiv : HasActiveRowDivisibilities T S A) (v : S) (a : ι) (flip : Bool)
    (ha : (A a).toSignedMap flip (monomialBoundary n T) = 0) :
    (A a).toSignedMap flip (cornerBoundary n T v.val) = 0 := by
  rw [BoundaryConstraint.toSignedMap_apply_eq_zero] at ha ⊢
  cases h : A a with
  | nonnegative r i =>
    apply boundaryRow_active_nonnegative v.val r i
    simpa only [h, BoundaryConstraint.toLinearMap] using ha
  | weakDecrease r i j hij =>
    simp only [BoundaryConstraint.toLinearMap, LinearMap.sub_apply, sub_eq_zero]
    apply boundaryRow_active_weakDecrease v.val r i j hij
    simpa only [h, BoundaryConstraint.toLinearMap, LinearMap.sub_apply, sub_eq_zero] using ha
  | rowSum I J K =>
    exact boundaryRow_active_sum v.val I J K (h ▸ ha) (hdiv v.val v.prop a I J K h ha)

/-- Apply a real-linear component map to each entry of the three boundary lists. -/
def boundaryComponent {n : ℕ} (f : ℂ →ₗ[ℝ] ℝ) :
    HiveBoundary n ℂ →ₗ[ℝ] HiveBoundary n ℝ :=
  let c := f.compLeft (Fin n)
  c.prodMap (c.prodMap c)

private theorem boundaryRow_boundaryComponent {n : ℕ} (f : ℂ →ₗ[ℝ] ℝ)
    (b : HiveBoundary n ℂ) (r : Role) (i : Fin n) :
    boundaryRow r i (boundaryComponent f b) = f (boundaryRow r i b) := by
  cases r <;> rfl

private theorem toLinearMap_boundaryComponent {n : ℕ} (f : ℂ →ₗ[ℝ] ℝ)
    (b : HiveBoundary n ℂ) (A : BoundaryConstraint n) :
    A.toLinearMap (boundaryComponent f b) = f (A.toLinearMap b) := by
  cases A <;> simp only [BoundaryConstraint.toLinearMap, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.add_apply, boundaryRow_boundaryComponent,
    map_sub, map_sum, map_add]

private theorem toSignedMap_boundaryComponent {n : ℕ} (f : ℂ →ₗ[ℝ] ℝ)
    (b : HiveBoundary n ℂ) (A : BoundaryConstraint n) (flip : Bool) :
    A.toSignedMap flip (boundaryComponent f b) = f (A.toSignedMap flip b) := by
  cases flip <;> simp only [BoundaryConstraint.toSignedMap, Bool.false_eq_true,
    ite_false, ite_true, LinearMap.neg_apply, toLinearMap_boundaryComponent,
    map_neg]

private theorem boundaryComponent_injective_pair {n : ℕ} :
    Function.Injective (fun b : HiveBoundary n ℂ ↦
      (boundaryComponent Complex.reLm b, boundaryComponent Complex.imLm b)) := by
  intro b c h
  change (boundaryComponent Complex.reLm b, boundaryComponent Complex.imLm b) =
    (boundaryComponent Complex.reLm c, boundaryComponent Complex.imLm c) at h
  have hr := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  apply Prod.ext
  · funext i
    exact Complex.ext (congrArg (fun p ↦ p.1 i) hr) (congrArg (fun p ↦ p.1 i) hi)
  · apply Prod.ext
    · funext i
      exact Complex.ext (congrArg (fun p ↦ p.2.1 i) hr) (congrArg (fun p ↦ p.2.1 i) hi)
    · funext i
      exact Complex.ext (congrArg (fun p ↦ p.2.2 i) hr) (congrArg (fun p ↦ p.2.2 i) hi)

/-- The complex dimension of the corner subspace is bounded by the real dimension of
the minimal face. The real and imaginary parts obey the same real active equations. -/
theorem finrank_complex_le_activeFace_of_rowDivisibilities {n : ℕ} {ι : Type*} [Finite ι]
    {T : DiagramTriple} (hl : T.left.colLen 0 ≤ n) (hm : T.right.colLen 0 ≤ n)
    (hn : T.output.colLen 0 ≤ n) (S : Submodule ℂ (CornerTriple ℂ T))
    (A : ι → BoundaryConstraint n) (flip : ι → Bool)
    (hbase : monomialBoundary n T ∈ LR.Cone.halfspaceCone (fun a ↦ (A a).toSignedMap (flip a)))
    (hdiv : HasActiveRowDivisibilities T S A) :
    Module.finrank ℂ S ≤ Module.finrank ℝ
      (Submodule.span ℝ (LR.Cone.activeFace (fun a ↦ (A a).toSignedMap (flip a))
        (monomialBoundary n T))) := by
  let B := fun a ↦ (A a).toSignedMap (k := ℝ) (flip a)
  let K := LR.Cone.activeKernel B (monomialBoundary n T)
  rw [LR.Cone.span_activeFace_eq_activeKernel B hbase]
  let L := (cornerBoundary n T).comp S.subtype
  have hL : Function.Injective L := by
    intro v w h
    exact Subtype.ext (cornerBoundary_injective hl hm hn h)
  let U := LinearMap.range L
  have hU : Module.finrank ℂ S = Module.finrank ℂ U :=
    (LinearEquiv.ofInjective L hL).finrank_eq
  let f (g : ℂ →ₗ[ℝ] ℝ) : U →ₗ[ℝ] K :=
    ((boundaryComponent g).comp (U.subtype.restrictScalars ℝ))
      |>.codRestrict _ (fun w a ha ↦ by
        change (A a).toSignedMap (flip a) (boundaryComponent g w.val) = 0
        obtain ⟨v, hv⟩ := w.prop
        change cornerBoundary n T v.val = w.val at hv
        rw [← hv, toSignedMap_boundaryComponent,
          signedMap_cornerBoundary_eq_zero_of_active hdiv v a (flip a) ha, map_zero])
  let F := (f Complex.reLm).prod (f Complex.imLm)
  have hF : Function.Injective F := by
    intro v w h
    apply Subtype.ext
    apply boundaryComponent_injective_pair (n := n)
    exact Prod.ext (congrArg (fun p : K × K ↦ p.1.val) h)
      (congrArg (fun p : K × K ↦ p.2.val) h)
  have h := LinearMap.finrank_le_finrank_of_injective hF
  rw [Module.finrank_prod, finrank_real_of_complex ↥U] at h
  change Module.finrank ℂ S ≤ Module.finrank ℝ K
  omega

end QtSelection.Geometry.RowPolynomials
