import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalChartCoproduct

/-!
# Relabelling on a reduced ordered chart

Permutations of the labels fix the cycle coefficients and thus act on the
ordered coefficient chart. The tautological quotient intertwines this action
with the relabelling of the factors of the tautological family.
-/

open scoped TensorProduct

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

private abbrev relabelCoefficientRing (S : Type u) [CommRing S] (n : ℕ) :=
  MvPolynomial (CycleIndex.{u} n) S

local notation "Coefficients" => relabelCoefficientRing S n
local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "OrderedRing" => OrderedCoordinateRing S n

local instance chartRelabelCoefficientAlgebra : Algebra Coefficients ChartRing :=
  (cycleCoefficientHom S n (ferrersWords D)).toRingHom.toAlgebra

local instance orderedRelabelCoefficientAlgebra : Algebra Coefficients OrderedRing :=
  (orderedCycleCoefficientHom S n).toRingHom.toAlgebra

private def relabelOverCoefficients (σ : Equiv.Perm (OrderedLabel.{u} n)) : OrderedRing →ₐ[Coefficients] OrderedRing where
  __ := (rename (R := S) (fun p : OrderedLabel.{u} n × Bool ↦ (σ p.1, p.2))).toRingHom
  commutes' c := orderedCycleCoefficientHom_range_le_invariant S n ⟨c, rfl⟩ σ

/-- Permute the two coordinates together at each label in the ordered coefficient chart. -/
def orderedChartRingRelabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedChartRing S D →+* orderedChartRing S D :=
  (Algebra.TensorProduct.map (AlgHom.id ChartRing ChartRing)
    (relabelOverCoefficients S σ)).toRingHom

@[simp]
theorem orderedChartRingRelabel_input (σ : Equiv.Perm (OrderedLabel.{u} n)) (a : ChartRing) :
    orderedChartRingRelabel S D σ (orderedChartInputHom S D a) = orderedChartInputHom S D a := by
  change Algebra.TensorProduct.map (AlgHom.id ChartRing ChartRing) (relabelOverCoefficients S σ)
    (a ⊗ₜ[Coefficients] (1 : OrderedRing)) = a ⊗ₜ[Coefficients] (1 : OrderedRing)
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]

@[simp]
theorem orderedChartRingRelabel_point (σ : Equiv.Perm (OrderedLabel.{u} n)) (p : OrderedRing) :
    orderedChartRingRelabel S D σ (orderedChartPointHom S D p) =
      orderedChartPointHom S D (rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) p) := by
  change Algebra.TensorProduct.map (AlgHom.id ChartRing ChartRing) (relabelOverCoefficients S σ)
    ((1 : ChartRing) ⊗ₜ[Coefficients] p) =
      (1 : ChartRing) ⊗ₜ[Coefficients] rename (fun v : OrderedLabel.{u} n × Bool ↦ (σ v.1, v.2)) p
  rw [Algebra.TensorProduct.map_tmul, map_one]
  rfl

local notation "RawRing" => orderedChartRing S D
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "reduction" => Ideal.Quotient.mk (nilradical RawRing)

private def reducedOrderedChartRelabelRingHom (σ : Equiv.Perm (OrderedLabel.{u} n)) : ReducedRing →+* ReducedRing :=
  Ideal.Quotient.lift _ ((reduction).comp (orderedChartRingRelabel S D σ)) fun _ h ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr
      ((mem_nilradical.mp h).map (orderedChartRingRelabel S D σ)))

/-- Relabelling on the reduced ordered chart as an algebra over the input chart. -/
def reducedOrderedChartRelabel (σ : Equiv.Perm (OrderedLabel.{u} n)) : ReducedRing →ₐ[ChartRing] ReducedRing where
  __ := reducedOrderedChartRelabelRingHom S D σ
  commutes' a := by
    change reduction (orderedChartRingRelabel S D σ (orderedChartInputHom S D a)) =
      reduction (orderedChartInputHom S D a)
    rw [orderedChartRingRelabel_input]

@[simp]
theorem reducedOrderedChartRelabel_mk (σ : Equiv.Perm (OrderedLabel.{u} n)) (a : RawRing) :
    reducedOrderedChartRelabel S D σ (reduction a) = reduction (orderedChartRingRelabel S D σ a) :=
  rfl

/-- Permute the copies of the tautological family in the labelled chart. -/
def orderedChartLabelledRelabel (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedChartLabelledRing S D →ₐ[ChartRing] orderedChartLabelledRing S D :=
  orderedChartLabelledLift S D (fun i ↦ orderedChartLabelledInclusion S D (σ i))

@[simp]
theorem orderedChartLabelledRelabel_comp_inclusion (σ : Equiv.Perm (OrderedLabel.{u} n)) (i : OrderedLabel.{u} n) :
    (orderedChartLabelledRelabel S D σ).comp (orderedChartLabelledInclusion S D i) =
      orderedChartLabelledInclusion S D (σ i) :=
  orderedChartLabelledLift_comp S D _ i

@[simp]
theorem orderedChartLabelledRelabel_one :
    orderedChartLabelledRelabel S D 1 = AlgHom.id ChartRing _ := by
  apply orderedChartLabelledHom_ext S D
  intro i
  simp only [orderedChartLabelledRelabel_comp_inclusion, Equiv.Perm.one_apply, AlgHom.id_comp]

theorem orderedChartLabelledRelabel_mul (σ τ : Equiv.Perm (OrderedLabel.{u} n)) :
    orderedChartLabelledRelabel S D (σ * τ) =
      (orderedChartLabelledRelabel S D σ).comp (orderedChartLabelledRelabel S D τ) := by
  apply orderedChartLabelledHom_ext S D
  intro i
  simp only [AlgHom.comp_assoc, orderedChartLabelledRelabel_comp_inclusion, Equiv.Perm.mul_apply]

private theorem orderedChartTautologicalQuotientAlgHom_mk_X (hn : 0 < n) (v : OrderedLabel.{u} n × Bool) :
    orderedChartTautologicalQuotientAlgHom S D hn (Ideal.Quotient.mk _ (X v)) =
      reduction (orderedChartPointHom S D (X v)) := by
  change orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ (X v)) = _
  rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, eval₂Hom_X']

/-- The map from the labelled tautological family to the reduced ordered chart is equivariant. -/
theorem orderedChartTautologicalQuotientAlgHom_comp_relabel (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    (orderedChartTautologicalQuotientAlgHom S D hn).comp (orderedChartLabelledRelabel S D σ) =
      (reducedOrderedChartRelabel S D σ).comp (orderedChartTautologicalQuotientAlgHom S D hn) := by
  apply orderedChartLabelledHom_ext S D
  intro i
  rw [AlgHom.comp_assoc, orderedChartLabelledRelabel_comp_inclusion, AlgHom.comp_assoc]
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro v
  cases v <;> change (orderedChartTautologicalQuotientAlgHom S D hn)
      (orderedChartLabelledInclusion S D (σ i) (Ideal.Quotient.mk _ (X _))) =
    (reducedOrderedChartRelabel S D σ) (orderedChartTautologicalQuotientAlgHom S D hn
      (orderedChartLabelledInclusion S D i (Ideal.Quotient.mk _ (X _))))
  all_goals simp only [orderedChartLabelledInclusion_mk, orderedChartLabelRename, rename_X,
    orderedChartTautologicalQuotientAlgHom_mk_X, reducedOrderedChartRelabel_mk,
    orderedChartRingRelabel_point]

/-- A labelled relation vanishing on the reduced ordered chart remains zero after relabelling. -/
theorem orderedChartTautologicalQuotient_relabel_eq_zero (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n))
    {q : orderedChartLabelledRing S D} (h : orderedChartTautologicalQuotientAlgHom S D hn q = 0) :
    orderedChartTautologicalQuotientAlgHom S D hn (orderedChartLabelledRelabel S D σ q) = 0 := by
  change ((orderedChartTautologicalQuotientAlgHom S D hn).comp (orderedChartLabelledRelabel S D σ)) q = 0
  rw [orderedChartTautologicalQuotientAlgHom_comp_relabel, AlgHom.comp_apply, h, map_zero]

private theorem reducedOrderedChartHom_ext (hn : 0 < n) {f g : ReducedRing →ₐ[ChartRing] ReducedRing}
    (h : f.comp (orderedChartTautologicalQuotientAlgHom S D hn) =
      g.comp (orderedChartTautologicalQuotientAlgHom S D hn)) : f = g := by
  apply AlgHom.ext
  intro a
  obtain ⟨q, hq⟩ := orderedChartTautologicalQuotient_surjective S D hn a
  change orderedChartTautologicalQuotientAlgHom S D hn q = a at hq
  rw [← hq]
  exact DFunLike.congr_fun h q

@[simp]
theorem reducedOrderedChartRelabel_one (hn : 0 < n) :
    reducedOrderedChartRelabel S D 1 = AlgHom.id ChartRing ReducedRing := by
  apply reducedOrderedChartHom_ext S D hn
  rw [← orderedChartTautologicalQuotientAlgHom_comp_relabel,
    orderedChartLabelledRelabel_one, AlgHom.comp_id, AlgHom.id_comp]

theorem reducedOrderedChartRelabel_mul (hn : 0 < n) (σ τ : Equiv.Perm (OrderedLabel.{u} n)) :
    reducedOrderedChartRelabel S D (σ * τ) =
      (reducedOrderedChartRelabel S D σ).comp (reducedOrderedChartRelabel S D τ) := by
  apply reducedOrderedChartHom_ext S D hn
  rw [← orderedChartTautologicalQuotientAlgHom_comp_relabel, orderedChartLabelledRelabel_mul,
    ← AlgHom.comp_assoc, orderedChartTautologicalQuotientAlgHom_comp_relabel,
    AlgHom.comp_assoc, orderedChartTautologicalQuotientAlgHom_comp_relabel,
    ← AlgHom.comp_assoc]

/-- The chart algebra automorphism induced by a permutation of the labels. -/
def reducedOrderedChartRelabelEquiv (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n)) :
    ReducedRing ≃ₐ[ChartRing] ReducedRing :=
  AlgEquiv.ofAlgHom (reducedOrderedChartRelabel S D σ) (reducedOrderedChartRelabel S D σ⁻¹)
    (by rw [← reducedOrderedChartRelabel_mul S D hn, mul_inv_cancel, reducedOrderedChartRelabel_one S D hn])
    (by rw [← reducedOrderedChartRelabel_mul S D hn, inv_mul_cancel, reducedOrderedChartRelabel_one S D hn])

@[simp]
theorem reducedOrderedChartRelabelEquiv_apply (hn : 0 < n) (σ : Equiv.Perm (OrderedLabel.{u} n))
    (a : ReducedRing) : reducedOrderedChartRelabelEquiv S D hn σ a = reducedOrderedChartRelabel S D σ a :=
  rfl

end QtSelection.Geometry.MonomialChart.Atlas
