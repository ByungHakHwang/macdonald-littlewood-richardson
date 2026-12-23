import QtSelection.Geometry.Character.PointConormalCotangent
import QtSelection.Geometry.Character.MonomialTripleChartPoint

/-!
# The actual conormal at a smooth monomial graph point

A smooth affine quotient of a neighborhood in the triple Hilbert chart
computes the conormal fiber. Its dual description uses the quotient by
the genuine union-graph tangent lifts in the three monomial ideal tangents.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication TraceBridge
open Algebra.TensorProduct
open RowPolynomials (namedPlaneEquiv)

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 4

section Transport

variable {K A B C : Type u} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

/-- First-factor inclusion in a triple tensor product. -/
abbrev hilbertTripleChartLeft : A →ₐ[K] ((A ⊗[K] B) ⊗[K] C) :=
  includeLeft.comp (includeLeft : A →ₐ[K] A ⊗[K] B)

/-- Second-factor inclusion in a triple tensor product. -/
abbrev hilbertTripleChartRight : B →ₐ[K] ((A ⊗[K] B) ⊗[K] C) :=
  includeLeft.comp (includeRight : B →ₐ[K] A ⊗[K] B)

/-- Third-factor inclusion in a triple tensor product. -/
abbrev hilbertTripleChartOutput : C →ₐ[K] ((A ⊗[K] B) ⊗[K] C) :=
  includeRight

private def triplePointDerivationEquiv (p : ((A ⊗[K] B) ⊗[K] C) →ₐ[K] K) :
    PointDerivation p ≃ₗ[K]
      (PointDerivation (p.comp hilbertTripleChartLeft) ×
        PointDerivation (p.comp hilbertTripleChartRight)) ×
          PointDerivation (p.comp hilbertTripleChartOutput) :=
  (tensorPointDerivationEquiv p).trans
    ((tensorPointDerivationEquiv (p.comp includeLeft)).prodCongr (LinearEquiv.refl _ _))

@[simp] private theorem triplePointDerivationEquiv_apply
    (p : ((A ⊗[K] B) ⊗[K] C) →ₐ[K] K) (D : PointDerivation p) :
    triplePointDerivationEquiv p D =
      ((restrictPointDerivation p hilbertTripleChartLeft D,
        restrictPointDerivation p hilbertTripleChartRight D),
        restrictPointDerivation p hilbertTripleChartOutput D) := rfl

private theorem pointedDerivationEquivOfSpecOpen_apply
    (p : A →ₐ[K] B) (e : B →ₐ[K] K)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom))]
    (D : PointDerivation e) (x : A) :
    pointedDerivationEquivOfSpecOpen p e D x = D (p x) := by
  unfold pointedDerivationEquivOfSpecOpen
  rw [pointedDerivationEquivOfFormallyEtale_apply]
  rfl

variable {T R : Type u} [CommRing T] [CommRing R] [Algebra K T] [Algebra K R]
  (p : ((A ⊗[K] B) ⊗[K] C) →ₐ[K] T) (q : T →ₐ[K] R) (e : R →ₐ[K] K)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom p.toRingHom))]

private def ambientPointDerivationEquiv :
    PointDerivation (e.comp q) ≃ₗ[K]
      (PointDerivation (e.comp ((q.comp p).comp hilbertTripleChartLeft)) ×
        PointDerivation (e.comp ((q.comp p).comp hilbertTripleChartRight))) ×
      PointDerivation (e.comp ((q.comp p).comp hilbertTripleChartOutput)) :=
  (pointedDerivationEquivOfSpecOpen p (e.comp q)).trans
    (triplePointDerivationEquiv ((e.comp q).comp p))

private theorem ambientPointDerivationEquiv_restrict (d : PointDerivation e) :
    ambientPointDerivationEquiv p q e (restrictPointDerivation e q d) =
      ((restrictPointDerivation e ((q.comp p).comp hilbertTripleChartLeft) d,
        restrictPointDerivation e ((q.comp p).comp hilbertTripleChartRight) d),
      restrictPointDerivation e ((q.comp p).comp hilbertTripleChartOutput) d) := by
  rw [ambientPointDerivationEquiv, LinearEquiv.trans_apply, triplePointDerivationEquiv_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    apply DFunLike.ext <;> intro x <;>
    simp only [restrictPointDerivation_apply, pointedDerivationEquivOfSpecOpen_apply,
      AlgHom.comp_apply]

end Transport

section QuotientTransport

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (t : V ≃ₗ[K] W) (U : Submodule K V)

private def quotientTransport : (V ⧸ U) ≃ₗ[K] (W ⧸ U.map t.toLinearMap) := by
  let f := (U.map t.toLinearMap).mkQ.comp t.toLinearMap
  have hker : f.ker = U := by
    dsimp [f]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq_of_injective t.injective]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivOfSurjective ((U.map t.toLinearMap).mkQ_surjective.comp t.surjective))

@[simp] private theorem quotientTransport_mk (v : V) :
    quotientTransport t U (U.mkQ v) = (U.map t.toLinearMap).mkQ (t v) :=
  rfl

end QuotientTransport

section PointTransport

variable {K T R W : Type*} [Field K] [CommRing T] [CommRing R]
  [Algebra K T] [Algebra K R] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (q : T →ₐ[K] R) (hq : Function.Surjective q) (e : R →ₐ[K] K)
  [Algebra.FormallySmooth K T] [Algebra.FormallySmooth K R]
  (τ : PointDerivation (e.comp q) ≃ₗ[K] W)

private def transportedConormal :
    PointConormalFiber q e ≃ₗ[K]
      Module.Dual K (W ⧸ (restrictPointDerivation e q).range.map τ.toLinearMap) := by
  letI : FiniteDimensional K (PointDerivation (e.comp q)) := τ.symm.finiteDimensional
  letI : FiniteDimensional K (Module.Dual K (PointConormalFiber q e)) :=
    FiniteDimensional.of_surjective (pointConormalPairing q e) (pointConormalPairing_surjective q hq e)
  letI : FiniteDimensional K (PointConormalFiber q e) :=
    (Module.finite_dual_iff K).mp ‹FiniteDimensional K (Module.Dual K (PointConormalFiber q e))›
  exact (conormalFiberEquivNormalTangentDual q hq e).trans
    (quotientTransport τ (restrictPointDerivation e q).range).symm.dualMap

private theorem transportedConormal_apply
    (d : PointDerivation (e.comp q)) (s : K) (x : RingHom.ker q.toRingHom) :
    let : Algebra T K := (e.comp q).toRingHom.toAlgebra
    transportedConormal q hq e τ (s ⊗ₜ[T] x)
      (((restrictPointDerivation e q).range.map τ.toLinearMap).mkQ (τ d)) = s * d x := by
  let : Algebra T K := (e.comp q).toRingHom.toAlgebra
  let : FiniteDimensional K (PointDerivation (e.comp q)) := τ.symm.finiteDimensional
  let : FiniteDimensional K (Module.Dual K (PointConormalFiber q e)) :=
    FiniteDimensional.of_surjective (pointConormalPairing q e) (pointConormalPairing_surjective q hq e)
  let : FiniteDimensional K (PointConormalFiber q e) :=
    (Module.finite_dual_iff K).mp ‹FiniteDimensional K (Module.Dual K (PointConormalFiber q e))›
  let U := (restrictPointDerivation e q).range
  let E := quotientTransport τ U
  change conormalFiberEquivNormalTangentDual q hq e (s ⊗ₜ[T] x)
    (E.symm ((U.map τ.toLinearMap).mkQ (τ d))) = s * d x
  rw [show E.symm ((U.map τ.toLinearMap).mkQ (τ d)) = U.mkQ d from
    E.symm_apply_apply (U.mkQ d), conormalFiberEquivNormalTangentDual_tmul_mk]

end PointTransport

section Actual

variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
  (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)
  {L : FerrersIndex.{u} n} {M : FerrersIndex.{u} m} {N : FerrersIndex.{u} (n + m)}
  {T R : Type u} [CommRing T] [CommRing R] [Algebra K T] [Algebra K R]

local notation "C₁" => CoordinateRing K (ferrersWords L)
local notation "C₂" => CoordinateRing K (ferrersWords M)
local notation "C₃" => CoordinateRing K (ferrersWords N)
local notation "P" => TripleChartRing K L M N
local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum

variable (p : TripleChartRing K L M N →ₐ[K] T) (q : T →ₐ[K] R) (e : R →ₐ[K] K)

variable [IsOpenImmersion
  (Spec.map (CommRingCat.ofHom (R := TripleChartRing K L M N) (S := T)
    (AlgHom.toRingHom (R := K) p)))]

local notation "f₁" => (AlgHom.comp (q.comp p) (hilbertTripleChartLeft : C₁ →ₐ[K] P))
local notation "f₂" => (AlgHom.comp (q.comp p) (hilbertTripleChartRight : C₂ →ₐ[K] P))
local notation "f₃" => (AlgHom.comp (q.comp p) (hilbertTripleChartOutput : C₃ →ₐ[K] P))

set_option maxHeartbeats 1200000 in
private theorem ambientPointDerivationEquiv_specMap
    (hIL : (pointOfHom (e.comp f₁)).toOperators.ideal =
      (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
    (hIR : (pointOfHom (e.comp f₂)).toOperators.ideal =
      (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
    (hIO : (pointOfHom (e.comp f₃)).toOperators.ideal =
      (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom)
    (d : PointDerivation (e.comp q)) :
    Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartTripleInclusion K L M N hn hm hsum =
      globalGraphTangentFamilyPoint K D hn hm h
        (pointTripleTangentEquiv K D (e.comp f₁) (e.comp f₂) (e.comp f₃) hIL hIR hIO
          (ambientPointDerivationEquiv p q e d)) := by
  let g := (dualPointOfDerivation (e.comp q) d).comp p
  let td := ambientPointDerivationEquiv p q e d
  have h₁ : g.comp (hilbertTripleChartLeft : C₁ →ₐ[K] P) =
      dualPointOfDerivation (e.comp f₁) td.1.1 := by
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · change d (p (hilbertTripleChartLeft x)) = td.1.1 x
      simp only [td, ambientPointDerivationEquiv, LinearEquiv.trans_apply,
        triplePointDerivationEquiv_apply, restrictPointDerivation_apply,
        pointedDerivationEquivOfSpecOpen_apply, hilbertTripleChartLeft]
  have h₂ : g.comp (hilbertTripleChartRight : C₂ →ₐ[K] P) =
      dualPointOfDerivation (e.comp f₂) td.1.2 := by
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · change d (p (hilbertTripleChartRight x)) = td.1.2 x
      simp only [td, ambientPointDerivationEquiv, LinearEquiv.trans_apply,
        triplePointDerivationEquiv_apply, restrictPointDerivation_apply,
        pointedDerivationEquivOfSpecOpen_apply, hilbertTripleChartRight]
  have h₃ : g.comp (hilbertTripleChartOutput : C₃ →ₐ[K] P) =
      dualPointOfDerivation (e.comp f₃) td.2 := by
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext
    · rfl
    · change d (p (hilbertTripleChartOutput x)) = td.2 x
      simp only [td, ambientPointDerivationEquiv, LinearEquiv.trans_apply,
        triplePointDerivationEquiv_apply, restrictPointDerivation_apply,
        pointedDerivationEquivOfSpecOpen_apply]
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom g.toRingHom) ≫
    chartTripleInclusion K L M N hn hm hsum = _
  rw [specMap_chartTripleInclusion]
  change familyTriplePoint (S := K) hn hm hsum
    (chartAffineFamily (g.comp hilbertTripleChartLeft) (Replication.ferrersIndex_card n))
    (chartAffineFamily (g.comp hilbertTripleChartRight) (Replication.ferrersIndex_card m))
    (chartAffineFamily (g.comp hilbertTripleChartOutput) (Replication.ferrersIndex_card (n + m))) = _
  rw [h₁, h₂, h₃, familyTriplePoint_eq_familyTripleToFerrers,
    chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .left) (e.comp f₁) hIL td.1.1
      (Replication.ferrersIndex_card n) h.1,
    chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .right) (e.comp f₂) hIR td.1.2
      (Replication.ferrersIndex_card m) h.2.1,
    chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .output) (e.comp f₃) hIO td.2
      (Replication.ferrersIndex_card (n + m)) h.2.2]
  rfl

set_option maxHeartbeats 0 in
private theorem exists_transport_actualTangent
    (a : Spec (CommRingCat.of R) ⟶ Γ) [IsOpenImmersion a]
    (ha : a ≫ (G).imageι = familyTriplePoint (S := K) hn hm hsum
      (chartAffineFamily f₁ (Replication.ferrersIndex_card n)) (chartAffineFamily f₂ (Replication.ferrersIndex_card m))
      (chartAffineFamily f₃ (Replication.ferrersIndex_card (n + m))))
    (haBase : a ≫ π = Spec.algebraMap K R)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h) :
    ∃ τ : PointDerivation (e.comp q) ≃ₗ[K] DiagramTangentFamily K D,
      (∀ φ, φ ∈ (restrictPointDerivation e q).range.map τ.toLinearMap ↔
        GlobalGraphTangentLifts K D hn hm h φ) ∧
      ∀ d : PointDerivation (e.comp q),
        Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫
          Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartTripleInclusion K L M N hn hm hsum =
          globalGraphTangentFamilyPoint K D hn hm h (τ d) := by
  obtain ⟨hIL, hIR, hIO, hRange⟩ :=
    exists_pointTripleTangentLiftCoordinates_at_chart K D hn hm h f₁ f₂ f₃ a ha haBase e he
  let t := pointTripleTangentEquiv K D (e.comp f₁) (e.comp f₂) (e.comp f₃) hIL hIR hIO
  let τ := (ambientPointDerivationEquiv p q e).trans t
  let U := (restrictPointDerivation e q).range
  have hV (φ : DiagramTangentFamily K D) :
      φ ∈ U.map τ.toLinearMap ↔ GlobalGraphTangentLifts K D hn hm h φ := by
    change (∃ v ∈ U, τ v = φ) ↔ _
    rw [← hRange φ]
    constructor
    · rintro ⟨v, ⟨d, rfl⟩, hd⟩
      exact ⟨d, (congrArg t (ambientPointDerivationEquiv_restrict p q e d).symm).trans hd⟩
    · rintro ⟨d, hd⟩
      exact ⟨restrictPointDerivation e q d, ⟨d, rfl⟩,
        (congrArg t (ambientPointDerivationEquiv_restrict p q e d)).trans hd⟩
  exact ⟨τ, hV, ambientPointDerivationEquiv_specMap K D hn hm h p q e hIL hIR hIO⟩

set_option maxHeartbeats 0 in
/-- On an explicitly presented smooth affine quotient of a neighborhood in the
triple Hilbert chart, the fiber of its defining ideal is the dual of the
quotient by actual monomial graph tangents. Evaluation is on the defining
ideal after applying the ambient tangent equivalence. -/
theorem exists_actualPointConormalEquiv_geometric
    (hq : Function.Surjective q) [Algebra.FormallySmooth K T] [Algebra.FormallySmooth K R]
    (a : Spec (CommRingCat.of R) ⟶ Γ) [IsOpenImmersion a]
    (ha : a ≫ (G).imageι = familyTriplePoint (S := K) hn hm hsum
      (chartAffineFamily f₁ (Replication.ferrersIndex_card n)) (chartAffineFamily f₂ (Replication.ferrersIndex_card m))
      (chartAffineFamily f₃ (Replication.ferrersIndex_card (n + m))))
    (haBase : a ≫ π = Spec.algebraMap K R)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h) :
    ∃ (V : Submodule K (DiagramTangentFamily K D))
      (τ : PointDerivation (e.comp q) ≃ₗ[K] DiagramTangentFamily K D)
      (c : PointConormalFiber q e ≃ₗ[K] Module.Dual K (DiagramTangentFamily K D ⧸ V)),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      (∀ d : PointDerivation (e.comp q),
        Spec.map (CommRingCat.ofHom (dualPointOfDerivation (e.comp q) d).toRingHom) ≫
          Spec.map (CommRingCat.ofHom p.toRingHom) ≫ chartTripleInclusion K L M N hn hm hsum =
          globalGraphTangentFamilyPoint K D hn hm h (τ d)) ∧
      ∀ (d : PointDerivation (e.comp q)) (s : K) (x : RingHom.ker q.toRingHom),
        let : Algebra T K := (e.comp q).toRingHom.toAlgebra
        c (s ⊗ₜ[T] x) (V.mkQ (τ d)) = s * d x := by
  obtain ⟨τ, hV, hτ⟩ := exists_transport_actualTangent K D hn hm h p q e a ha haBase he
  let hFinite (i : Role) := finiteDimensional_monomialTangent K (D i)
  let : FiniteDimensional K (DiagramTangentFamily K D) := Module.Finite.pi
  exact ⟨(restrictPointDerivation e q).range.map τ.toLinearMap, τ,
    transportedConormal q hq e τ, hV, hτ, transportedConormal_apply q hq e τ⟩

end Actual

end QtSelection.Geometry.Character
