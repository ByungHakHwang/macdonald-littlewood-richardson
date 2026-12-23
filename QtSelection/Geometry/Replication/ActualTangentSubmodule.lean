import QtSelection.Geometry.Replication.GlobalTangent
import QtSelection.Geometry.Replication.ActualMonomialChartTrace
import QtSelection.Geometry.MonomialChart.Atlas.UnionGraph.MixedCoefficients

/-!
# The actual tangent submodule of a monomial union-graph point

On a Ferrers presentation of an affine open of the graph closure, the
derivative of the closed immersion agrees with the three embedded
ideal tangents. Thus a tangent tuple lifts precisely when it is in
this linear map's range.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent RowPolynomials TraceBridge
open QuadraticChart (PlaneVar)

universe u


variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum
local notation "red" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (fstHom K K K)))

/-- The coefficient-field point of the three named diagram ideals. -/
def globalGraphMonomialPoint : Spec (CommRingCat.of K) ⟶ unionGraphAmbient K hn hm hsum :=
  familyTripleToFerrers (S := K) hn hm
    (h.1 ▸ namedDiagramAffineFamily K (D .left))
    (h.2.1 ▸ namedDiagramAffineFamily K (D .right))
    (h.2.2 ▸ namedDiagramAffineFamily K (D .output))

private theorem namedTangentReduction (μ : YoungDiagram) {r : ℕ} (hr : μ.card = r)
    (φ : diagramIdeal K μ →ₗ[Plane K] Plane K ⧸ diagramIdeal K μ) :
    (hr ▸ namedTangentAffineFamily K μ φ : AffineFamily PlaneVar (DualNumber K) r).baseChange
      (fstHom K K K).toRingHom =
      (hr ▸ namedDiagramAffineFamily K μ : AffineFamily PlaneVar K r) := by
  subst r
  exact namedTangentAffineFamily_specialFiber K μ φ

/-- The special fibre of a dual-number tangent point is the monomial triple. -/
theorem globalGraphTangentFamilyPoint_specialFiber (φ : DiagramTangentFamily K D) :
    red ≫ globalGraphTangentFamilyPoint K D hn hm h φ = globalGraphMonomialPoint K D hn hm h := by
  rw [globalGraphTangentFamilyPoint, globalGraphMonomialPoint,
    familyTripleToFerrers_comp_baseChange hn hm (fstHom K K K),
    namedTangentReduction K, namedTangentReduction K, namedTangentReduction K]

private theorem cast_namedTangent_injective (μ : YoungDiagram) {r : ℕ} (hr : μ.card = r) :
    Function.Injective (fun φ ↦
      (hr ▸ namedTangentAffineFamily K μ φ : AffineFamily PlaneVar (DualNumber K) r)) := by
  subst r
  exact namedTangentAffineFamily_injective_at_diagram μ

/-- The ambient three-family construction remembers each ideal tangent. -/
theorem globalGraphTangentFamilyPoint_injective :
    Function.Injective (globalGraphTangentFamilyPoint K D hn hm h) := by
  intro φ ψ he
  rcases familyTripleToFerrers_components_eq (K := K) hn hm he with ⟨hl, hr, ho⟩
  funext i
  cases i
  · exact cast_namedTangent_injective K (D .left) h.1 hl
  · exact cast_namedTangent_injective K (D .right) h.2.1 hr
  · exact cast_namedTangent_injective K (D .output) h.2.2 ho

private theorem familyTriplePoint_eq_namedConstructor {R : Type u} [CommRing R] [Algebra K R]
    (F : AffineFamily PlaneVar R n) (L : AffineFamily PlaneVar R m)
    (H : AffineFamily PlaneVar R (n + m)) :
    familyTriplePoint (S := K) hn hm hsum F L H = familyTripleToFerrers (S := K) hn hm F L H := by
  apply pullback.hom_ext
  · rw [familyTriplePoint_fst, familyTripleToFerrers_fst]
    apply pullback.hom_ext
    · rw [familyInputPair_fst, familyPairToFerrers_fst]
    · rw [familyInputPair_snd, familyPairToFerrers_snd]
  · rw [familyTriplePoint_snd, familyTripleToFerrers_snd]

section Chart

variable {R : Type u} [CommRing R] [Algebra K R]
variable {L : FerrersIndex.{u} n} {M : FerrersIndex.{u} m} {N : FerrersIndex.{u} (n + m)}
variable (f : CoordinateRing K (ferrersWords L) →ₐ[K] R)
variable (g : CoordinateRing K (ferrersWords M) →ₐ[K] R)
variable (k : CoordinateRing K (ferrersWords N) →ₐ[K] R)

private theorem chartTriple_baseChange {A : Type u} [CommRing A] [Algebra K A]
    (b : R →ₐ[K] A) :
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫
        familyTriplePoint (S := K) hn hm hsum (chartAffineFamily f (by simp))
          (chartAffineFamily g (by simp)) (chartAffineFamily k (by simp)) =
      familyTripleToFerrers (S := K) hn hm (chartAffineFamily (b.comp f) (by simp))
        (chartAffineFamily (b.comp g) (by simp)) (chartAffineFamily (b.comp k) (by simp)) := by
  obtain ⟨_, hl⟩ := ferrersWords_hasOne hn L
  obtain ⟨_, hr⟩ := ferrersWords_hasOne hm M
  obtain ⟨_, ho⟩ := ferrersWords_hasOne hsum N
  rw [familyTriplePoint_eq_namedConstructor K hn hm, familyTripleToFerrers_comp_baseChange hn hm,
    chartAffineFamily_comp b f _ hl, chartAffineFamily_comp b g _ hr,
    chartAffineFamily_comp b k _ ho]

private theorem ideal_eq_namedDiagram {ι : Type u} [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ × ℕ} (μ : YoungDiagram) (p : CoordinateRing K w →ₐ[K] K)
    {r : ℕ} (nc : Fintype.card ι = r) (hc : μ.card = r)
    (he : chartAffineFamily p nc = (hc ▸ namedDiagramAffineFamily K μ : AffineFamily PlaneVar K r)) :
    (pointOfHom p).toOperators.ideal = (diagramIdeal K μ).map (namedPlaneEquiv K).toRingHom := by
  cases hc
  exact (congrArg AffineFamily.ideal he).trans (namedDiagramAffineFamily_ideal (R := K) μ)

private theorem dualPointOfDerivation_restrict_at_graph {A : Type u} [CommRing A] [Algebra K A]
    (e : R →ₐ[K] K) (b : A →ₐ[K] R) (d : PointDerivation e) :
    dualPointOfDerivation (e.comp b) (restrictPointDerivation e b d) =
      (dualPointOfDerivation e d).comp b := by
  apply AlgHom.ext
  intro r
  apply TrivSqZeroExt.ext <;> rfl

/-- At a monomial graph chart point, the ideal-coordinate tangent lifts
are precisely the image of its chart derivation map. -/
theorem exists_pointTripleTangentLiftCoordinates_at_chart
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
    [IsOpenImmersion a]
    (ha : a ≫ (G).imageι =
      familyTriplePoint (S := K) hn hm hsum (chartAffineFamily f (ferrersIndex_card n))
        (chartAffineFamily g (ferrersIndex_card m)) (chartAffineFamily k (ferrersIndex_card (n + m))))
    (haBase : a ≫ π = Spec.algebraMap K R)
    (e : R →ₐ[K] K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h) :
    ∃ (hIL : (pointOfHom (e.comp f)).toOperators.ideal =
        (diagramIdeal K (D .left)).map (namedPlaneEquiv K).toRingHom)
      (hIR : (pointOfHom (e.comp g)).toOperators.ideal =
        (diagramIdeal K (D .right)).map (namedPlaneEquiv K).toRingHom)
      (hIO : (pointOfHom (e.comp k)).toOperators.ideal =
        (diagramIdeal K (D .output)).map (namedPlaneEquiv K).toRingHom),
      let t := pointTripleTangentEquiv K D (e.comp f) (e.comp g) (e.comp k) hIL hIR hIO
      ∀ φ, (∃ d : PointDerivation e, t (unionGraphChartTangentMap f g k e d) = φ) ↔
        GlobalGraphTangentLifts K D hn hm h φ := by
  have heTriple :
      familyTripleToFerrers (S := K) hn hm (chartAffineFamily (e.comp f) (ferrersIndex_card n))
        (chartAffineFamily (e.comp g) (ferrersIndex_card m)) (chartAffineFamily (e.comp k) (ferrersIndex_card (n + m))) =
      globalGraphMonomialPoint K D hn hm h := by
    rw [← chartTriple_baseChange K hn hm f g k e, ← ha]
    exact he
  have heTriple' := heTriple
  rw [globalGraphMonomialPoint] at heTriple'
  obtain ⟨heL, heR, heO⟩ := familyTripleToFerrers_components_eq (K := K) hn hm heTriple'
  have hIL := ideal_eq_namedDiagram K (D .left) (e.comp f) (ferrersIndex_card n) h.1 heL
  have hIR := ideal_eq_namedDiagram K (D .right) (e.comp g) (ferrersIndex_card m) h.2.1 heR
  have hIO := ideal_eq_namedDiagram K (D .output) (e.comp k) (ferrersIndex_card (n + m)) h.2.2 heO
  let t := pointTripleTangentEquiv K D (e.comp f) (e.comp g) (e.comp k) hIL hIR hIO
  let F : PointDerivation e →ₗ[K] DiagramTangentFamily K D :=
    t.toLinearMap.comp (unionGraphChartTangentMap f g k e)
  have hLift (d : PointDerivation e) :
      Spec.map (CommRingCat.ofHom (dualPointOfDerivation e d).toRingHom) ≫ a ≫ (G).imageι =
        globalGraphTangentFamilyPoint K D hn hm h (F d) := by
    rw [ha, chartTriple_baseChange K hn hm f g k, globalGraphTangentFamilyPoint]
    rw [← dualPointOfDerivation_restrict_at_graph K e f d,
      ← dualPointOfDerivation_restrict_at_graph K e g d,
      ← dualPointOfDerivation_restrict_at_graph K e k d]
    rw [chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .left) (e.comp f) hIL
        (restrictPointDerivation e f d) (ferrersIndex_card n) h.1,
      chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .right) (e.comp g) hIR
        (restrictPointDerivation e g d) (ferrersIndex_card m) h.2.1,
      chartAffineFamily_dualPointOfDerivation_eq_namedTangent (D .output) (e.comp k) hIO
        (restrictPointDerivation e k d) (ferrersIndex_card (n + m)) h.2.2]
    rfl
  refine ⟨hIL, hIR, hIO, fun φ ↦ ?_⟩
  change (∃ d : PointDerivation e, F d = φ) ↔ GlobalGraphTangentLifts K D hn hm h φ
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom (dualPointOfDerivation e d).toRingHom) ≫ a,
      (Category.assoc _ _ _).trans (hLift d)⟩
  · rintro ⟨p, hp⟩
    have hpBase : p ≫ π = Spec.algebraMap K (DualNumber K) := by
      unfold globalUnionGraphClosureToBase
      rw [← Category.assoc, hp, globalGraphTangentFamilyPoint, familyTripleToFerrers_snd_assoc,
        familyToFerrers_over_base]
    have hpRed : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a = red ≫ p := by
      apply (cancel_mono (G).imageι).mp
      rw [Category.assoc, Category.assoc, hp, he, globalGraphTangentFamilyPoint_specialFiber]
    obtain ⟨b, ⟨hb, hbRed⟩, _⟩ :=
      existsUnique_dualNumber_affineChartLift_reduces π a haBase p hpBase e hpRed
    let d := dualPointDerivation e b hbRed
    have hd := hLift d
    change Spec.map (CommRingCat.ofHom (dualPointOfDerivation e (dualPointDerivation e b hbRed)).toRingHom) ≫
      a ≫ (G).imageι = globalGraphTangentFamilyPoint K D hn hm h (F d) at hd
    rw [dualPointOfDerivation_dualPointDerivation, ← Category.assoc, hb, hp] at hd
    exact ⟨d, globalGraphTangentFamilyPoint_injective K D hn hm h hd.symm⟩

/-- The tangent tuples that lift to the actual graph are exactly the range of
the chart derivative, transported to the three indexed diagram ideals. -/
theorem exists_range_globalGraphTangentLifts_at_chart
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
    [IsOpenImmersion a]
    (ha : a ≫ (G).imageι =
      familyTriplePoint (S := K) hn hm hsum (chartAffineFamily f (ferrersIndex_card n))
        (chartAffineFamily g (ferrersIndex_card m)) (chartAffineFamily k (ferrersIndex_card (n + m))))
    (haBase : a ≫ π = Spec.algebraMap K R)
    (e : R →ₐ[K] K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h) :
    ∃ F : PointDerivation e →ₗ[K] DiagramTangentFamily K D,
      Function.Injective F ∧ ∀ φ, φ ∈ LinearMap.range F ↔ GlobalGraphTangentLifts K D hn hm h φ := by
  obtain ⟨hIL, hIR, hIO, hRange⟩ :=
    exists_pointTripleTangentLiftCoordinates_at_chart K D hn hm h f g k a ha haBase e he
  let t := pointTripleTangentEquiv K D (e.comp f) (e.comp g) (e.comp k) hIL hIR hIO
  exact ⟨t.toLinearMap.comp (unionGraphChartTangentMap f g k e),
    t.injective.comp (unionGraphChartTangentMap_injective hn hm hsum f g k e a ha), hRange⟩

end Chart

/-- The actual tangent space of a smooth monomial graph point is a linear
submodule of the three indexed diagram tangents with the expected dimension. -/
theorem exists_globalGraphTangentSubmodule_of_smooth [IsAlgClosed K]
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hzFactor : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hzSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    ∃ V : Submodule K (DiagramTangentFamily K D),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
        Module.finrank K V = 2 * (n + m) := by
  obtain ⟨R, A, a, L, M, N, f, g, k, haOpen, hStd, _, hzIn, haBase, ha⟩ :=
    exists_standardSmoothFerrersChart_at_point K hn hm hsum _ hzSmooth
  let : Algebra K R := A
  let : IsOpenImmersion a := haOpen
  let : Algebra.IsStandardSmooth K R := hStd
  have hzBase : z ≫ π = Spec.algebraMap K K := by
    unfold globalUnionGraphClosureToBase
    rw [← Category.assoc, hzFactor, globalGraphMonomialPoint, familyTripleToFerrers_snd_assoc,
      familyToFerrers_over_base]
  have hzRange : Set.range z ⊆ Set.range a := by
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim (default : PrimeSpectrum K) x ▸ hzIn
  let v := IsOpenImmersion.lift a z hzRange
  have hv : v ≫ a = z := IsOpenImmersion.lift_fac a z hzRange
  have hvBase : v ≫ Spec.algebraMap K R = Spec.algebraMap K K := by
    rw [← haBase, ← Category.assoc, hv, hzBase]
  let e0 := Spec.homEquivAlgHom (R := K) (A := R) (B := K)
  let e := e0 ⟨v, hvBase⟩
  have he : Spec.map (CommRingCat.ofHom (R := R) (S := K) e.toRingHom) = v :=
    congrArg Subtype.val (e0.symm_apply_apply ⟨v, hvBase⟩)
  have he' : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h := by
    rw [← Category.assoc, he, hv, hzFactor]
  obtain ⟨F, hF, hRange⟩ := exists_range_globalGraphTangentLifts_at_chart K D hn hm h
    f g k a ha haBase e he'
  let : Nontrivial R := ⟨⟨0, 1, by
    intro hz
    exact zero_ne_one (by simpa only [map_zero, map_one] using congrArg e hz)⟩⟩
  refine ⟨LinearMap.range F, hRange, (LinearMap.finrank_range_of_inj hF).trans ?_⟩
  exact (finrank_pointedDerivations_eq_finrank_kaehlerDifferential_of_isStandardSmooth e).trans
    (finrank_kaehlerDifferential_unionGraphClosure_chart hn hm hsum a f g k ha)

end QtSelection.Geometry.Replication
