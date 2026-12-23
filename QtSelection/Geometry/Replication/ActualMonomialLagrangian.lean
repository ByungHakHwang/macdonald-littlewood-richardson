import QtSelection.Geometry.Replication.ActualTangentSubmodule

/-!
# The monomial tangent of the smooth union graph is Lagrangian

The pairing on point derivations agrees with the monomial trace pairing.
The actual embedded graph tangent has half the ambient dimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Replication

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent RowPolynomials TraceBridge

universe u


variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (h : GraphDiagramSizes D n m)

local notation "hsum" => Nat.add_pos_left hn m
local notation "G" => globalUnionGraphMap K hn hm hsum
local notation "Γ" => globalUnionGraphClosure K hn hm hsum
local notation "π" => globalUnionGraphClosureToBase K hn hm hsum

private abbrev roleTangent (i : Role) :=
  diagramIdeal K (D i) →ₗ[Plane K] Plane K ⧸ diagramIdeal K (D i)

private theorem monomialTangent_range_eq_orthogonal_of_isotropic
    (hs : GraphDiagramSizes D n m) (V : Submodule K (DiagramTangentFamily K D))
    (hIso : V ≤ (familyTraceForm K D (roleTraceSign K)).orthogonal V)
    (hr : Module.finrank K V = 2 * (n + m)) :
    V = (familyTraceForm K D (roleTraceSign K)).orthogonal V := by
  let hFinite (i : Role) := finiteDimensional_monomialTangent K (D i)
  let hFree (i : Role) := Module.Free.of_divisionRing K (roleTangent K D i)
  let hDim : FiniteDimensional K (DiagramTangentFamily K D) := Module.Finite.pi
  refine eq_orthogonal_of_le_of_finrank_half (K := K) (V := DiagramTangentFamily K D) (familyTraceForm K D (roleTraceSign K))
    (familyTraceForm_nondegenerate K D _ (roleTraceSign_ne_zero K)) V hIso ?_
  rw [hr, Module.finrank_pi_fintype]
  simp only [finrank_monomialTangent]
  change 2 * (2 * (n + m)) = ∑ i ∈ Role.all, 2 * (D i).card
  rw [Role.all, Finset.sum_insert (by decide : Role.left ∉ {Role.right, Role.output}),
    Finset.sum_insert (by decide : Role.right ∉ ({Role.output} : Finset Role)), Finset.sum_singleton,
    hs.1, hs.2.1, hs.2.2]
  omega

section SmoothChart

variable {R : Type u} [CommRing R] [Algebra K R]
variable {L : FerrersIndex.{u} n} {M : FerrersIndex.{u} m} {N : FerrersIndex.{u} (n + m)}
variable (f : CoordinateRing K (ferrersWords L) →ₐ[K] R)
variable (g : CoordinateRing K (ferrersWords M) →ₐ[K] R)
variable (k : CoordinateRing K (ferrersWords N) →ₐ[K] R)

private theorem pairing_eq_zero_of_globalGraphTangentLifts_at_chart
    [IsAlgClosed K] [Algebra.IsStandardSmooth K R]
    (a : Spec (CommRingCat.of R) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))
    [IsOpenImmersion a]
    (ha : a ≫ (G).imageι =
      familyTriplePoint (S := K) hn hm hsum (chartAffineFamily f (ferrersIndex_card n))
        (chartAffineFamily g (ferrersIndex_card m)) (chartAffineFamily k (ferrersIndex_card (n + m))))
    (haBase : a ≫ π = Spec.algebraMap K R)
    (e : R →ₐ[K] K)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h)
    (φ ψ : DiagramTangentFamily K D)
    (hφ : GlobalGraphTangentLifts K D hn hm h φ)
    (hψ : GlobalGraphTangentLifts K D hn hm h ψ) :
    familyTraceForm K D (roleTraceSign K) φ ψ = 0 := by
  obtain ⟨hIL, hIR, hIO, hRange⟩ :=
    exists_pointTripleTangentLiftCoordinates_at_chart K D hn hm h f g k a ha haBase e he
  obtain ⟨d, rfl⟩ := (hRange φ).mpr hφ
  obtain ⟨d', rfl⟩ := (hRange ψ).mpr hψ
  let : IsReduced R := isReduced_of_isStandardSmooth K R
  exact monomialPairing_onChartDirections_eq_zero K D hn hm f g k a ha e hIL hIR hIO d d'

end SmoothChart

/-- The actual tangent at a smooth monomial point of the graph closure is
self-orthogonal for the signed trace form on the three diagram tangents. -/
theorem exists_lagrangian_globalGraphTangentSubmodule_of_smooth [IsAlgClosed K]
    (z : Spec (CommRingCat.of K) ⟶ Γ)
    (hzFactor : z ≫ (G).imageι = globalGraphMonomialPoint K D hn hm h)
    (hzSmooth : z (default : PrimeSpectrum K) ∈ (π).smoothLocus) :
    ∃ V : Submodule K (DiagramTangentFamily K D),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
        Module.finrank K V = 2 * (n + m) ∧
        V = (familyTraceForm K D (roleTraceSign K)).orthogonal V := by
  obtain ⟨V, hV, hRank⟩ :=
    exists_globalGraphTangentSubmodule_of_smooth K D hn hm h z hzFactor hzSmooth
  have hzBase : z ≫ π = Spec.algebraMap K K := by
    unfold globalUnionGraphClosureToBase
    rw [← Category.assoc, hzFactor, globalGraphMonomialPoint, familyTripleToFerrers_snd_assoc,
      familyToFerrers_over_base]
  obtain ⟨R, A, a, L, M, N, f, g, k, e, haOpen, hStd, hza, ha, _⟩ :=
    exists_lagrangian_tangentPresentation_at_smoothPoint hn hm hsum z hzBase hzSmooth
  let : Algebra K R := A
  let : IsOpenImmersion a := haOpen
  let : Algebra.IsStandardSmooth K R := hStd
  have haBase : a ≫ π = Spec.algebraMap K R := by
    unfold globalUnionGraphClosureToBase
    rw [← Category.assoc, ha, ← Category.assoc, familyTriplePoint_snd, familyToFerrers_over_base]
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ a ≫ (G).imageι =
      globalGraphMonomialPoint K D hn hm h := by
    rw [← Category.assoc, hza, hzFactor]
  have hIso : V ≤ (familyTraceForm K D (roleTraceSign K)).orthogonal V := by
    intro ψ hψ
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro φ hφ
    exact pairing_eq_zero_of_globalGraphTangentLifts_at_chart K D hn hm h
      f g k a ha haBase e he φ ψ ((hV φ).mp hφ) ((hV ψ).mp hψ)
  exact ⟨V, hV, hRank, monomialTangent_range_eq_orthogonal_of_isotropic K D h V hIso hRank⟩

end QtSelection.Geometry.Replication
