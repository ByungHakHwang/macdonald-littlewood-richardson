import QtSelection.Geometry.Character.ActualGraphMatchingGerm
import QtSelection.Geometry.Character.ActualGraphWeightedEuler
import QtSelection.Geometry.Character.OrderedMatchingStalkWeightedFrame
import QtSelection.Geometry.Character.TripleChartMatching

/-!
# The ordered matching sign module on the actual ambient stalk

The Ferrers-chart stalk comparison transports the ordered matching sign
module and its determinant weight to the geometric ambient local ring.
-/

noncomputable section

-- The unused section variable check searches each proof term without a
-- cache. It is a large part of the elaboration time of this module.
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable MonomialTangent Replication QtSelection.Macdonald

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 1024
set_option quotPrecheck false

section Transport

variable {S T : Type u} [CommRing S] [CommRing T]
variable (e : S ≃+* T) (σ : S ≃+* S)

local notation "ρ" => e.symm.trans (σ.trans e)
local notation "res" => ModuleCat.restrictScalars e.toRingHom
local notation "twistS" => ModuleCat.restrictScalars σ.toRingHom
local notation "twistT" => ModuleCat.restrictScalars (RingEquiv.toRingHom ρ)

/-- Transport an action semilinear for the conjugate automorphism along a
local ring comparison. The operator on elements is the original one. -/
def restrictConjugateSemilinear {M : ModuleCat.{u} T} (g : M ⟶ (twistT).obj M) :
    (res).obj M ⟶ (twistS).obj ((res).obj M) := by
  let k := e.toRingHom.comp σ.toRingHom
  have hk : k = (RingEquiv.toRingHom ρ).comp e.toRingHom := by
    ext s
    change e (σ s) = e (σ (e.symm (e s)))
    rw [RingEquiv.symm_apply_apply]
  let i := ModuleCat.restrictScalarsComp'App e.toRingHom (RingEquiv.toRingHom ρ) k hk M
  let j := ModuleCat.restrictScalarsComp'App σ.toRingHom e.toRingHom k rfl M
  exact (res).map g ≫ i.inv ≫ j.hom

@[simp]
theorem restrictConjugateSemilinear_apply {M : ModuleCat.{u} T} (g : M ⟶ (twistT).obj M)
    (x : (res).obj M) : restrictConjugateSemilinear e σ g x = g x := rfl

private def quotientRestrictIso (I : Ideal S) (J : Ideal T) (hJ : J = I.map e.toRingHom) :
    ModuleCat.of S (S ⧸ I) ≅ (res).obj (ModuleCat.of T (T ⧸ J)) :=
  let q := Ideal.quotientEquiv I J e hJ
  (show (S ⧸ I) ≃ₗ[S] (res).obj (ModuleCat.of T (T ⧸ J)) from
    { q.toAddEquiv with
      map_smul' := fun s x ↦ by
        change q (Ideal.Quotient.mk I s * x) = Ideal.Quotient.mk J (e s) * q x
        rw [map_mul, Ideal.quotientEquiv_mk] }).toModuleIso

private theorem exists_restrictedQuotientFrame {M : ModuleCat.{u} T} (g : M ⟶ (twistT).obj M)
    (I : Ideal S) (J : Ideal T) (hJ : J = I.map e.toRingHom)
    (i : M ≅ ModuleCat.of T (T ⧸ J)) (w : S) {v : T} (hv : e w = v)
    (hw : g (i.inv (1 : T ⧸ J)) = v • i.inv (1 : T ⧸ J)) :
    ∃ i' : (res).obj M ≅ ModuleCat.of S (S ⧸ I),
      (i'.inv ≫ restrictConjugateSemilinear e σ g ≫ (twistS).map i'.hom)
        (1 : S ⧸ I) = Ideal.Quotient.mk I w := by
  subst hv
  let q := quotientRestrictIso e I J hJ
  refine ⟨(res).mapIso i ≪≫ q.symm, ?_⟩
  change q.inv (i.hom (g (i.inv (q.hom 1)))) = _
  have hq : q.hom (1 : S ⧸ I) = (1 : T ⧸ J) := (Ideal.quotientEquiv I J e hJ).map_one
  rw [hq, hw, map_smul]
  rw [ModuleCat.hom_inv_apply]
  change q.inv (Ideal.Quotient.mk J (e w) * (1 : T ⧸ J)) = _
  rw [mul_one]
  exact Ideal.quotientEquiv_symm_mk I J e hJ (e w) |>.trans
    (congrArg (Ideal.Quotient.mk I) (e.symm_apply_apply w))

end Transport

section Chart

variable (K : Type u) [Field K] {n m : ℕ}
variable (L : FerrersIndex.{u} n) (M : FerrersIndex.{u} m) (N : FerrersIndex.{u} (n + m))
variable (hn : 0 < n) (hm : 0 < m)

local notation "R" => TripleChartRing K L M N
local notation "hsum" => Nat.add_pos_left hn m
local notation "Y" => unionGraphAmbient K hn hm hsum
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm hsum)
local notation "c" => chartTripleInclusion K L M N hn hm hsum
local notation "cp" => IsLocalRing.closedPoint K
local notation "S[" w "]" => ambientStalkAtGraphPoint K hn hm hsum w
local notation "J[" w "]" => RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.stalkMap (j) (w cp)))
local notation "T[" p "]" => Localization.AtPrime (PrimeSpectrum.asIdeal p)

attribute [local instance] tripleChartLeftAlgebra tripleChartMiddleAlgebra tripleChartOutputAlgebra
attribute [local instance] tripleChartLeft_isScalarTower tripleChartMiddle_isScalarTower
  tripleChartOutput_isScalarTower

variable (z : Spec (CommRingCat.of K) ⟶ globalUnionGraphClosure K hn hm (Nat.add_pos_left hn m))

/-- The local ring comparison in three Ferrers charts of the
actual graph point, including its action on the graph ideal. -/
structure ActualGraphChartGerm where
  point : PrimeSpectrum R
  ringEquiv : S[z] ≃+* T[point]
  map_graphIdeal : Ideal.map (RingEquiv.toRingHom ringEquiv) J[z] =
    Ideal.map (algebraMap R T[point]) (graphClosureChartIdeal K L M N R hn hm hsum)
  germ : Spec.map (CommRingCat.ofHom ((RingEquiv.toRingHom (RingEquiv.symm ringEquiv)).comp
      (algebraMap R T[point]))) ≫ c =
    (Y).fromSpecStalk (j (z cp))

set_option maxHeartbeats 1500000 in
/-- The operations used to compare the graph stalk and matching chart
come from the natural affine-chart localization of the graph. -/
theorem exists_monomialGraphChartGerm
    (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    let L := monomialFerrersIndexOfCard (D Role.left) (And.left h)
    let M := monomialFerrersIndexOfCard (D Role.right) (And.left (And.right h))
    let N := monomialFerrersIndexOfCard (D Role.output) (And.right (And.right h))
    ∃ germ : ActualGraphChartGerm K L M N hn hm z,
      germ.point = (Spec.map (CommRingCat.ofHom (monomialTripleChartPoint K D h).toRingHom)) cp := by
  let L := monomialFerrersIndexOfCard (D Role.left) (And.left h)
  let M := monomialFerrersIndexOfCard (D Role.right) (And.left (And.right h))
  let N := monomialFerrersIndexOfCard (D Role.output) (And.right (And.right h))
  let v := Spec.map (CommRingCat.ofHom (monomialTripleChartPoint K D h).toRingHom)
  have hc := hilbertChartTriple_eq_chartTripleInclusion K L M N hn hm hsum
  have hcOpen : IsOpenImmersion (hilbertChartTriple K L M N (TripleChartRing K L M N) hn hm hsum) := by
    rw [hc]
    infer_instance
  have hv : v ≫ hilbertChartTriple K L M N (TripleChartRing K L M N) hn hm hsum = z ≫ j := by
    rw [hc, monomialTripleChartPoint_factor, hz]
  obtain ⟨q, hq, e, hJ, hg⟩ := exists_graphClosureChartLocalGerm K L M N (TripleChartRing K L M N) hn hm hsum
    hcOpen z v hv cp
  refine ⟨⟨_, e.commRingCatIsoToRingEquiv, hJ, ?_⟩, hq⟩
  rw [← hc]
  exact hg

variable (germ : ActualGraphChartGerm K L M N hn hm z)
variable (D : Role → YoungDiagram) (h : GraphDiagramSizes D n m)

local notation "P" => T[germ.point]
local notation "W" => orderedChartMatchingQuotientSignSpace K L M N P hn hm
local notation "σ[" a "," b "," hz "]" => actualAmbientStalkTorus K D hn hm h z a b hz
local notation "τ[" a "," b "," hz "]" =>
  germ.ringEquiv.symm.trans ((σ[a,b,hz]).trans germ.ringEquiv)

/-- The sign module of the actual ordered matching, regarded over the
ambient Hilbert product stalk at the monomial point. -/
def monomialGraphMatchingSignModule : ModuleCat.{u} S[z] :=
  (ModuleCat.restrictScalars germ.ringEquiv.toRingHom).obj (ModuleCat.of P W)

set_option maxHeartbeats 1400000 in
private theorem chartGermTorus (a b : Kˣ) (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    (τ[a,b,hz]).toRingHom.comp (algebraMap R P) =
      (algebraMap R P).comp (tripleChartScale K L M N a⁻¹ b⁻¹).toRingHom :=
  ambientStalkChartGerm_scale K L M N hn hm D h z hz germ.point germ.ringEquiv germ.germ a b

set_option maxHeartbeats 1500000 in
private def matchingChartSignScale (a b : Kˣ) (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    ModuleCat.of P W ⟶ (ModuleCat.restrictScalars (τ[a,b,hz]).toRingHom).obj (ModuleCat.of P W) :=
  let ht := chartGermTorus K L M N hn hm z germ D h a b hz
  orderedChartMatchingQuotientSignScale K L M N P a⁻¹ b⁻¹ (τ[a,b,hz]).toRingHom hn hm
    (h₁ := tripleChartScale_local_left K L M N _ _ _ ht)
    (h₂ := tripleChartScale_local_middle K L M N _ _ _ ht)
    (h₃ := tripleChartScale_local_output K L M N _ _ _ ht)

/-- The actual geometric torus on the ordered matching sign module. -/
def monomialGraphMatchingSignAction (a b : Kˣ) (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    let A := monomialGraphMatchingSignModule K L M N hn hm z germ
    A ⟶ (ModuleCat.restrictScalars (σ[a,b,hz]).toRingHom).obj A :=
  restrictConjugateSemilinear germ.ringEquiv (σ[a,b,hz]) (matchingChartSignScale K L M N hn hm z germ D h a b hz)

set_option hygiene false
local notation "aq[" l "]" =>
  (Units.map (RingHom.toMonoidHom l) (Units.mk0 qParameter qParameter_ne_zero))⁻¹
local notation "bt[" l "]" =>
  Units.map (RingHom.toMonoidHom l) (Units.mk0 tParameter tParameter_ne_zero)
set_option hygiene true

variable [CharZero K] [IsAlgClosed K]
variable [flatLeft : Flat (isospectralToHilbert K hn)] [flatRight : Flat (isospectralToHilbert K hm)]
variable [flatOutput : Flat (isospectralToHilbert K (Nat.add_pos_left hn m))]

include flatLeft flatRight flatOutput in
set_option maxHeartbeats 2900000 in
/-- The actual input sign determinant gives a cyclic graph-quotient
frame with its prescribed torus weight on the original ambient stalk. -/
theorem monomialGraphMatchingSignAction_exists_quotientFrame
    (hSocle : punctualOrderedFiberSocleOne K)
    (a b : Kˣ) (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h) :
    let A := monomialGraphMatchingSignModule K L M N hn hm z germ
    let g := monomialGraphMatchingSignAction K L M N hn hm z germ D h a b hz
    let := actualAmbientStalkAlgebra K hn hm z
    ∃ i : A ≅ ModuleCat.of S[z] (S[z] ⧸ J[z]),
      (i.inv ≫ g ≫ (ModuleCat.restrictScalars (σ[a,b,hz]).toRingHom).map i.hom)
        (1 : S[z] ⧸ J[z]) =
          Ideal.Quotient.mk (J[z]) (algebraMap K S[z] (orderedMatchingDeterminantWeight K L M a⁻¹ b⁻¹)) := by
  let := actualAmbientStalkAlgebra K hn hm z
  let w := orderedMatchingDeterminantWeight K L M a⁻¹ b⁻¹
  let e := germ.ringEquiv
  have hcOpen : IsOpenImmersion (hilbertChartTriple K L M N R hn hm hsum) := by
    rw [hilbertChartTriple_eq_chartTripleInclusion]
    infer_instance
  let θ : P ≃+* P := τ[a,b,hz]
  let ht := chartGermTorus K L M N hn hm z germ D h a b hz
  have hFrame := @graphClosureChartStalk_exists_weightedSignFrame_of_flat_of_socle K _ _ _ n m L M N R
    _ _ _ _ _ _ _ _ hn hm hsum germ.point flatLeft flatRight flatOutput
    hcOpen hSocle a⁻¹ b⁻¹ θ.toRingHom
    (tripleChartScale_local_left K L M N _ _ _ ht)
    (tripleChartScale_local_middle K L M N _ _ _ ht)
    (tripleChartScale_local_output K L M N _ _ _ ht)
  obtain ⟨i, hi⟩ := hFrame
  have hw : e (algebraMap K S[z] w) = algebraMap K P w := by
    apply e.symm.injective
    rw [RingEquiv.symm_apply_apply]
    exact (ambientStalkChartGerm_symm_scalar K L M N hn hm z germ.point e germ.germ w).symm
  exact exists_restrictedQuotientFrame e (σ[a,b,hz])
    (matchingChartSignScale K L M N hn hm z germ D h a b hz)
    (J[z]) _ germ.map_graphIdeal.symm i (algebraMap K S[z] w) hw hi

include flatLeft flatRight flatOutput in
set_option maxHeartbeats 2900000 in
/-- At a smooth graph point the Euler trace of the actual matching sign
module is the conormal hook product times the input determinant weight. -/
theorem exists_monomialGraphMatchingSignHookEuler_stable
    (hSocle : punctualOrderedFiberSocleOne K) (l : QTField →+* K)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈
      (globalUnionGraphClosureToBase K hn hm hsum).smoothLocus) :
    let g := monomialGraphMatchingSignAction K L M N hn hm z germ D h aq[l] bt[l] hz
    ∃ (V : Submodule K (DiagramTangentFamily K D)) (r : ℕ),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      ∀ d, r ≤ d → actualGraphWeightedPointEulerTrace K D hn hm h z l hz g d =
        orderedMatchingDeterminantWeight K L M (aq[l])⁻¹ (bt[l])⁻¹ *
          l (conormalEulerProduct (ambientHooks D)
            (fun p ↦ hookMultiplicity (D Role.left) p.1 p.2 +
              hookMultiplicity (D Role.right) p.1 p.2 +
              hookMultiplicity (D Role.output) p.1 p.2)
            (fun p ↦ lowerHookSectorRank K D V p.1 p.2)) := by
  obtain ⟨i, hi⟩ := monomialGraphMatchingSignAction_exists_quotientFrame K L M N hn hm z germ D h
    hSocle aq[l] bt[l] hz
  exact exists_actualGraphWeightedHookEuler_stable_of_generator K D hn hm h z l hz hSmooth
    (monomialGraphMatchingSignModule K L M N hn hm z germ) _ i _ hi

include flatLeft flatRight flatOutput in
set_option maxHeartbeats 2900000 in
/-- The conormal trace agrees with the native sign Tor Euler trace at a
sufficiently large finite truncation. -/
theorem exists_monomialGraphMatchingSignHookEuler
    (hSocle : punctualOrderedFiberSocleOne K) (l : QTField →+* K)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm h)
    (hSmooth : z (default : PrimeSpectrum K) ∈
      (globalUnionGraphClosureToBase K hn hm hsum).smoothLocus) :
    let g := monomialGraphMatchingSignAction K L M N hn hm z germ D h aq[l] bt[l] hz
    ∃ (V : Submodule K (DiagramTangentFamily K D)) (r : ℕ),
      (∀ φ, φ ∈ V ↔ GlobalGraphTangentLifts K D hn hm h φ) ∧
      actualGraphWeightedPointEulerTrace K D hn hm h z l hz g r =
        orderedMatchingDeterminantWeight K L M (aq[l])⁻¹ (bt[l])⁻¹ *
          l (conormalEulerProduct (ambientHooks D)
            (fun p ↦ hookMultiplicity (D Role.left) p.1 p.2 +
              hookMultiplicity (D Role.right) p.1 p.2 +
              hookMultiplicity (D Role.output) p.1 p.2)
            (fun p ↦ lowerHookSectorRank K D V p.1 p.2)) := by
  obtain ⟨V, r, hV, hTrace⟩ := exists_monomialGraphMatchingSignHookEuler_stable
    K L M N hn hm z germ D h hSocle l hz hSmooth
  exact ⟨V, r, hV, hTrace r le_rfl⟩

end Chart

end QtSelection.Geometry.Character
