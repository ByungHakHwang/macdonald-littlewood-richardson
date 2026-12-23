import QtSelection.Geometry.Character.ActualGraphTripleChartTorus

/-!
# A native affine chart at a monomial graph point, including singular points
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.HamiltonianFlow

open MonomialChart.Atlas Character Replication

universe u

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1500000

variable (K : Type u) [Field K] {n m : ℕ} (D : Role → YoungDiagram)
variable (hn : 0 < n) (hm : 0 < m) (hs : GraphDiagramSizes D n m)

local notation "h" => Nat.add_pos_left hn m
local notation "L" => monomialFerrersIndexOfCard (D Role.left) (And.left hs)
local notation "Ridx" => monomialFerrersIndexOfCard (D Role.right) (And.left (And.right hs))
local notation "O" => monomialFerrersIndexOfCard (D Role.output) (And.right (And.right hs))
local notation "𝒜" => TripleChartRing K L Ridx O
local notation "Y" => globalUnionGraphClosure K hn hm h
local notation "base" => globalUnionGraphClosureToBase K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "ambient" => chartTripleInclusion K L Ridx O hn hm h

/-- The actual monomial triple in the union graph admits the original chosen
Ferrers chart, with its vertically fixed evaluation, even when it is singular. -/
theorem exists_affineChart_at_monomialGraphPoint
    (z : Spec (CommRingCat.of K) ⟶ Y)
    (hz : z ≫ j = globalGraphMonomialPoint K D hn hm hs) :
    ∃ (I : Ideal 𝒜) (b : Spec (CommRingCat.of (𝒜 ⧸ I)) ⟶ Y)
      (e : (𝒜 ⧸ I) →ₐ[K] K),
      IsOpenImmersion b ∧ b ≫ base = Spec.algebraMap K (𝒜 ⧸ I) ∧
      b ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ ambient ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b = z ∧
      e.comp (Ideal.Quotient.mkₐ K I) = monomialTripleChartPoint K D hs ∧
      ∀ s t : Kˣ, Set.MapsTo (tripleChartScale K L Ridx O s t) (I : Set 𝒜) I := by
  obtain ⟨I, b, hOpen, hComm, hBase, hLift⟩ := exists_graphTripleChartQuotient K L Ridx O hn hm h
  let w := monomialTripleChartPoint K D hs
  have hFactor : Spec.map (CommRingCat.ofHom w.toRingHom) ≫ ambient = z ≫ j :=
    (monomialTripleChartPoint_factor K D hs hn hm).trans hz.symm
  obtain ⟨v, hv, hvQ⟩ := hLift z (Spec.map (CommRingCat.ofHom w.toRingHom)) hFactor
  have hvBase : v ≫ Spec.algebraMap K (𝒜 ⧸ I) = Spec.algebraMap K K := by
    rw [← hBase, ← Category.assoc, hv]
    change z ≫ j ≫ (pullback.snd (inputPairToBase K hn hm) (ferrersToBase K h) ≫ ferrersToBase K h) = _
    rw [← Category.assoc, ← hFactor, Category.assoc, chartTripleInclusion_over_base]
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact w.commutes x
  let E := Spec.homEquivAlgHom (R := K) (A := 𝒜 ⧸ I) (B := K)
  let e := E ⟨v, hvBase⟩
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) = v :=
    congrArg Subtype.val (E.symm_apply_apply ⟨v, hvBase⟩)
  have hew : e.comp (Ideal.Quotient.mkₐ K I) = w := by
    have hSpec : Spec.map (CommRingCat.ofHom (e.comp (Ideal.Quotient.mkₐ K I)).toRingHom) =
        Spec.map (CommRingCat.ofHom w.toRingHom) := by
      rw [← hvQ, ← he, ← Spec.map_comp]
      rfl
    apply AlgHom.toRingHom_injective
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hSpec)
  refine ⟨I, b, e, hOpen, hBase, hComm.symm, he ▸ hv, hew, ?_⟩
  intro s t
  let α := tripleChartScale K L Ridx O s t
  let s' := CommRingCat.ofHom α.toRingHom
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let ξ := (namedScalePlaneEquiv K s t).symm
  have hSquare : (Spec.map q ≫ Spec.map s') ≫ ambient =
      (b ≫ coordinateChangeUnionClosure hn hm ξ) ≫ j := by
    rw [Category.assoc, chartTripleInclusion_torus, ← Category.assoc, hComm]
    simp only [Category.assoc, coordinateChangeUnionClosure_imageι, ξ]
  obtain ⟨g, _, hg⟩ := hLift _ _ hSquare
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hRing := congrArg (CommRingCat.Hom.hom ∘ Spec.preimage) hg
  simp only [Function.comp_apply, Spec.preimage_comp, Spec.preimage_map, CommRingCat.hom_comp] at hRing
  have hVal := DFunLike.congr_fun hRing x
  change (Spec.preimage g).hom (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (α x) at hVal
  rw [← hVal, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- In the specified chart, the monomial evaluation is vertically fixed
on the original quotient. -/
theorem monomialGraphChart_fixed {I : Ideal 𝒜} {e : (𝒜 ⧸ I) →ₐ[K] K}
    (he : e.comp (Ideal.Quotient.mkₐ K I) = monomialTripleChartPoint K D hs) :
    ∀ t a, e (Ideal.Quotient.mk I (tripleChartScale K L Ridx O 1 t a)) = e (Ideal.Quotient.mk I a) := by
  intro t a
  change (e.comp (Ideal.Quotient.mkₐ K I)) (tripleChartScale K L Ridx O 1 t a) =
    (e.comp (Ideal.Quotient.mkₐ K I)) a
  rw [he]
  exact AlgHom.congr_fun (monomialTripleChartPoint_comp_tripleChartScale K D hs 1 t) a

end QtSelection.Geometry.HamiltonianFlow
