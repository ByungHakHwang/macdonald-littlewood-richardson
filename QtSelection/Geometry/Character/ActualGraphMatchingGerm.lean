import QtSelection.Geometry.Character.GraphMatchingChartSpec
import QtSelection.Geometry.Character.AffineChartGermIdeal

/-!
# The actual graph and matching chart at a specified point
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable

set_option quotPrecheck false
set_option hygiene false
local notation "c" => hilbertChartTriple K D E L R hn hm h
local notation "X" => globalUnionGraphClosure K hn hm h
local notation "Y" => unionGraphAmbient K hn hm h
local notation "j" => Scheme.Hom.imageι (globalUnionGraphMap K hn hm h)
local notation "JΓ" => graphClosureChartIdeal K D E L R hn hm h
local notation "Q" => CommRingCat.of (R ⧸ JΓ)
local notation "b" => graphClosureChartToGraph K D E L R hn hm h
local notation "quot" => CommRingCat.ofHom (Ideal.Quotient.mk JΓ)
local notation "p[" q "]" => PrimeSpectrum.comap (Ideal.Quotient.mk JΓ) q
local notation "T[" q "]" => Localization.AtPrime (PrimeSpectrum.asIdeal p[q])
set_option hygiene true

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] {n m : ℕ}
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (L : FerrersIndex.{u} (n + m))
variable (R : Type u) [CommRing R] [Algebra K R]
variable [Algebra (CoordinateRing K (ferrersWords D)) R]
variable [Algebra (CoordinateRing K (ferrersWords E)) R]
variable [Algebra (CoordinateRing K (ferrersWords L)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords D)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords E)) R]
variable [IsScalarTower K (CoordinateRing K (ferrersWords L)) R]
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)

omit [CharZero K] [IsAlgClosed K] in
/-- A point of the original graph whose image lifts to the Hilbert chart
lifts to the chart quotient of the graph, with both projections exact. -/
theorem exists_graphClosureChartLift {S : Scheme.{u}} (z : S ⟶ X) (v : S ⟶ Spec (CommRingCat.of R))
    (hv : v ≫ c = z ≫ j) :
    ∃ w : S ⟶ Spec Q, w ≫ b = z ∧ w ≫ Spec.map quot = v := by
  let e := graphClosureChartSpecIso K D E L R hn hm h
  let w := pullback.lift v z hv ≫ e.inv
  have hf := graphClosureChartSpecIso_hom_fst K D E L R hn hm h
  refine ⟨w, ?_, ?_⟩
  · change pullback.lift v z hv ≫ e.inv ≫ e.hom ≫ pullback.snd c j = z
    rw [Iso.inv_hom_id_assoc, pullback.lift_snd]
  · change pullback.lift v z hv ≫ e.inv ≫ Spec.map quot = v
    rw [← hf, Iso.inv_hom_id_assoc, pullback.lift_fst]

omit [CharZero K] [IsAlgClosed K] in
/-- At the original graph point the canonical ambient stalk comparison
identifies the graph kernel and the geometric germ of the matching chart. -/
theorem exists_graphClosureChartLocalGerm (cOpen : IsOpenImmersion c)
    {S : Scheme.{u}} (z : S ⟶ X) (v : S ⟶ Spec (CommRingCat.of R))
    (hv : v ≫ c = z ≫ j) (x : S) :
    ∃ q : PrimeSpectrum (R ⧸ JΓ), (Spec.map quot) q = v x ∧
      ∃ e : (Y).presheaf.stalk (j (z x)) ≅ CommRingCat.of T[q],
        (RingHom.ker (Scheme.Hom.stalkMap (j) (z x)).hom).map e.hom.hom =
          (JΓ).map (algebraMap R T[q]) ∧
        Spec.map (CommRingCat.ofHom (algebraMap R T[q]) ≫ e.inv) ≫ c =
          (Y).fromSpecStalk (j (z x)) := by
  let := cOpen
  let : IsOpenImmersion b := graphClosureChartToGraph_isOpenImmersion K D E L R hn hm h cOpen
  obtain ⟨w, hw₁, hw₂⟩ := exists_graphClosureChartLift K D E L R hn hm h z v hv
  let q : PrimeSpectrum (R ⧸ JΓ) := w x
  have hq₁ : b q = z x := congrArg (fun f : S ⟶ X ↦ f x) hw₁
  have hq₂ : (Spec.map quot) q = v x :=
    congrArg (fun f : S ⟶ Spec (CommRingCat.of R) ↦ f x) hw₂
  have hb : Spec.map quot ≫ c = b ≫ j := (graphClosureChartToGraph_comp K D E L R hn hm h).symm
  refine ⟨q, hq₂, ?_⟩
  suffices hGerm : ∀ (y : X), b q = y →
      ∃ e : (Y).presheaf.stalk (j y) ≅ CommRingCat.of T[q],
        (RingHom.ker (Scheme.Hom.stalkMap (j) y).hom).map e.hom.hom =
          (JΓ).map (algebraMap R T[q]) ∧
        Spec.map (CommRingCat.ofHom (algebraMap R T[q]) ≫ e.inv) ≫ c =
          (Y).fromSpecStalk (j y) from hGerm (z x) hq₁
  intro y hy
  subst y
  exact ⟨closedChartAmbientStalkIso c (JΓ) (j) b hb q,
    closedChartAmbientStalkIso_map_ker c (JΓ) (j) b hb q,
    closedChartAmbientStalkIso_inv_germ c (JΓ) (j) b hb q⟩

end QtSelection.Geometry.MonomialChart.Atlas
