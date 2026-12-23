import QtSelection.Geometry.CycleForm.SupportConverse
import QtSelection.Geometry.GeometricPoints
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRingEvaluation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.TautologicalFactor

/-!
# The radical kernel of one labelled tautological map

Any geometric point of the tautological family occurs at any chosen label
of some ordered lift of the same Hilbert point. Thus the corresponding
map into the reduced ordered chart has exactly the nilradical as kernel.
-/

universe u

noncomputable section

namespace QtSelection.Geometry.MonomialChart.Atlas

open Representable QuadraticChart MvPolynomial

variable (S : Type u) [CommRing S] {n : ℕ} (D : FerrersIndex.{u} n)

local notation "ChartRing" => CoordinateRing S (ferrersWords D)
local notation "TautIdeal" => orderedChartTautologicalIdeal S D
local notation "TautRing" => Plane (R := ChartRing) ⧸ TautIdeal
local notation "RawRing" => orderedChartRing S D
local notation "ReducedRing" => reducedOrderedChartRing S D
local notation "reduction" => Ideal.Quotient.mk (nilradical RawRing)

private theorem ordered_point_with_label_of_character {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra S K] (f : ChartRing →ₐ[S] K) (i : OrderedLabel.{u} n)
    (e : (Plane (R := K) ⧸ (pointOfHom f).toOperators.ideal) →ₐ[K] K) :
    ∃ p : OrderedLabel.{u} n → K × K,
      (pointOfHom f).cycleForm = orderedPointForm p ∧
      p i = (e (Ideal.Quotient.mk _ (X PlaneVar.x)), e (Ideal.Quotient.mk _ (X PlaneVar.y))) := by
  classical
  let P := pointOfHom f
  let x := Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.x)
  let y := Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.y)
  obtain ⟨C, hcard, hform⟩ := CycleForm.exists_cycle_of_commute P.x P.y P.commute
  change P.cycleForm = CycleForm.cyclePolynomial C at hform
  have hcard' : C.card = n := by simpa using hcard
  obtain ⟨p, hp⟩ := exists_orderedCycle_eq C hcard'
  have hpair : (e x, e y) ∈ C :=
    CycleForm.mem_cyclePolynomial_of_algHom P.toOperators.quotientBasis x y
      (P.cycleForm_eq_quotient.symm.trans hform) e
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (show (e x, e y) ∈ orderedCycle p by simpa [hp] using hpair)
  let σ := Equiv.swap i j
  refine ⟨p ∘ σ, ?_, ?_⟩
  · change P.cycleForm = CycleForm.cyclePolynomial (orderedCycle (p ∘ σ))
    rw [orderedCycle_comp_perm, hp, hform]
  · simpa [σ] using hj

private theorem reducedOrderedChartLabelMap_mk_aux (hn : 0 < n) (i : OrderedLabel.{u} n)
    (q : Plane (R := ChartRing)) :
    reducedOrderedChartLabelMap S D hn i (Ideal.Quotient.mk TautIdeal q) =
      reduction (orderedChartLabelEval S D i q) := by
  rw [reducedOrderedChartLabelMap, AlgHom.comp_apply, orderedChartLabelledInclusion_mk]
  change orderedChartTautologicalQuotient S D hn (Ideal.Quotient.mk _ _) = _
  rw [orderedChartTautologicalQuotient_mk, orderedChartPolynomialEval, orderedChartLabelRename,
    MvPolynomial.eval₂Hom_rename, orderedChartLabelEval]
  have he :
      ((fun v ↦ orderedChartPointHom S D (X v)) ∘
        (fun | PlaneVar.x => (i, false) | PlaneVar.y => (i, true))) =
      (fun | PlaneVar.x => orderedChartPointHom S D (X (i, false))
           | PlaneVar.y => orderedChartPointHom S D (X (i, true))) := by
    funext v
    cases v <;> rfl
  exact congrArg (fun w : PlaneVar → RawRing ↦
    reduction (MvPolynomial.eval₂Hom (orderedChartInputHom S D) w q)) he

/-- A geometric point of the universal tautological family lifts to the reduced
ordered chart with that point at the chosen label. -/
theorem exists_reducedOrderedChartLift_of_character {K : Type u} [Field K] [IsAlgClosed K]
    (hn : 0 < n) (i : OrderedLabel.{u} n) (χ : TautRing →+* K) :
    ∃ ρ : ReducedRing →+* K, ρ.comp (reducedOrderedChartLabelMap S D hn i).toRingHom = χ := by
  let r : ChartRing →+* K := χ.comp (algebraMap ChartRing TautRing)
  let inst : Algebra S K := (r.comp (algebraMap S ChartRing)).toAlgebra
  let f : ChartRing →ₐ[S] K := { __ := r, commutes' := fun _ ↦ rfl }
  let v : PlaneVar → K := fun a ↦ χ (Ideal.Quotient.mk TautIdeal (X a))
  let ev : Plane (R := K) →ₐ[K] K := aeval v
  have hev : ev.toRingHom.comp (MvPolynomial.map f.toRingHom) =
      χ.comp (Ideal.Quotient.mk TautIdeal) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ev, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rfl
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ev, aeval_X, v]
  let P := pointOfHom f
  obtain ⟨j, hj⟩ := ferrersWords_hasOne hn D
  have hI : P.toOperators.ideal = Ideal.map (MvPolynomial.map f.toRingHom) TautIdeal := by
    change (homEquivChartIdeal f).val = _
    simpa only [AlgHom.comp_id] using homEquivChartIdeal_comp f (AlgHom.id S ChartRing) hj
  have hker : P.toOperators.ideal ≤ RingHom.ker ev.toRingHom := by
    rw [hI, Ideal.map_le_iff_le_comap]
    intro a ha
    have h0 := DFunLike.congr_fun hev a
    simpa only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero] using h0
  let e : (Plane (R := K) ⧸ P.toOperators.ideal) →ₐ[K] K :=
    Ideal.Quotient.liftₐ P.toOperators.ideal ev (fun _ h ↦ hker h)
  obtain ⟨p, hCycle, hi⟩ := ordered_point_with_label_of_character S D f i e
  have hi' : p i = (v PlaneVar.x, v PlaneVar.y) := by
    have hx (a : PlaneVar) : e (Ideal.Quotient.mk P.toOperators.ideal (X a)) = v a := by
      change ev (X a) = v a
      exact aeval_X v a
    change p i = (e (Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.x)),
      e (Ideal.Quotient.mk P.toOperators.ideal (X PlaneVar.y))) at hi
    simpa only [hx] using hi
  let g := orderedPointEval S p
  have hAlg : f.comp (cycleCoefficientHom S n (ferrersWords D)) =
      g.comp (orderedCycleCoefficientHom S n) := by
    dsimp only [g]
    rw [eval_cycleCoefficientHom, eval_orderedCycleCoefficientHom, hCycle]
  have hcompat : f.toRingHom.comp (cycleCoefficientHom S n (ferrersWords D)).toRingHom =
      g.toRingHom.comp (orderedCycleCoefficientHom S n).toRingHom :=
    congrArg (fun k : MvPolynomial (CycleIndex.{u} n) S →ₐ[S] K ↦ k.toRingHom) hAlg
  let ρ := reducedOrderedChartRingLift S D f.toRingHom g.toRingHom hcompat
  let ρraw := orderedChartRingLift S D f.toRingHom g.toRingHom hcompat
  have hIn : ρraw.comp (orderedChartInputHom S D) = f.toRingHom :=
    orderedChartRingLift_comp_input S D _ _ hcompat
  have hPt : ρraw.comp (orderedChartPointHom S D) = g.toRingHom :=
    orderedChartRingLift_comp_points S D _ _ hcompat
  refine ⟨ρ, Ideal.Quotient.ringHom_ext ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      reducedOrderedChartLabelMap_mk_aux, ρ, reducedOrderedChartRingLift_mk, orderedChartLabelEval,
      eval₂Hom_C]
    exact DFunLike.congr_fun hIn a
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      reducedOrderedChartLabelMap_mk_aux, ρ, reducedOrderedChartRingLift_mk, orderedChartLabelEval,
      eval₂Hom_X']
    cases a with
    | x =>
      change ρraw (orderedChartPointHom S D (X (i, false))) = v PlaneVar.x
      rw [← RingHom.comp_apply, hPt]
      simp [g, orderedPointEval, hi']
    | y =>
      change ρraw (orderedChartPointHom S D (X (i, true))) = v PlaneVar.y
      rw [← RingHom.comp_apply, hPt]
      simp [g, orderedPointEval, hi']

/-- The one-label map into the reduced ordered chart has only nilpotent kernel. -/
theorem reducedOrderedChartLabelMap_ker_eq_nilradical (hn : 0 < n) (i : OrderedLabel.{u} n) :
    RingHom.ker (reducedOrderedChartLabelMap S D hn i).toRingHom = nilradical TautRing := by
  apply le_antisymm
  · intro x hx
    rw [nilradical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro P hP
    let hprime : P.IsPrime := hP
    let p : PrimeSpectrum TautRing := ⟨P, hP⟩
    let χ := geometricResidueMap p
    obtain ⟨ρ, hρ⟩ := exists_reducedOrderedChartLift_of_character S D hn i χ
    have hz : χ x = 0 := by
      change reducedOrderedChartLabelMap S D hn i x = 0 at hx
      rw [← hρ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hx, map_zero]
    rw [← Ideal.ker_algebraMap_residueField (R := TautRing) P, RingHom.mem_ker]
    apply (algebraMap P.ResidueField (AlgebraicClosure P.ResidueField)).injective
    exact hz.trans (map_zero _).symm
  · intro x hx
    let hred : IsReduced ReducedRing :=
      (RingHom.ker_isRadical_iff_reduced_of_surjective
        (Ideal.Quotient.mk_surjective (I := nilradical RawRing))).mp (by
          rw [Ideal.mk_ker]
          exact Ideal.radical_isRadical _)
    exact (mem_nilradical.mp hx).map (reducedOrderedChartLabelMap S D hn i) |>.eq_zero

end QtSelection.Geometry.MonomialChart.Atlas
