import QtSelection.Geometry.Column.AxisSwapCycle
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.ChartRingEvaluation

/-!
# Axis exchange on ordered Ferrers chart rings
-/

noncomputable section

namespace QtSelection.Geometry.Column

open MonomialChart.Atlas MonomialChart.Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ} (D E : FerrersIndex.{u} n)

local notation "C₁" => CoordinateRing S (ferrersWords D)
local notation "C₂" => CoordinateRing S (ferrersWords E)
local notation "cyc₁" => cycleCoefficientHom S n (ferrersWords D)
local notation "cyc₂" => cycleCoefficientHom S n (ferrersWords E)
local notation "cycSwap" => cycleAxisExchange S n
local notation "ptSwap" => orderedAxisExchange S n
local notation "ordCyc" => orderedCycleCoefficientHom S n

private theorem orderedChartAxisSwap_compatible (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) :
    ((orderedChartInputHom S E).comp chartIso.toRingHom).comp (cyc₁).toRingHom =
      ((orderedChartPointHom S E).comp (ptSwap).toRingHom).comp (ordCyc).toRingHom := by
  apply RingHom.ext
  intro a
  change orderedChartInputHom S E (chartIso (cyc₁ a)) =
    orderedChartPointHom S E (ptSwap (ordCyc a))
  calc
    _ = orderedChartInputHom S E (cyc₂ (cycSwap a)) :=
      congrArg (orderedChartInputHom S E) (DFunLike.congr_fun h a)
    _ = orderedChartPointHom S E (ordCyc (cycSwap a)) :=
      orderedChartCoefficient_relation S E (cycSwap a)
    _ = _ := congrArg (orderedChartPointHom S E)
      (DFunLike.congr_fun (orderedAxisExchange_comp_cycleCoefficientHom S (n := n)) a).symm

private def orderedChartAxisSwapHom (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) :
    orderedChartRing S D →+* orderedChartRing S E :=
  orderedChartRingLift S D ((orderedChartInputHom S E).comp chartIso.toRingHom)
    ((orderedChartPointHom S E).comp (ptSwap).toRingHom) (orderedChartAxisSwap_compatible S D E chartIso h)

@[simp]
private theorem orderedChartAxisSwapHom_input (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) (a : C₁) :
    orderedChartAxisSwapHom S D E chartIso h (orderedChartInputHom S D a) = orderedChartInputHom S E (chartIso a) :=
  DFunLike.congr_fun (orderedChartRingLift_comp_input S D _ _ (orderedChartAxisSwap_compatible S D E chartIso h)) a

@[simp]
private theorem orderedChartAxisSwapHom_point (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) (a : OrderedCoordinateRing S n) :
    orderedChartAxisSwapHom S D E chartIso h (orderedChartPointHom S D a) =
      orderedChartPointHom S E (ptSwap a) :=
  DFunLike.congr_fun (orderedChartRingLift_comp_points S D _ _ (orderedChartAxisSwap_compatible S D E chartIso h)) a

private theorem axisSwap_symm_compatible (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) :
    chartIso.symm.toAlgHom.comp (cyc₂) = (cyc₁).comp (cycSwap) := by
  apply AlgHom.ext
  intro a
  apply chartIso.injective
  change chartIso (chartIso.symm (cyc₂ a)) = chartIso (cyc₁ (cycSwap a))
  calc
    _ = cyc₂ a := chartIso.apply_symm_apply _
    _ = cyc₂ (cycSwap (cycSwap a)) :=
      congrArg cyc₂ (DFunLike.congr_fun (cycleAxisExchange_comp_self S n) a).symm
    _ = _ := (DFunLike.congr_fun h (cycSwap a)).symm

private theorem orderedChartAxisSwapHom_inverse (chartIso : C₁ ≃ₐ[S] C₂)
    (inverseIso : C₂ ≃ₐ[S] C₁)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap))
    (h' : inverseIso.toAlgHom.comp (cyc₂) = (cyc₁).comp (cycSwap))
    (hInv : ∀ a : C₁, inverseIso (chartIso a) = a) :
    (orderedChartAxisSwapHom S E D inverseIso h').comp (orderedChartAxisSwapHom S D E chartIso h) =
      RingHom.id _ := by
  apply RingHom.ext
  intro a
  change orderedChartAxisSwapHom S E D inverseIso h' (orderedChartAxisSwapHom S D E chartIso h a) = a
  induction a using orderedChartRing_induction_on S D with
  | hprod x y =>
    have hs : ptSwap (ptSwap y) = y := DFunLike.congr_fun (orderedAxisExchange_comp_self S n) y
    simp only [map_mul, orderedChartAxisSwapHom_input, orderedChartAxisSwapHom_point, hInv, hs]
  | hadd x y hx hy =>
    simp only [map_add, hx, hy]

/-- Axis exchange induces an isomorphism of the unreduced ordered chart rings. -/
def orderedChartAxisSwap (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) :
    orderedChartRing S D ≃+* orderedChartRing S E :=
  let h' := axisSwap_symm_compatible S D E chartIso h
  RingEquiv.ofRingHom (orderedChartAxisSwapHom S D E chartIso h)
    (orderedChartAxisSwapHom S E D chartIso.symm h')
    (orderedChartAxisSwapHom_inverse S E D chartIso.symm chartIso h' h chartIso.apply_symm_apply)
    (orderedChartAxisSwapHom_inverse S D E chartIso chartIso.symm h h' chartIso.symm_apply_apply)

private theorem orderedChartAxisSwap_nilradical (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) :
    nilradical (orderedChartRing S E) = (nilradical (orderedChartRing S D)).map
      (orderedChartAxisSwap S D E chartIso h).toRingHom := by
  let f := orderedChartAxisSwap S D E chartIso h
  change (⊥ : Ideal (orderedChartRing S E)).radical = Ideal.map f.toRingHom (⊥ : Ideal _).radical
  have hker : RingHom.ker f.toRingHom ≤ (⊥ : Ideal (orderedChartRing S D)) :=
    ((RingHom.injective_iff_ker_eq_bot f.toRingHom).mp f.injective).le
  have hmap := Ideal.map_radical_of_surjective (f := f.toRingHom) f.surjective hker
  simpa only [Ideal.map_bot] using hmap.symm

/-- Axis exchange induces an isomorphism of the actual reduced ordered chart rings. -/
def reducedOrderedChartAxisSwap (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) :
    reducedOrderedChartRing S D ≃+* reducedOrderedChartRing S E :=
  Ideal.quotientEquiv _ _ (orderedChartAxisSwap S D E chartIso h) (orderedChartAxisSwap_nilradical S D E chartIso h)

@[simp]
theorem reducedOrderedChartAxisSwap_input (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) (a : C₁) :
    reducedOrderedChartAxisSwap S D E chartIso h (algebraMap C₁ (reducedOrderedChartRing S D) a) =
      algebraMap C₂ (reducedOrderedChartRing S E) (chartIso a) :=
  congrArg (Ideal.Quotient.mk _) (orderedChartAxisSwapHom_input S D E chartIso h a)

@[simp]
theorem reducedOrderedChartAxisSwap_point (chartIso : C₁ ≃ₐ[S] C₂)
    (h : chartIso.toAlgHom.comp (cyc₁) = (cyc₂).comp (cycSwap)) (a : OrderedCoordinateRing S n) :
    reducedOrderedChartAxisSwap S D E chartIso h (Ideal.Quotient.mk _ (orderedChartPointHom S D a)) =
      Ideal.Quotient.mk _ (orderedChartPointHom S E (ptSwap a)) :=
  congrArg (Ideal.Quotient.mk _) (orderedChartAxisSwapHom_point S D E chartIso h a)

private theorem ferrersTransposeChart_cycleCompatible :
    (ferrersTransposeChartAlgEquiv S D).toAlgHom.comp
        (cycleCoefficientHom S n (ferrersWords (ferrersTransposeIndex D))) =
      (cycleCoefficientHom S n (ferrersWords D)).comp (cycleAxisExchange S n) :=
  axisExchangeChartHom_comp_cycleCoefficientHom S D (ferrersTransposeIndex D)
    (ferrersTransposeBasisEquiv D) (ferrersWords_transposeBasisEquiv D)

/-- Axis exchange identifies the actual reduced ordered rings on a Ferrers chart and its transpose. -/
def ferrersTransposeReducedChartEquiv :
    reducedOrderedChartRing S (ferrersTransposeIndex D) ≃+* reducedOrderedChartRing S D :=
  reducedOrderedChartAxisSwap S (ferrersTransposeIndex D) D (ferrersTransposeChartAlgEquiv S D)
    (ferrersTransposeChart_cycleCompatible S D)

@[simp]
theorem ferrersTransposeReducedChartEquiv_input
    (a : CoordinateRing S (ferrersWords (ferrersTransposeIndex D))) :
    ferrersTransposeReducedChartEquiv S D
      (algebraMap (CoordinateRing S (ferrersWords (ferrersTransposeIndex D)))
        (reducedOrderedChartRing S (ferrersTransposeIndex D)) a) =
      algebraMap C₁ (reducedOrderedChartRing S D) (ferrersTransposeChartAlgEquiv S D a) :=
  reducedOrderedChartAxisSwap_input S _ _ _ (ferrersTransposeChart_cycleCompatible S D) a

@[simp]
theorem ferrersTransposeReducedChartEquiv_point (p : OrderedCoordinateRing S n) :
    ferrersTransposeReducedChartEquiv S D
      (Ideal.Quotient.mk _ (orderedChartPointHom S (ferrersTransposeIndex D) p)) =
      Ideal.Quotient.mk _ (orderedChartPointHom S D (orderedAxisExchange S n p)) :=
  reducedOrderedChartAxisSwap_point S _ _ _ (ferrersTransposeChart_cycleCompatible S D) p

@[simp]
theorem ferrersTransposeReducedChartEquiv_point_X (i : OrderedLabel.{u} n) (b : Bool) :
    ferrersTransposeReducedChartEquiv S D
      (Ideal.Quotient.mk _ (orderedChartPointHom S (ferrersTransposeIndex D) (MvPolynomial.X (i, b)))) =
      Ideal.Quotient.mk _ (orderedChartPointHom S D (MvPolynomial.X (i, !b))) := by
  rw [ferrersTransposeReducedChartEquiv_point, orderedAxisExchange_X]

end QtSelection.Geometry.Column
