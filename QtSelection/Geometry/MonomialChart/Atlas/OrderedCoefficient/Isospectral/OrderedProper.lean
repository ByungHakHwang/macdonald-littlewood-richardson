import QtSelection.Geometry.AffineFamily.ValuationMonicExtension
import QtSelection.Geometry.CycleForm.DisjointUnion
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.AxisAnnihilators
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.OrderedProperTransfer

/-!
# Properness of the ordered isospectral projection

Over a valuation ring the labelled coordinates give monic relations for the
characteristic pencil of any compatible generic Hilbert family. The resulting
finite free extension is compatible with the valuation-ring labels because
coefficient equality can be tested over the fraction field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.MonomialChart.Atlas

open QuadraticChart Representable

universe u

variable (S : Type u) [CommRing S] {n : ℕ}

private theorem exists_orderedPointOf_affine_eq {R : Type u} [CommRing R] [Algebra S R]
    (z : Spec (CommRingCat.of R) ⟶ orderedPointSpace S n)
    (hz : z ≫ orderedPointToBase S n = Spec.map (CommRingCat.ofHom (algebraMap S R))) :
    ∃ p : OrderedLabel.{u} n → R × R, z = orderedPointOf S p := by
  let g := (Spec.preimage z).hom
  have hg : g.comp (algebraMap S (OrderedCoordinateRing S n)) = algebraMap S R := by
    rw [← Spec.map_preimage z, orderedPointToBase, ← Spec.map_comp, Spec.map_inj] at hz
    exact congrArg CommRingCat.Hom.hom hz
  let f : OrderedCoordinateRing S n →ₐ[S] R :=
    { __ := g, commutes' := fun s ↦ DFunLike.congr_fun hg s }
  let p : OrderedLabel.{u} n → R × R := fun i ↦ (f (MvPolynomial.X (i, false)), f (MvPolynomial.X (i, true)))
  have hp : orderedPointEval S p = f := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i, b⟩
    cases b <;> simp [orderedPointEval, p]
  refine ⟨p, ?_⟩
  unfold orderedPointOf
  rw [hp]
  exact (Spec.map_preimage z).symm

private theorem affine_precomp_injective_of_injective {A R K : Type u}
    [CommRing A] [CommRing R] [CommRing K] (g : R →+* K) (hg : Function.Injective g) :
    Function.Injective (fun f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A) ↦
      Spec.map (CommRingCat.ofHom g) ≫ f) := by
  intro f f' h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective f'
  change Spec.map (CommRingCat.ofHom g) ≫ Spec.map φ =
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map ψ at h
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  apply hg
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

private theorem valuation_axis_equations {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] [Algebra S K] (hn : 0 < n) (F : AffineFamily PlaneVar K n)
    (p : OrderedLabel.{u} n → R × R)
    (h : familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn =
      orderedPointOf S (fun i ↦ (algebraMap R K (p i).1, algebraMap R K (p i).2)) ≫ orderedCycleMap S n) :
    ∀ i : PlaneVar, ∃ q : Polynomial R, q.Monic ∧
      Polynomial.aeval (Ideal.Quotient.mk F.ideal (MvPolynomial.X i)) (q.map (algebraMap R K)) = 0 := by
  obtain ⟨μ, hμ, hMonomials⟩ := F.exists_field_ferrers_basis
  let D : FerrersIndex.{u} n := ⟨⟨μ, hμ⟩⟩
  let hBasis := hasMonomialBasis_ferrersWords D hMonomials
  let f := basisChartPoint (S := S) F D hBasis
  let P := pointOfHom f
  have hCycle : P.cycleForm =
      orderedPointForm (fun i ↦ (algebraMap R K (p i).1, algebraMap R K (p i).2)) := by
    apply (chartOrderedPoint_compatible_iff S hn D f _).mp
    rw [← familyToFerrers_of_basis hn F D hBasis]
    exact h
  have hI : P.toOperators.ideal = F.ideal := basisChartPoint_ideal (S := S) F D hBasis
  let e := Ideal.quotientEquivAlgOfEq K hI
  let B := P.toOperators.quotientBasis.map e.toLinearEquiv
  let x := Ideal.Quotient.mk F.ideal (MvPolynomial.X PlaneVar.x)
  let y := Ideal.Quotient.mk F.ideal (MvPolynomial.X PlaneVar.y)
  have hForm : CycleForm.formOfAlgebra B x y =
      orderedPointForm (fun i ↦ (algebraMap R K (p i).1, algebraMap R K (p i).2)) := by
    calc
      _ = CycleForm.formOfAlgebra P.toOperators.quotientBasis
          (Ideal.Quotient.mk P.toOperators.ideal (MvPolynomial.X PlaneVar.x))
          (Ideal.Quotient.mk P.toOperators.ideal (MvPolynomial.X PlaneVar.y)) :=
        CycleForm.formOfAlgebra_mapEquiv e P.toOperators.quotientBasis _ _
      _ = P.cycleForm := P.cycleForm_eq_quotient.symm
      _ = _ := hCycle
  intro i
  cases i
  · refine ⟨orderedAxisPolynomial p false, orderedAxisPolynomial_monic p false, ?_⟩
    rw [orderedAxisPolynomial_map]
    exact orderedAxisPolynomial_aeval_eq_zero_of_formOfAlgebra_eq B x y _ hForm false
  · refine ⟨orderedAxisPolynomial p true, orderedAxisPolynomial_monic p true, ?_⟩
    rw [orderedAxisPolynomial_map]
    exact orderedAxisPolynomial_aeval_eq_zero_of_formOfAlgebra_eq B x y _ hForm true

/-- A compatible generic Hilbert family and list of valuation-ring labels
have a lift to the ordered coefficient fibre product. -/
theorem orderedCoefficientToPoints_valuativeExistence (hn : 0 < n) :
    ValuativeCriterion.Existence (pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n)) := by
  intro d
  let a := Spec.map (CommRingCat.ofHom (algebraMap d.R d.K))
  let raw := (Spec.preimage (d.i₂ ≫ orderedPointToBase S n)).hom
  let _ : Algebra S d.R := raw.toAlgebra
  let _ : Algebra S d.K := ((algebraMap d.R d.K).comp raw).toAlgebra
  let g : d.R →ₐ[S] d.K :=
    { __ := algebraMap d.R d.K, commutes' := fun _ ↦ rfl }
  have hBaseR : d.i₂ ≫ orderedPointToBase S n =
      Spec.map (CommRingCat.ofHom (algebraMap S d.R)) := (Spec.map_preimage _).symm
  have hSpecBase : a ≫ Spec.map (CommRingCat.ofHom (algebraMap S d.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap S d.K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨p, hLabels⟩ := exists_orderedPointOf_affine_eq S d.i₂ hBaseR
  let f := d.i₁ ≫ pullback.fst (ferrersCycleMap S hn) (orderedCycleMap S n)
  have hTopLabels : d.i₁ ≫ pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n) = a ≫ d.i₂ :=
    d.commSq.w
  have hTopCycle : f ≫ ferrersCycleMap S hn = (a ≫ d.i₂) ≫ orderedCycleMap S n := by
    change (d.i₁ ≫ pullback.fst _ _) ≫ ferrersCycleMap S hn = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hTopLabels]
  have hBaseK : f ≫ ferrersToBase S hn = Spec.map (CommRingCat.ofHom (algebraMap S d.K)) := by
    rw [← ferrersCycleMap_comp_toBase, ← Category.assoc, hTopCycle, Category.assoc,
      orderedCycleMap_comp_toBase, Category.assoc, hBaseR, hSpecBase]
  obtain ⟨F, hF⟩ := exists_familyToFerrers_eq (S := S) hn f hBaseK
  have hGenericLabels : a ≫ d.i₂ =
      orderedPointOf S (fun i ↦ (algebraMap d.R d.K (p i).1, algebraMap d.R d.K (p i).2)) := by
    rw [hLabels]
    exact orderedPointOf_natural S g p
  have hFcycle : familyToFerrers (S := S) hn F ≫ ferrersCycleMap S hn =
      orderedPointOf S (fun i ↦ (algebraMap d.R d.K (p i).1, algebraMap d.R d.K (p i).2)) ≫
        orderedCycleMap S n := by
    rw [hF, hTopCycle, hGenericLabels]
  obtain ⟨F₀, _, hSpecialization⟩ := AffineFamily.exists_valuationExtension_of_monic_map F
    (valuation_axis_equations S hn F p hFcycle)
  let f₀ := familyToFerrers (S := S) hn F₀
  have hGener : a ≫ f₀ = f := by
    rw [← familyToFerrers_natural hn F₀ g]
    change familyToFerrers (S := S) hn (F₀.baseChange (algebraMap d.R d.K)) = _
    rw [hSpecialization, hF]
  have hAgreement : f₀ ≫ ferrersCycleMap S hn = d.i₂ ≫ orderedCycleMap S n := by
    apply affine_precomp_injective_of_injective (algebraMap d.R d.K) (IsFractionRing.injective d.R d.K)
    change a ≫ (f₀ ≫ ferrersCycleMap S hn) = a ≫ (d.i₂ ≫ orderedCycleMap S n)
    simp only [← Category.assoc, hGener, hTopCycle]
  let L := pullback.lift f₀ d.i₂ hAgreement
  apply CommSq.HasLift.mk'
  refine ⟨L, ?_, pullback.lift_snd _ _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact hGener
  · rw [Category.assoc, pullback.lift_snd]
    exact hTopLabels.symm

/-- The raw ordered coefficient projection is proper. -/
instance orderedCoefficientToPoints_isProper (hn : 0 < n) :
    IsProper (pullback.snd (ferrersCycleMap S hn) (orderedCycleMap S n)) :=
  orderedCoefficientToPoints_isProper_of_valuativeExistence S hn
    (orderedCoefficientToPoints_valuativeExistence S hn)

/-- The actual isospectral Hilbert scheme is proper over the ordered plane points. -/
instance isospectralToOrderedPoints_isProper [Algebra ℚ S] (hn : 0 < n) :
    IsProper (isospectralToOrderedPoints S hn) :=
  isospectralToOrderedPoints_isProper_of_orderedCoefficientToPoints S hn inferInstance

end QtSelection.Geometry.MonomialChart.Atlas
