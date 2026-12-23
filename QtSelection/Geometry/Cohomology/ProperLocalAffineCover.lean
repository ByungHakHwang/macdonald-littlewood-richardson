import QtSelection.Geometry.Cohomology.OpenHigherDirectImage
import QtSelection.Geometry.Cohomology.ProperCohomologyBound

/-!
# Proper cohomological bounds from affine charts of the base

Affine-open lifts of fibre covers can be given in pullbacks to affine
charts of the base. Open base change then gives the global bound.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

universe u

variable {X Y : Scheme.{u}}

/-- Suppose every point of the base has an affine chart such that each
fibre of the pullback is covered by `t` affine opens of the pullback.
Then higher structure direct images vanish from degree `t` onward. -/
theorem isZero_structureHigherDirectImage_of_affineChartFiberCover (f : Y ⟶ X)
    [IsProper f] (t : ℕ)
    (h : ∀ x : X, ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ X) (_ : IsOpenImmersion j),
      x ∈ j.opensRange ∧ ∀ p : Spec R, ∃ V : Fin t → (pullback j f).Opens,
        (∀ i, IsAffineOpen (V i)) ∧
          (∀ q : (pullback.fst j f).fiber p, ∃ i, (pullback.fst j f).fiberι p q ∈ V i))
    (n : ℕ) (hn : t ≤ n) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived n).obj (structureModule Y)) := by
  apply isZero_structureHigherDirectImage_of_local
  intro x
  obtain ⟨R, j, hj, hx, hcover⟩ := h x
  let U := j.opensRange
  let g := f ∣_ U
  let e := j.isoOpensRange
  have hpb : IsPullback (g ≫ e.inv) (f ⁻¹ᵁ U).ι j f := by
    apply IsOpenImmersion.isPullback
    · rw [Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
      exact (morphismRestrict_ι f U).symm
    · simp [U]
  let e' := hpb.isoPullback
  have hAffine : IsAffine U.toScheme := isAffineOpen_opensRange j
  have hProper : IsProper g := inferInstanceAs (IsProper (f ∣_ U))
  have hQC := structureUnit_isQuasicoherent (f ⁻¹ᵁ U).toScheme
  refine ⟨U, hx, isZero_rightDerivedPushforward_of_fiberAffineCover g t ?_
    (structureModule (f ⁻¹ᵁ U).toScheme) n hn⟩
  intro p
  obtain ⟨V, hV, hv⟩ := hcover (e.inv p)
  refine ⟨fun i ↦ e'.hom ⁻¹ᵁ V i, fun i ↦ (hV i).preimage e'.hom, ?_⟩
  intro q
  let z := g.fiberι p q
  have hz : g z = p := by
    have hmem : z ∈ Set.range (g.fiberι p) := ⟨q, rfl⟩
    rw [g.range_fiberι] at hmem
    exact hmem
  have he : pullback.fst j f (e'.hom z) = e.inv p := by
    have eq := congrArg (fun a : (f ⁻¹ᵁ U).toScheme ⟶ Spec R ↦ a z) hpb.isoPullback_hom_fst
    simpa only [e', Scheme.Hom.comp_apply, hz] using eq
  have he' : e'.hom z ∈ Set.range ((pullback.fst j f).fiberι (e.inv p)) := by
    rw [(pullback.fst j f).range_fiberι]
    exact he
  obtain ⟨q', hq'⟩ := he'
  obtain ⟨i, hi⟩ := hv q'
  refine ⟨i, ?_⟩
  change e'.hom z ∈ V i
  rw [← hq']
  exact hi

end QtSelection.Geometry.Cohomology
