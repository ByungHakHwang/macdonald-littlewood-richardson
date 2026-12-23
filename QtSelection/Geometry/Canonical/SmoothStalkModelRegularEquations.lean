import QtSelection.Geometry.Canonical.EssentiallySmoothConormalRank
import QtSelection.Geometry.Canonical.SmoothClosedImmersionLocalization

/-!
# Regular equations and their number from a localized affine stalk model
-/

noncomputable section

open KaehlerDifferential RingTheory.Sequence
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u

set_option quotPrecheck false
set_option hygiene false
local notation "J" => RingHom.ker (algebraMap S U)
set_option hygiene true

variable {K A B S U : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing U]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra.FiniteType K A]
  [Algebra K S] [Algebra K U] [Algebra S U] [IsScalarTower K S U]
  [Algebra.FormallySmooth K S] [Algebra.FormallySmooth K U]
  [IsLocalRing S] [IsLocalRing U]

omit [IsLocalRing S] in
/-- A surjection between smooth local algebras has regular equations when
the ambient algebra is a prime stalk of a localization of a finite-type algebra. -/
theorem exists_regular_equations_of_smooth_stalkModel
    (M : Submonoid A) [IsLocalization M B] (p : Ideal B) [p.IsPrime]
    (e : S ≃ₐ[K] Localization.AtPrime p) (hs : Function.Surjective (algebraMap S U)) :
    ∃ a : List S, Ideal.ofList a = J ∧ IsRegular S a := by
  let T := Localization.AtPrime p
  let f : T →ₐ[K] U := (Algebra.ofId S U |>.restrictScalars K).comp e.symm.toAlgHom
  let I := RingHom.ker f.toRingHom
  have hSurj : Function.Surjective f := hs.comp e.symm.surjective
  have hI : I ≤ IsLocalRing.maximalIdeal T :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top f.toRingHom)
  let : Algebra.IsSmoothAt K p := Algebra.FormallySmooth.of_equiv e
  let : Algebra.FormallySmooth K (T ⧸ I) :=
    Algebra.FormallySmooth.of_equiv (Ideal.quotientKerAlgEquivOfSurjective hSurj).symm
  obtain ⟨a, ha, hr⟩ := exists_regular_equations_at_localization_of_smooth_point (K := K) M p I hI
  let d := e.symm.toRingEquiv
  refine ⟨a.map d, ?_, ?_⟩
  · change Ideal.ofList (a.map d.toRingHom) = J
    rw [← Ideal.map_ofList, ha, ← show Ideal.comap d.symm.toRingHom I = Ideal.map d.toRingHom I from
      Ideal.comap_symm d, show I = RingHom.ker f.toRingHom from rfl, RingHom.comap_ker]
    congr 1
    ext s
    exact congrArg (algebraMap S U) (e.symm_apply_apply s)
  · exact (d.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr <|
      List.forall₂_same.mpr fun t _ s ↦ d.map_mul t s)).mp hr

/-- The length of a regular presentation of a smooth quotient is determined
by the two cotangent ranks. -/
theorem regular_equations_length_of_cotangent_ranks
    [Algebra.EssFiniteType K S] [Algebra.EssFiniteType K U]
    (hs : Function.Surjective (algebraMap S U))
    (a : List S) (ha : Ideal.ofList a = J) (hReg : IsRegular S a)
    {n : ℕ} (hRank : Module.finrank S Ω[S⁄K] = n + Module.finrank U Ω[U⁄K]) :
    a.length = n := by
  let g : Fin a.length → S := a.get
  have hg : List.ofFn g = a := List.ofFn_get a
  have hZero (i : Fin a.length) : algebraMap S U (g i) = 0 := by
    apply RingHom.mem_ker.mp
    rw [← ha]
    exact Ideal.subset_span (List.get_mem a i)
  let I : Ideal S := Ideal.span (Set.range (Koszul.finEquations g))
  have hI : I = J := by
    rw [← ha]
    apply congrArg Ideal.span
    ext t
    change (∃ i : Koszul.KoszulFin.{u} a.length, g i.down = t) ↔ t ∈ a
    rw [List.mem_iff_get]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.down, hi⟩, fun ⟨i, hi⟩ ↦ ⟨ULift.up i, hi⟩⟩
  let h := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl U U) (LinearEquiv.ofEq I J hI)
  let b := ((Koszul.pointConormalBasis U g (hg.symm ▸ hReg).toIsWeaklyRegular hZero).reindex Equiv.ulift).map h
  let : Module.Free U (U ⊗[S] J) := Module.Free.of_basis b
  let : Module.Finite U (U ⊗[S] J) := Module.Finite.of_basis b
  let : Module.Free S Ω[S⁄K] := Module.free_of_flat_of_isLocalRing
  let : Module.Free U Ω[U⁄K] := Module.free_of_flat_of_isLocalRing
  have hAmbient : Module.finrank U (U ⊗[S] Ω[S⁄K]) = n + Module.finrank U Ω[U⁄K] := by
    rw [Module.finrank_baseChange, hRank]
  have hConormal := finrank_conormal_of_cotangent_ranks K S U hs hAmbient rfl
  simpa only [Module.finrank_eq_card_basis b, Fintype.card_fin] using hConormal

end QtSelection.Geometry.Canonical
