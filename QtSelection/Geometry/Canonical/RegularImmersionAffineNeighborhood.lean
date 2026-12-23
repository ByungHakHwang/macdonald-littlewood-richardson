import QtSelection.Algebra.RegularSequenceLocalizationNeighborhood
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Spreading regular equations of an actual closed immersion

On an affine open, both the stalk kernel and the kernel on a principal open
are extensions of the kernel on sections. A regular list in the stalk can
therefore be spread to actual section equations on a principal neighborhood.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite RingTheory.Sequence TopologicalSpace

namespace QtSelection.Geometry.Canonical

universe u


variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U : Y.Opens} (hU : IsAffineOpen U)

include hU

/-- The kernel of the actual stalk map is the extension of the affine
section kernel along the germ map. -/
theorem closedImmersion_stalkKernel_eq_map_app (x : X) (hx : i x ∈ U) :
    RingHom.ker (i.stalkMap x).hom =
      (RingHom.ker (i.app U).hom).map (Y.presheaf.germ U (i x) hx).hom := by
  let V := i ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage i
  let p := (hU.primeIdealOf ⟨i x, hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  let R := Γ(Y, U)
  let C := Γ(X, V)
  let A := Y.presheaf.stalk (i x)
  let B := X.presheaf.stalk x
  let f := (i.app U).hom
  let g := (i.stalkMap x).hom
  let _ : Algebra R A := Y.presheaf.algebra_section_stalk ⟨i x, hx⟩
  let _ : Algebra C B := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let _ : p.IsPrime := (hU.primeIdealOf ⟨i x, hx⟩).isPrime
  let _ : q.IsPrime := (hV.primeIdealOf ⟨x, hx⟩).isPrime
  let _ : IsLocalization p.primeCompl A := hU.isLocalization_stalk ⟨i x, hx⟩
  let _ : IsLocalization q.primeCompl B := hV.isLocalization_stalk ⟨x, hx⟩
  have hp : q.comap f = p := by
    have he := congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV (le_refl V) hx)
    have hApp : i.appLE U V (le_refl V) = i.app U := by
      change i.app U ≫ X.presheaf.map (homOfLE (le_refl V)).op = i.app U
      calc
        _ = i.app U ≫ X.presheaf.map (𝟙 (op V)) :=
          congrArg (fun k : op V ⟶ op V ↦ i.app U ≫ X.presheaf.map k) (Subsingleton.elim _ _)
        _ = i.app U ≫ 𝟙 Γ(X, V) :=
          congrArg (fun k : Γ(X, V) ⟶ Γ(X, V) ↦ i.app U ≫ k) (X.presheaf.map_id _)
        _ = _ := Category.comp_id _
    change q.comap (i.appLE U V (le_refl V)).hom = p at he
    exact (congrArg (fun k : Γ(Y, U) ⟶ Γ(X, V) ↦ q.comap k.hom) hApp).symm.trans he
  have hMp : p.primeCompl = (q.comap f).primeCompl := by
    ext r
    simp only [Ideal.mem_primeCompl_iff, hp]
  have hM : p.primeCompl.map f = q.primeCompl := (congrArg (Submonoid.map f) hMp).trans
    (q.map_primeCompl_comap_of_surjective f (i.app_surjective U hU))
  let l : A →+* B := IsLocalization.map B f (hM.symm ▸ p.primeCompl.le_comap_map)
  have hComm : g.comp (algebraMap R A) = (algebraMap C B).comp f :=
    congrArg CommRingCat.Hom.hom (i.germ_stalkMap U x hx)
  have hg : g = l := IsLocalization.ringHom_ext p.primeCompl
    (hComm.trans (IsLocalization.map_comp _).symm)
  change RingHom.ker g = (RingHom.ker f).map (algebraMap R A)
  exact (congrArg RingHom.ker hg).trans (IsLocalization.ker_map B f hM)

/-- On a principal open inside an affine open, the kernel of the actual
section map is the extension of the original section kernel. -/
theorem closedImmersion_basicOpenKernel_eq_map_app (s : Γ(Y, U)) :
    RingHom.ker (i.app (Y.basicOpen s)).hom =
      (RingHom.ker (i.app U).hom).map
        (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom := by
  let V := i ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage i
  let s' := i.app U s
  let A := Γ(Y, Y.basicOpen s)
  let B := Γ(X, X.basicOpen s')
  let f := (i.app U).hom
  let _ : IsLocalization.Away s A := hU.isLocalization_basicOpen s
  let _ : IsLocalization.Away s' B := hV.isLocalization_basicOpen s'
  let l := IsLocalization.Away.map A B f s
  let e := X.presheaf.mapIso (eqToIso (i.preimage_basicOpen s)).op
  have he : i.app (Y.basicOpen s) = CommRingCat.ofHom l ≫ e.hom :=
    hU.app_basicOpen_eq_away_map i hV s
  have hM : (Submonoid.powers s).map f = Submonoid.powers s' := Submonoid.map_powers f s
  have hl : RingHom.ker l = (RingHom.ker f).map (algebraMap Γ(Y, U) A) :=
    IsLocalization.ker_map B f hM
  have hker : RingHom.ker (i.app (Y.basicOpen s)).hom = RingHom.ker l :=
    (congrArg (fun g ↦ RingHom.ker g.hom) he).trans
      (RingHom.ker_comp_of_injective l e.commRingCatIsoToRingEquiv.injective)
  exact hker.trans hl

/-- A regular presentation of the stalk kernel spreads to a principal affine
neighborhood through the same number of equations. -/
theorem exists_regularClosedImmersion_principalNeighborhood [IsNoetherianRing Γ(Y, U)]
    (x : X) (hx : i x ∈ U) (a : List (Y.presheaf.stalk (i x)))
    (hGen : Ideal.ofList a = RingHom.ker (i.stalkMap x).hom)
    (hReg : IsRegular (Y.presheaf.stalk (i x)) a) :
    ∃ (s : Γ(Y, U)) (b : List Γ(Y, Y.basicOpen s)),
      i x ∈ Y.basicOpen s ∧ b.length = a.length ∧
      Ideal.ofList b = RingHom.ker (i.app (Y.basicOpen s)).hom ∧
        IsRegular Γ(Y, Y.basicOpen s) b := by
  let R := Γ(Y, U)
  let L := Y.presheaf.stalk (i x)
  let p := hU.primeIdealOf ⟨i x, hx⟩
  let _ : Algebra R L := Y.presheaf.algebra_section_stalk ⟨i x, hx⟩
  let _ : IsLocalization p.asIdeal.primeCompl L := hU.isLocalization_stalk ⟨i x, hx⟩
  let I := RingHom.ker (i.app U).hom
  have ha : Ideal.ofList a = I.map (algebraMap R L) :=
    hGen.trans (closedImmersion_stalkKernel_eq_map_app i hU x hx)
  obtain ⟨s, b, hLen, hb, he⟩ :=
    QtSelection.Algebra.exists_regularEquations_away_of_localizedRegularList p.asIdeal.primeCompl I a ha hReg
  let A := Localization.Away (s : R)
  let T := Γ(Y, Y.basicOpen (s : R))
  let _ : IsLocalization.Away (s : R) T := hU.isLocalization_basicOpen (s : R)
  let e : A ≃ₐ[R] T := IsLocalization.algEquiv (.powers (s : R)) A T
  have hA : e.toRingHom.comp (algebraMap R A) = algebraMap R T := RingHom.ext e.commutes
  let c := (b.map (algebraMap R A)).map e.toRingEquiv
  have hs : hU.fromSpec p ∈ Y.basicOpen (s : R) := by
    change p ∈ hU.fromSpec ⁻¹ᵁ Y.basicOpen (s : R)
    rw [hU.fromSpec_preimage_basicOpen]
    exact s.property
  refine ⟨s, c, ?_, ?_, ?_, ?_⟩
  · simpa only [p, hU.fromSpec_primeIdealOf] using hs
  · simpa only [c, List.length_map] using hLen
  · change Ideal.ofList ((b.map (algebraMap R A)).map e.toRingHom) = _
    rw [← Ideal.map_ofList, ← he, Ideal.map_map, hA]
    exact (closedImmersion_basicOpenKernel_eq_map_app i hU (s : R)).symm
  · exact (e.toRingEquiv.toAddEquiv.isRegular_congr (List.forall₂_map_right_iff.mpr <|
      List.forall₂_same.mpr fun t _ r ↦ e.map_mul t r)).mp hb

end QtSelection.Geometry.Canonical
