import QtSelection.Algebra.CommonAffineLocalizationBases
import QtSelection.Geometry.Canonical.AffineLocalizationFormalSmooth
import QtSelection.Geometry.Canonical.ClosedImmersionAffinePushforward
import QtSelection.Geometry.Canonical.RegularImmersionAffineNeighborhood
import QtSelection.Geometry.Canonical.SchemeStalkCotangentRank

/-!
# Regular equations and simultaneous frames on an affine neighborhood
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open KaehlerDifferential RingTheory.Sequence
open Module (Basis)
open scoped TensorProduct

namespace QtSelection.Geometry.Canonical

universe u


variable (K : Type u) [CommRing K]

/-- The affine chart map is over exactly the algebra on its section ring
induced by the structure morphism. -/
theorem affineBaseSections_fromSpec_comp {X : Scheme.{u}} (π : X ⟶ Spec (CommRingCat.of K))
    {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ π = Spec.map ((affineBaseSections K π).app (op U)) := by
  let R := CommRingCat.of K
  calc
    hU.fromSpec ≫ π = (hU.fromSpec ≫ (π ≫ (Spec R).toSpecΓ)) ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
      simp only [Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv]
      exact (congrArg (hU.fromSpec ≫ ·) (Category.comp_id π)).symm
    _ = (hU.fromSpec ≫ X.toSpecΓ) ≫ Spec.map π.appTop ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
      rw [Scheme.toSpecΓ_naturality]
      simp only [Category.assoc]
    _ = Spec.map ((affineBaseSections K π).app (op U)) := by
      rw [hU.fromSpec_toSpecΓ, ← Spec.map_comp, ← Spec.map_comp]
      rfl

variable {X Y : Scheme.{u}} (p : Y ⟶ X) [IsFinite p] [Flat p]

private theorem finiteFlatSectionAlgebra {V : X.Opens} (hV : IsAffineOpen V) :
    letI : Algebra Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
    Module.Finite Γ(X, V) Γ(Y, p ⁻¹ᵁ V) ∧ Module.Flat Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := by
  let : Algebra Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
  refine ⟨p.finite_app V hV, ?_⟩
  change (p.app V).hom.Flat
  rw [p.app_eq_appLE (U := V)]
  exact p.flat_appLE hV (hV.preimage p) le_rfl

omit [Flat p] in
private theorem localizedPreimageBasicOpen {V : X.Opens} (hV : IsAffineOpen V) (t : Γ(X, V)) :
    letI : Algebra Γ(Y, p ⁻¹ᵁ V) Γ(Y, p ⁻¹ᵁ (X.basicOpen t)) :=
      (Y.presheaf.map (homOfLE (p.preimage_mono (X.basicOpen_le t))).op).hom.toAlgebra
    IsLocalization.Away (p.app V t) Γ(Y, p ⁻¹ᵁ (X.basicOpen t)) := by
  have hs (W : Y.Opens) (hle : W ≤ p ⁻¹ᵁ V) (he : W = Y.basicOpen (p.app V t)) :
      letI : Algebra Γ(Y, p ⁻¹ᵁ V) Γ(Y, W) :=
        (Y.presheaf.map (homOfLE hle).op).hom.toAlgebra
      IsLocalization.Away (p.app V t) Γ(Y, W) := by
    subst W
    exact (hV.preimage p).isLocalization_basicOpen (p.app V t)
  exact hs _ _ (p.preimage_basicOpen t)

private def affineStructureSectionsBasicOpenEquiv {V : X.Opens} (hV : IsAffineOpen V) (t : Γ(X, V)) :
    letI : Algebra Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
    letI : Algebra Γ(X, X.basicOpen t) Γ(Y, p ⁻¹ᵁ (X.basicOpen t)) := (p.app (X.basicOpen t)).hom.toAlgebra
    (Γ(X, X.basicOpen t) ⊗[Γ(X, V)] Γ(Y, p ⁻¹ᵁ V)) ≃ₗ[Γ(X, X.basicOpen t)]
      Γ(Y, p ⁻¹ᵁ (X.basicOpen t)) := by
  let V' := X.basicOpen t
  let A := Γ(X, V)
  let A' := Γ(X, V')
  let B := Γ(Y, p ⁻¹ᵁ V)
  let B' := Γ(Y, p ⁻¹ᵁ V')
  let a := X.presheaf.map (homOfLE (X.basicOpen_le t)).op
  let b := Y.presheaf.map (homOfLE (p.preimage_mono (X.basicOpen_le t))).op
  letI : Algebra A B := (p.app V).hom.toAlgebra
  letI : Algebra A' B' := (p.app V').hom.toAlgebra
  letI : Algebra B B' := b.hom.toAlgebra
  letI : Algebra A B' := (a ≫ p.app V').hom.toAlgebra
  letI : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (p.naturality (homOfLE (X.basicOpen_le t)).op))
  letI : IsLocalization.Away t A' := hV.isLocalization_basicOpen t
  letI : IsLocalization.Away (p.app V t) B' := localizedPreimageBasicOpen p hV t
  letI : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers t)) B' := by
    change IsLocalization ((Submonoid.powers t).map (p.app V).hom) B'
    rw [Submonoid.map_powers]
    infer_instance
  letI : Algebra.IsPushout A A' B B' := (Algebra.IsPushout.comm A B A' B').mp
    (Algebra.isPushout_of_isLocalization (Submonoid.powers t) A' B B')
  exact (Algebra.IsPushout.equiv A A' B B').toLinearEquiv

private theorem affineBaseSections_basicOpen_comp (π : X ⟶ Spec (CommRingCat.of K))
    {V : X.Opens} (t : Γ(X, V)) :
    (affineBaseSections K π).app (op V) ≫ X.presheaf.map (homOfLE (X.basicOpen_le t)).op =
      (affineBaseSections K π).app (op (X.basicOpen t)) := by
  have h := (affineBaseSections K π).naturality (homOfLE (X.basicOpen_le t)).op
  rw [Functor.const_obj_map] at h
  exact h.symm.trans (Category.id_comp _)

private def affineKaehlerBasicOpenEquiv (π : X ⟶ Spec (CommRingCat.of K))
    {V : X.Opens} (hV : IsAffineOpen V) (t : Γ(X, V)) :
    letI : Algebra K Γ(X, V) := ((affineBaseSections K π).app (op V)).hom.toAlgebra
    letI : Algebra K Γ(X, X.basicOpen t) := ((affineBaseSections K π).app (op (X.basicOpen t))).hom.toAlgebra
    (Γ(X, X.basicOpen t) ⊗[Γ(X, V)] Ω[Γ(X, V)⁄K]) ≃ₗ[Γ(X, X.basicOpen t)] Ω[Γ(X, X.basicOpen t)⁄K] := by
  let A := Γ(X, V)
  let A' := Γ(X, X.basicOpen t)
  letI : Algebra K A := ((affineBaseSections K π).app (op V)).hom.toAlgebra
  letI : Algebra K A' := ((affineBaseSections K π).app (op (X.basicOpen t))).hom.toAlgebra
  letI : IsScalarTower K A A' := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom (affineBaseSections_basicOpen_comp K π t)).symm
  letI : IsLocalization.Away t A' := hV.isLocalization_basicOpen t
  letI : Algebra.FormallyEtale A A' := Algebra.FormallyEtale.of_isLocalization (.powers t)
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A A'

/-- Around a point of an affine open of the base, the differential module
and the algebra of a finite flat inverse image have finite bases on the same
distinguished open. The differential basis has the rank of the actual stalk. -/
theorem exists_affineBasicOpen_kaehler_and_finiteFlat_bases [IsLocallyNoetherian X]
    (π : X ⟶ Spec (CommRingCat.of K)) {V : X.Opens} (hV : IsAffineOpen V) (x : X) (hx : x ∈ V)
    (hSmooth : ((affineBaseSections K π).app (op V)).hom.FormallySmooth)
    (hFinite : ((affineBaseSections K π).app (op V)).hom.EssFiniteType)
    (r : ℕ) (hRank : structureStalkCotangentRank π x = r) :
    ∃ t : Γ(X, V), x ∈ X.basicOpen t ∧
      letI : Algebra K Γ(X, X.basicOpen t) := ((affineBaseSections K π).app (op (X.basicOpen t))).hom.toAlgebra
      letI : Algebra Γ(X, X.basicOpen t) Γ(Y, p ⁻¹ᵁ (X.basicOpen t)) := (p.app (X.basicOpen t)).hom.toAlgebra
      Nonempty (Basis (Fin r) Γ(X, X.basicOpen t) Ω[Γ(X, X.basicOpen t)⁄K]) ∧
        ∃ l : ℕ, Nonempty (Basis (Fin l) Γ(X, X.basicOpen t) Γ(Y, p ⁻¹ᵁ (X.basicOpen t))) := by
  let A := Γ(X, V)
  let B := Γ(Y, p ⁻¹ᵁ V)
  let : Algebra K A := ((affineBaseSections K π).app (op V)).hom.toAlgebra
  let : Algebra A B := (p.app V).hom.toAlgebra
  let : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let : Algebra.FormallySmooth K A := RingHom.formallySmooth_algebraMap.mp hSmooth
  let : Algebra.EssFiniteType K A := RingHom.essFiniteType_algebraMap.mp hFinite
  let : Module.Finite A B := (finiteFlatSectionAlgebra p hV).1
  let : Module.Flat A B := (finiteFlatSectionAlgebra p hV).2
  let : Module.FinitePresentation A B := Module.finitePresentation_of_finite A B
  let q := hV.primeIdealOf ⟨x, hx⟩
  let L := Localization.AtPrime q.asIdeal
  let : Module.Free L (L ⊗[A] Ω[A⁄K]) := Module.free_of_flat_of_isLocalRing
  let : Module.Free L (L ⊗[A] B) := Module.free_of_flat_of_isLocalRing
  have hQ : Module.finrank L (L ⊗[A] Ω[A⁄K]) = r := by
    let a := affineBaseSections_fromSpec_comp K π hV
    have hA := structureStalk_affineKaehler_finrank π hV.fromSpec a q
    have hx' : hV.fromSpec q = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
    change structureStalkCotangentRank π (hV.fromSpec q) = Module.rankAtStalk Ω[A⁄K] q at hA
    rw [hx'] at hA
    rw [← Module.rankAtStalk_eq_finrank_tensorProduct, ← hA, hRank]
  let l := Module.finrank L (L ⊗[A] B)
  let c := (Module.finBasis L (L ⊗[A] Ω[A⁄K])).reindex (finCongr hQ)
  let b := Module.finBasis L (L ⊗[A] B)
  let M : Bool → Type u := fun j ↦ if j then B else Ω[A⁄K]
  let I : Bool → Type := fun j ↦ if j then Fin l else Fin r
  let (j : Bool) : AddCommGroup (M j) := by cases j <;> dsimp [M] <;> infer_instance
  let (j : Bool) : Module A (M j) := by cases j <;> dsimp [M] <;> infer_instance
  let (j : Bool) : Module.FinitePresentation A (M j) := by cases j <;> dsimp [M] <;> infer_instance
  let (j : Bool) : Finite (I j) := by cases j <;> dsimp [I] <;> infer_instance
  have hBases (j : Bool) : Basis (I j) L (L ⊗[A] M j) := by
    cases j
    · exact c
    · exact b
  obtain ⟨t₀, _, ht⟩ := QtSelection.Algebra.exists_commonAwayTensorBases M I q.asIdeal.primeCompl 1 hBases
  let t : A := t₀
  have hMem : x ∈ X.basicOpen t := by
    rw [← show hV.fromSpec q = x from hV.fromSpec_primeIdealOf ⟨x, hx⟩]
    change q ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen t
    rw [hV.fromSpec_preimage_basicOpen]
    exact t₀.property
  refine ⟨t, hMem, ?_⟩
  let A' := Γ(X, X.basicOpen t)
  let : IsLocalization.Away t A' := hV.isLocalization_basicOpen t
  let : Algebra K A' := ((affineBaseSections K π).app (op (X.basicOpen t))).hom.toAlgebra
  let : Algebra A' Γ(Y, p ⁻¹ᵁ (X.basicOpen t)) := (p.app (X.basicOpen t)).hom.toAlgebra
  let c' := QtSelection.Algebra.basisAwayTensorOfDvd (D := A') (dvd_refl t) (ht false).some
  let b' := QtSelection.Algebra.basisAwayTensorOfDvd (D := A') (dvd_refl t) (ht true).some
  exact ⟨⟨c'.map (affineKaehlerBasicOpenEquiv K π hV t)⟩,
    l, ⟨b'.map (affineStructureSectionsBasicOpenEquiv p hV t)⟩⟩

section ClosedImmersion

variable {Z : Scheme.{u}} (i : X ⟶ Z) [IsClosedImmersion i] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Z] (π : Z ⟶ Spec (CommRingCat.of K))

omit [IsLocallyNoetherian Z] in
private theorem affineBaseSections_essFiniteType_basicOpen {U : Z.Opens} (hU : IsAffineOpen U)
    (s : Γ(Z, U)) (h : ((affineBaseSections K π).app (op U)).hom.EssFiniteType) :
    ((affineBaseSections K π).app (op (Z.basicOpen s))).hom.EssFiniteType := by
  let R := Γ(Z, U)
  let R' := Γ(Z, Z.basicOpen s)
  let _ : IsLocalization.Away s R' := hU.isLocalization_basicOpen s
  let a := Z.presheaf.map (homOfLE (Z.basicOpen_le s)).op
  have ha : a.hom.EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr (Algebra.EssFiniteType.of_isLocalization R' (.powers s))
  exact (congrArg (fun g ↦ g.hom.EssFiniteType) (affineBaseSections_basicOpen_comp K π s)).mp (h.comp ha)

/-- A closed immersion with regular equations at a stalk has an affine
neighborhood carrying those equations and both finite source frames. -/
theorem exists_regularClosedImmersion_affineFrames {U : Z.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : i x ∈ U) (c r : ℕ)
    (ha : ∃ a : List (Z.presheaf.stalk (i x)), a.length = c ∧
      Ideal.ofList a = RingHom.ker (i.stalkMap x).hom ∧ IsRegular (Z.presheaf.stalk (i x)) a)
    (hRank : structureStalkCotangentRank (i ≫ π) x = r)
    (hAmbient : ((affineBaseSections K π).app (op U)).hom.FormallySmooth)
    (hFinite : ((affineBaseSections K π).app (op U)).hom.EssFiniteType)
    (hSource : ((affineBaseSections K (i ≫ π)).app (op (i ⁻¹ᵁ U))).hom.FormallySmooth) :
    ∃ W : Z.Opens, W ≤ U ∧ i x ∈ W ∧ IsAffineOpen W ∧
      ((affineBaseSections K π).app (op W)).hom.FormallySmooth ∧
      ((affineBaseSections K (i ≫ π)).app (op (i ⁻¹ᵁ W))).hom.FormallySmooth ∧
      (∃ b : List Γ(Z, W), b.length = c ∧ Ideal.ofList b = RingHom.ker (i.app W).hom ∧
        IsWeaklyRegular Γ(Z, W) b) ∧
      letI : Algebra K Γ(X, i ⁻¹ᵁ W) := ((affineBaseSections K (i ≫ π)).app (op (i ⁻¹ᵁ W))).hom.toAlgebra
      letI : Algebra Γ(X, i ⁻¹ᵁ W) Γ(Y, p ⁻¹ᵁ (i ⁻¹ᵁ W)) := (p.app (i ⁻¹ᵁ W)).hom.toAlgebra
      Nonempty (Basis (Fin r) Γ(X, i ⁻¹ᵁ W) Ω[Γ(X, i ⁻¹ᵁ W)⁄K]) ∧
        ∃ l : ℕ, Nonempty (Basis (Fin l) Γ(X, i ⁻¹ᵁ W) Γ(Y, p ⁻¹ᵁ (i ⁻¹ᵁ W))) := by
  let : IsNoetherianRing Γ(Z, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨a, haLen, haGen, haReg⟩ := ha
  obtain ⟨s, b, hs, hbLen, hbGen, hbReg⟩ :=
    exists_regularClosedImmersion_principalNeighborhood i hU x hx a haGen haReg
  let U₁ := Z.basicOpen s
  let V₁ := i ⁻¹ᵁ U₁
  let hU₁ := hU.basicOpen s
  let hV₁ := hU₁.preimage i
  have hsSmooth : ((affineBaseSections K (i ≫ π)).app (op V₁)).hom.FormallySmooth := by
    change ((affineBaseSections K (i ≫ π)).app (op (i ⁻¹ᵁ Z.basicOpen s))).hom.FormallySmooth
    rw [i.preimage_basicOpen s]
    exact affineBaseSections_formallySmooth_basicOpen K (i ≫ π) (hU.preimage i) (i.app U s) hSource
  have hsFinite : ((affineBaseSections K (i ≫ π)).app (op V₁)).hom.EssFiniteType := by
    let h := affineBaseSections_essFiniteType_basicOpen K π hU s hFinite
    let hApp := RingHom.FiniteType.of_surjective (i.app U₁).hom (i.app_surjective U₁ hU₁)
    exact (congrArg (fun g ↦ g.hom.EssFiniteType) (affineBaseSections_comp_schemeApp K i π U₁)).mpr
      (h.comp hApp.essFiniteType)
  obtain ⟨t, ht, hBases⟩ := exists_affineBasicOpen_kaehler_and_finiteFlat_bases K p (i ≫ π) hV₁ x hs
    hsSmooth hsFinite r hRank
  obtain ⟨v, hv⟩ := i.app_surjective U₁ hU₁ t
  subst t
  let W := Z.basicOpen v
  have hPoint : i x ∈ W := by
    change x ∈ i ⁻¹ᵁ Z.basicOpen v
    rw [i.preimage_basicOpen v]
    exact ht
  refine ⟨W, (Z.basicOpen_le v).trans (Z.basicOpen_le s), hPoint, hU₁.basicOpen v, ?_, ?_, ?_, ?_⟩
  · exact affineBaseSections_formallySmooth_basicOpen K π hU₁ v
      (affineBaseSections_formallySmooth_basicOpen K π hU s hAmbient)
  · change ((affineBaseSections K (i ≫ π)).app (op (i ⁻¹ᵁ Z.basicOpen v))).hom.FormallySmooth
    rw [i.preimage_basicOpen v]
    exact affineBaseSections_formallySmooth_basicOpen K (i ≫ π) hV₁ (i.app U₁ v) hsSmooth
  · let f := Z.presheaf.map (homOfLE (Z.basicOpen_le v)).op
    let _ : IsLocalization.Away v Γ(Z, W) := hU₁.isLocalization_basicOpen v
    let _ : Module.Flat Γ(Z, U₁) Γ(Z, W) := IsLocalization.flat _ (.powers v)
    refine ⟨b.map f.hom, by rw [List.length_map, hbLen, haLen], ?_, hbReg.toIsWeaklyRegular.of_flat⟩
    rw [← Ideal.map_ofList, hbGen]
    exact (closedImmersion_basicOpenKernel_eq_map_app i hU₁ v).symm
  · change (let V := i ⁻¹ᵁ Z.basicOpen v
      letI : Algebra K Γ(X, V) := ((affineBaseSections K (i ≫ π)).app (op V)).hom.toAlgebra
      letI : Algebra Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
      Nonempty (Basis (Fin r) Γ(X, V) Ω[Γ(X, V)⁄K]) ∧
        ∃ l : ℕ, Nonempty (Basis (Fin l) Γ(X, V) Γ(Y, p ⁻¹ᵁ V)))
    rw [i.preimage_basicOpen v]
    exact hBases

end ClosedImmersion

end QtSelection.Geometry.Canonical
