import QtSelection.Geometry.Polygraph.ClusterBaseChange

/-!
# Restricting intersections of ideals to a partially separated component
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

private theorem iInf_eq_subtype_of_eq_top {σ L : Type*} [CompleteLattice L]
    (F : σ → L) (p : σ → Prop) (hTop : ∀ s, ¬ p s → F s = ⊤) :
    (⨅ s, F s) = ⨅ s : Subtype p, F s.val := by
  apply le_antisymm
  · exact le_iInf fun s ↦ iInf_le _ s.val
  · apply le_iInf
    intro s
    by_cases hs : p s
    · exact iInf_le (fun t : Subtype p ↦ F t.val) ⟨s, hs⟩
    · rw [hTop s hs]
      exact le_top

variable (R : Type*) [CommRing R] (ι κ : Type*) [Finite ι] [Finite κ]
variable (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S]
variable [Module.Flat (OrderedRing R ι) S]
variable {γ : Type*} [Finite γ] (group : ι → γ)

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "U" => S ⊗[B] A

local instance groupedTensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing

local notation "J" => groupedAssignmentIdeal R ι κ S group

variable (hSeparated : ∀ ⦃i j : ι⦄, group i ≠ group j →
  IsUnit (algebraMap (OrderedRing R ι) S
    (MvPolynomial.X (i, true) - MvPolynomial.X (j, true))))

include hSeparated in
/-- Pulling a finite or infinite intersection of ideals to a grouped component
commutes with intersection. -/
theorem map_iInf_groupedAssignmentQuotient {σ : Type*} (I : σ → Ideal U) (g : κ → γ) :
    (⨅ s, I s).map (Ideal.Quotient.mk (J g)) =
      ⨅ s, (I s).map (Ideal.Quotient.mk (J g)) := by
  let e := groupedBaseChangeEquiv R ι κ S group hSeparated
  let iso := e.idealComapOrderIso.symm.trans (Ideal.piOrderIso (R := fun g : κ → γ ↦ U ⧸ J g))
  have hIso (L : Ideal U) : iso L g = L.map (Ideal.Quotient.mk (J g)) := by
    change (L.map e.toRingHom).map (Pi.evalRingHom (fun g : κ → γ ↦ U ⧸ J g) g) = _
    rw [Ideal.map_map]
    rfl
  have hm := congrFun (iso.map_iInf I) g
  rw [hIso, iInf_apply] at hm
  simpa only [hIso] using hm

omit [Module.Flat (OrderedRing R ι) S] [Finite γ] in
include hSeparated in
/-- Contributions from ideals supported on a different grouped component
become the whole ring after restriction to this component. -/
theorem map_groupedAssignmentQuotient_eq_top_of_other (I : Ideal U) {g g' : κ → γ}
    (hne : g' ≠ g) (hI : J g' ≤ I) :
    I.map (Ideal.Quotient.mk (J g)) = ⊤ := by
  have hp := pairwise_isCoprime_groupedAssignmentIdeal R ι κ S group hSeparated hne
  have hSup : I ⊔ J g = ⊤ := top_unique <|
    (Ideal.isCoprime_iff_sup_eq.mp hp).ge.trans (sup_le_sup_right hI _)
  have hm := congrArg (Ideal.map (Ideal.Quotient.mk (J g))) hSup
  simpa only [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_top] using hm

include hSeparated in
/-- In the grouped quotient, only the ideals from this group contribute to the intersection. -/
theorem map_iInf_groupedAssignmentQuotient_supported {σ : Type*}
    (I : σ → Ideal U) (support : σ → (κ → γ)) (hI : ∀ s, J (support s) ≤ I s) (g : κ → γ) :
    (⨅ s, I s).map (Ideal.Quotient.mk (J g)) =
      ⨅ s : {s // support s = g}, (I s.val).map (Ideal.Quotient.mk (J g)) := by
  rw [map_iInf_groupedAssignmentQuotient R ι κ S group hSeparated]
  let L := Ideal (U ⧸ J g)
  let F : σ → L := fun s ↦ (I s).map (Ideal.Quotient.mk (J g))
  let p : σ → Prop := fun s ↦ support s = g
  have hTop (s : σ) (hs : ¬ p s) : F s = ⊤ :=
    map_groupedAssignmentQuotient_eq_top_of_other R ι κ S group hSeparated (I s) hs (hI s)
  exact iInf_eq_subtype_of_eq_top F p hTop

include hSeparated in
/-- Radical membership on the partially separated product is tested on its grouped quotients. -/
theorem isRadical_of_groupedAssignmentQuotients (I : Ideal U)
    (h : ∀ g : κ → γ, (I.map (Ideal.Quotient.mk (J g))).IsRadical) : I.IsRadical := by
  let e := groupedBaseChangeEquiv R ι κ S group hSeparated
  let I' := I.map e.toRingHom
  let Q (g : κ → γ) := U ⧸ J g
  let f (g : κ → γ) := Pi.evalRingHom Q g
  have hPart (g : κ → γ) : ((I').map (f g)).IsRadical := by
    have he : (f g).comp e.toRingHom = Ideal.Quotient.mk (J g) := rfl
    change ((I.map e.toRingHom).map (f g)).IsRadical
    rw [Ideal.map_map, he]
    exact h g
  have hPi : Ideal.pi (fun g ↦ (I').map (f g)) = I' :=
    (Ideal.piOrderIso (R := Q)).symm_apply_apply I'
  have hRad : I'.IsRadical := by
    rw [← hPi]
    intro a ha
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
    exact fun g ↦ hPart g (Ideal.mem_radical_iff.mpr ⟨n, hn g⟩)
  have hBack := hRad.comap e.toRingHom
  rwa [Ideal.comap_map_of_bijective e.toRingHom e.bijective] at hBack

include hSeparated in
/-- Ideals in the partially separated ring are determined by their images in
the grouped components. -/
theorem ideal_eq_of_map_groupedAssignmentQuotients {I L : Ideal U}
    (h : ∀ g : κ → γ, I.map (Ideal.Quotient.mk (J g)) = L.map (Ideal.Quotient.mk (J g))) : I = L := by
  let e := groupedBaseChangeEquiv R ι κ S group hSeparated
  let Q (g : κ → γ) := U ⧸ J g
  let iso := e.idealComapOrderIso.symm.trans (Ideal.piOrderIso (R := Q))
  have hMap (M : Ideal U) (g : κ → γ) : iso M g = M.map (Ideal.Quotient.mk (J g)) := by
    change (M.map e.toRingHom).map (Pi.evalRingHom Q g) = _
    rw [Ideal.map_map]
    rfl
  apply iso.injective
  funext g
  rw [hMap, hMap, h g]

end QtSelection.Geometry.Polygraph
