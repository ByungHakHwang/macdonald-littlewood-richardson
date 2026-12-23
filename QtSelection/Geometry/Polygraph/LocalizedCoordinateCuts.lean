import QtSelection.Geometry.Polygraph.LocalizedAssignmentFamilies
import QtSelection.Geometry.Polygraph.OrderedHorizontalCuts

/-!
# Localizing the section ideals of a polygraph arrangement
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace QtSelection.Geometry.Polygraph

section Localization

variable {A B U W : Type*} [CommRing A] [CommRing B] [CommRing U] [CommRing W]
variable [Algebra A U] [Algebra B W]
variable (D : Submonoid A) (E : Submonoid B) [IsLocalization D U] [IsLocalization E W]

/-- When the target denominators are exactly the images of the source denominators,
localization commutes with pulling an ideal back along a compatible ring map. -/
theorem map_comap_eq_comap_map_localization (f : A →+* B) (f' : U →+* W)
    (hDenominators : D.map f.toMonoidHom = E)
    (hCompat : f'.comp (algebraMap A U) = (algebraMap B W).comp f) (I : Ideal B) :
    (I.comap f).map (algebraMap A U) = (I.map (algebraMap B W)).comap f' := by
  have h : D ≤ E.comap f :=
    (Submonoid.le_comap_map D).trans (le_of_eq (congrArg (Submonoid.comap f.toMonoidHom) hDenominators))
  have hMap : IsLocalization.map W f h = f' :=
    IsLocalization.map_unique h f' (fun a ↦ DFunLike.congr_fun hCompat a)
  rw [← hMap]
  ext u
  obtain ⟨a, d, rfl⟩ := IsLocalization.exists_mk'_eq D u
  rw [Ideal.mem_comap]
  have hm : IsLocalization.map W f h (IsLocalization.mk' U a d) =
      IsLocalization.mk' W (f a) ⟨f d, h d.property⟩ :=
    IsLocalization.map_mk' h a d
  rw [hm, IsLocalization.mk'_mem_map_algebraMap_iff D, IsLocalization.mk'_mem_map_algebraMap_iff E]
  constructor
  · rintro ⟨m, hm, hma⟩
    exact ⟨f m, h hm, by rw [← map_mul]; exact hma⟩
  · rintro ⟨n, hn, hna⟩
    rw [← hDenominators] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    refine ⟨m, hm, ?_⟩
    change f (m * a) ∈ I
    rwa [map_mul]

end Localization

variable (R : Type*) [CommRing R] (ι κ : Type*) [DecidableEq ι]
variable [Finite ι] [Finite κ] (S : Type*) [CommRing S] [Algebra (OrderedRing R ι) S]
variable (D : Submonoid (OrderedRing R ι)) [hLocalization : IsLocalization D S]

local notation "B" => OrderedRing R ι
local notation "A" => CoordinateRing R ι κ
local notation "U" => S ⊗[B] A
local notation "d" => Submonoid.map (algebraMap B A) D
local notation "u" => familyTensorInclude R ι κ S

local instance tensorCommRing : CommRing U := Algebra.TensorProduct.instCommRing
local instance tensorRightAlgebra : Algebra A U := Algebra.TensorProduct.rightAlgebra

/-- A coordinate subspace inside one localized assignment section. -/
def localizedSectionCutIdeal (f : κ → ι) (T : Finset ι) : Ideal U :=
  ((orderedHorizontalIdeal R ι T).map (algebraMap B S)).comap (evaluateSection R ι κ S f).toRingHom

/-- The arrangement obtained by keeping only the chosen assignment sections. -/
def filteredArrangementIdeal (m : ℕ) (original : Finset ι) (added : Finset κ) (F : Set (κ → ι)) :
    Ideal A :=
  ⨅ c : {c : ArrangementSection ι κ m original added // c.val.1 ∈ F},
    RingHom.ker (arrangementSectionEval R ι κ c.val).toRingHom

include D hLocalization in
theorem map_arrangementSectionKernel_eq_localizedCut {m : ℕ} {original : Finset ι} {added : Finset κ}
    (c : ArrangementSection ι κ m original added) :
    (RingHom.ker (arrangementSectionEval R ι κ c).toRingHom).map u =
      localizedSectionCutIdeal R ι κ S c.val.1 c.val.2 := by
  let : IsLocalization d U := IsLocalization.tensorRight S D
  have hCut : RingHom.ker (arrangementSectionEval R ι κ c).toRingHom =
      (orderedHorizontalIdeal R ι c.val.2).comap (restrict R ι κ c.val.1).toRingHom := by
    rw [← ker_eraseHorizontal]
    rfl
  rw [hCut]
  exact map_comap_eq_comap_map_localization d D (restrict R ι κ c.val.1).toRingHom
    (evaluateSection R ι κ S c.val.1).toRingHom (map_section_denominators R ι κ D c.val.1)
    (evaluateSection_comp_familyTensorInclude R ι κ S c.val.1) _

include D hLocalization in
/-- After localizing the ordered coordinates, the arrangement ideal is the
intersection of precisely the same cuts in the localized sections. -/
theorem map_arrangementIdeal_eq_iInf_localizedCut (m : ℕ) (original : Finset ι) (added : Finset κ) :
    (arrangementIdeal R ι κ m original added).map u =
      ⨅ c : ArrangementSection ι κ m original added, localizedSectionCutIdeal R ι κ S c.val.1 c.val.2 := by
  classical
  let : IsLocalization d U := IsLocalization.tensorRight S D
  let : Fintype ι := Fintype.ofFinite ι
  let : Finite (ArrangementSection ι κ m original added) :=
    Finite.of_injective (fun c ↦ c.val) Subtype.val_injective
  let : Fintype (ArrangementSection ι κ m original added) := Fintype.ofFinite _
  rw [arrangementIdeal]
  simp only [← map_arrangementSectionKernel_eq_localizedCut R ι κ S D, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (IsLocalization.mapFrameHom d U) _ _

include D hLocalization in
theorem map_filteredArrangementIdeal_eq_iInf_localizedCut (m : ℕ) (original : Finset ι) (added : Finset κ)
    (F : Set (κ → ι)) :
    (filteredArrangementIdeal R ι κ m original added F).map u =
      ⨅ c : {c : ArrangementSection ι κ m original added // c.val.1 ∈ F},
        localizedSectionCutIdeal R ι κ S c.val.val.1 c.val.val.2 := by
  classical
  let : IsLocalization d U := IsLocalization.tensorRight S D
  let : Fintype ι := Fintype.ofFinite ι
  let baseFinite : Finite (ArrangementSection ι κ m original added) :=
    Finite.of_injective (fun c ↦ c.val) Subtype.val_injective
  let : Finite {c : ArrangementSection ι κ m original added // c.val.1 ∈ F} :=
    @Finite.of_injective _ _ baseFinite Subtype.val Subtype.val_injective
  let : Fintype {c : ArrangementSection ι κ m original added // c.val.1 ∈ F} := Fintype.ofFinite _
  rw [filteredArrangementIdeal]
  simp only [← map_arrangementSectionKernel_eq_localizedCut R ι κ S D, ← Finset.inf_univ_eq_iInf]
  exact map_finset_inf (IsLocalization.mapFrameHom d U) _ _

end QtSelection.Geometry.Polygraph
