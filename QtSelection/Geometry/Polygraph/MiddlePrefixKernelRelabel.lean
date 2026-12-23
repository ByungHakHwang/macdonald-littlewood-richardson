import QtSelection.Geometry.Polygraph.HorizontalDegreeRelabel
import QtSelection.Geometry.Polygraph.MiddlePrefixGroundRelabel

/-!
# Transport of the special kernel under rotation and label restoration
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

open RankTwo (labelPrefix)

variable (K : Type*) [Field K] (n l : ℕ) (t : Fin (l + 1))

local notation "ι" => Fin (n + 1)
local notation "κ₀" => (Unit ⊕ Fin l)
local notation "κ" => Fin (l + 1)
local notation "V" => VerticalRing K ι
local notation "A₀" => CoordinateRing K ι κ₀
local notation "A" => CoordinateRing K ι κ
local notation "base" => labelPrefix l t.val
local notation "earlier" => labelPrefix (l + 1) t.val
local notation "rot" => finRotate (n + 1)
local notation "d" => middlePrefixAddedEquiv t
local notation "E" => polygraphRelabelEquiv K κ₀ rot d
local notation "eV" => verticalRelabelEquiv K rot
local notation "cut" o:max => assignmentFamilyCutIdeal K ι κ₀
  (specialArrangementFamily ι (Fin l) o base) (Sum.inr (Sum.inl ()))
local notation "L" => cut (labelPrefix (n + 1) (n + 1))
local notation "S" => cut (labelPrefix (n + 1) n)
local notation "Zlarge" => middlePrefixLargerSpecialIdeal K ι κ earlier t
local notation "Zsmall" => middlePrefixSmallerSpecialIdeal K ι κ 0 earlier t
local notation "Q₀" => (A₀ ⧸ L)
local notation "Q" => (A ⧸ Zlarge)
local notation "J₀" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk L) S))
local notation "J" => (Submodule.restrictScalars V (Ideal.map (Ideal.Quotient.mk Zlarge) Zsmall))

local instance : RingHomInvPair (eV).toRingHom (eV).symm.toRingHom := RingHomInvPair.of_ringEquiv eV
local instance : RingHomInvPair (eV).symm.toRingHom (eV).toRingHom := RingHomInvPair.of_ringEquiv (eV).symm

private theorem relabel_originalCoordinates (p : OrderedRing K ι) :
    E (originalCoordinates K ι κ₀ p) = originalCoordinates K ι κ (originalOrderedRelabelEquiv K rot p) := by
  apply toSections_injective K ι κ
  funext f
  let f₀ := (rot).symm ∘ f ∘ d
  have hf : rot ∘ f₀ ∘ (d).symm = f := by funext u; simp [f₀]
  change restrict K ι κ f (E (originalCoordinates K ι κ₀ p)) =
    restrict K ι κ f (originalCoordinates K ι κ (originalOrderedRelabelEquiv K rot p))
  rw [← hf, restrict_polygraphRelabelEquiv]
  have h₀ : restrict K ι κ₀ f₀ (originalCoordinates K ι κ₀ p) = p :=
    DFunLike.congr_fun (restrict_originalCoordinates K ι κ₀ f₀) p
  have h₁ : restrict K ι κ (rot ∘ f₀ ∘ (d).symm)
      (originalCoordinates K ι κ (originalOrderedRelabelEquiv K rot p)) =
        originalOrderedRelabelEquiv K rot p :=
    DFunLike.congr_fun (restrict_originalCoordinates K ι κ (rot ∘ f₀ ∘ (d).symm)) _
  rw [h₀, h₁]

private theorem relabel_verticalCoordinates (v : V) :
    E (verticalCoordinates K ι κ₀ v) = verticalCoordinates K ι κ (eV v) := by
  change E (originalCoordinates K ι κ₀ (rename (fun i : ι ↦ (i, true)) v)) =
    originalCoordinates K ι κ (rename (fun i : ι ↦ (i, true)) (rename rot v))
  rw [relabel_originalCoordinates]
  change originalCoordinates K ι κ
    (rename ((rot).prodCongr (Equiv.refl Bool)) (rename (fun i : ι ↦ (i, true)) v)) = _
  rw [rename_rename, rename_rename]
  rfl

/-- The larger special quotient in the original middle prefix coordinates. -/
def middlePrefixSpecialQuotientRelabel : Q₀ ≃ₐ[K] Q :=
  Ideal.quotientEquivAlg L Zlarge E (map_largeSpecialCut_middlePrefix K n l t).symm

local notation "E₀" => middlePrefixSpecialQuotientRelabel K n l t

@[simp]
theorem middlePrefixSpecialQuotientRelabel_mk (a : A₀) :
    E₀ (Ideal.Quotient.mk L a) = Ideal.Quotient.mk Zlarge (E a) := rfl

private theorem map_quotientIdeal_middlePrefixSpecialQuotientRelabel (I : Ideal A₀) :
    ((I.map (Ideal.Quotient.mk L)).map (E₀).toRingHom) =
      (I.map (E).toRingHom).map (Ideal.Quotient.mk Zlarge) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1

private theorem relabel_mem_specialKernel_iff (a : Q₀) : E₀ a ∈ J ↔ a ∈ J₀ := by
  change E₀ a ∈ (Zsmall).map (Ideal.Quotient.mk Zlarge) ↔ a ∈ (S).map (Ideal.Quotient.mk L)
  rw [← map_smallSpecialCut_middlePrefix K n l t, ← map_quotientIdeal_middlePrefixSpecialQuotientRelabel]
  exact Ideal.apply_mem_of_equiv_iff (f := (E₀).toRingEquiv)

/-- The kernel ideal is transported by a semilinear equivalence, since the
rotation also permutes the original vertical variables. -/
def middlePrefixSpecialKernelRelabel : J₀ ≃ₛₗ[(eV).toRingHom] J := by
  let F : J₀ →ₛₗ[(eV).toRingHom] J :=
    { toFun := fun a ↦ ⟨E₀ a.val, (relabel_mem_specialKernel_iff K n l t a.val).mpr a.property⟩
      map_add' := fun a b ↦ Subtype.ext ((E₀).map_add a.val b.val)
      map_smul' := fun v a ↦ Subtype.ext (by
        change E₀ (v • a.val) = eV v • E₀ a.val
        obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a.val
        rw [← hb]
        change E₀ (Ideal.Quotient.mk L (verticalCoordinates K ι κ₀ v * b)) =
          Ideal.Quotient.mk Zlarge (verticalCoordinates K ι κ (eV v)) * E₀ (Ideal.Quotient.mk L b)
        rw [middlePrefixSpecialQuotientRelabel_mk, map_mul, map_mul, relabel_verticalCoordinates,
          middlePrefixSpecialQuotientRelabel_mk]) }
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b he
    exact Subtype.ext ((E₀).injective (congrArg Subtype.val he))
  · intro a
    obtain ⟨b, hb⟩ := (E₀).surjective a.val
    have hB : b ∈ J₀ := (relabel_mem_specialKernel_iff K n l t b).mp (hb.symm ▸ a.property)
    exact ⟨⟨b, hB⟩, Subtype.ext hb⟩

@[simp]
theorem middlePrefixSpecialKernelRelabel_apply (a : J₀) :
    (middlePrefixSpecialKernelRelabel K n l t a).val = E₀ a.val := rfl

/-- Extension of any ground ideal commutes with the coordinate identification
between the unrotated special cut and the actual middle prefix. -/
theorem middlePrefixSpecialKernelRelabel_mem_ground (I : Ideal (CoordinateRing K ι (Fin l))) (a : J₀) :
    (middlePrefixSpecialKernelRelabel K n l t a).val ∈
      ((I.map (cyclicDeleteAlgHom K t).toRingHom ⊔ Zlarge).radical).map (Ideal.Quotient.mk Zlarge) ↔
    a.val ∈ ((I.map (addedRelabelHom K ι (Sum.inr : Fin l → κ₀)).toRingHom ⊔ L).radical).map
      (Ideal.Quotient.mk L) := by
  rw [middlePrefixSpecialKernelRelabel_apply]
  let B := I.map (addedRelabelHom K ι (Sum.inr : Fin l → κ₀)).toRingHom ⊔ L
  have hB : B.map (E).toRingHom = I.map (cyclicDeleteAlgHom K t).toRingHom ⊔ Zlarge := by
    change ((I.map (addedRelabelHom K ι (Sum.inr : Fin l → κ₀)).toRingHom) ⊔ L).map (E).toRingHom = _
    have hHom : (E).toRingHom.comp (addedRelabelHom K ι (Sum.inr : Fin l → κ₀)).toRingHom =
        (cyclicDeleteAlgHom K t).toRingHom :=
      RingHom.ext fun b ↦ middlePrefixRelabel_ground K n l t b
    rw [Ideal.map_sup, Ideal.map_map, map_largeSpecialCut_middlePrefix K n l t, hHom]
  rw [← hB, ← Ideal.map_radical_of_surjective (E).surjective
    (by rw [(RingHom.injective_iff_ker_eq_bot (E).toRingHom).mp (E).injective]; exact bot_le),
    ← map_quotientIdeal_middlePrefixSpecialQuotientRelabel]
  exact Ideal.apply_mem_of_equiv_iff (f := (E₀).toRingEquiv)

private theorem addedRelabel_horizontalProjection {κ₁ κ₂ : Type*} (g : κ₁ → κ₂)
    (degree : ℕ) (a : CoordinateRing K ι κ₁) :
    coordinateRingHomogeneousComponent K ι κ₂ horizontalDegreeWeight degree (addedRelabelHom K ι g a) =
      addedRelabelHom K ι g (coordinateRingHomogeneousComponent K ι κ₁ horizontalDegreeWeight degree a) := by
  apply toSections_injective K ι κ₂
  funext f
  change restrict K ι κ₂ f
    (coordinateRingHomogeneousComponent K ι κ₂ horizontalDegreeWeight degree (addedRelabelHom K ι g a)) =
      restrict K ι κ₂ f (addedRelabelHom K ι g
        (coordinateRingHomogeneousComponent K ι κ₁ horizontalDegreeWeight degree a))
  rw [restrict_coordinateRingHomogeneousComponent, restrict_addedRelabelHom,
    restrict_addedRelabelHom, restrict_coordinateRingHomogeneousComponent]

/-- Relabelling the expanded ground ring preserves each horizontal degree. -/
theorem middlePrefixRelabel_mem_horizontalDegreeModule (degree : ℕ) {a : A₀}
    (ha : a ∈ horizontalDegreeModule K ι κ₀ degree) :
    E a ∈ horizontalDegreeModule K ι κ degree := by
  rw [polygraphRelabelEquiv, AlgEquiv.trans_apply]
  let b := horizontalDegreeRelabel K κ₀ rot degree ⟨a, ha⟩
  change addedRelabelHom K ι d b.val ∈ horizontalDegreeModule K ι κ degree
  rw [mem_horizontalDegreeModule]
  change coordinateRingHomogeneousComponent K ι κ horizontalDegreeWeight degree
      (addedRelabelHom K ι d b.val) = _
  have hb := (mem_horizontalDegreeModule K ι κ₀ degree b.val).mp b.property
  change coordinateRingHomogeneousComponent K ι κ₀ horizontalDegreeWeight degree b.val = b.val at hb
  rw [addedRelabel_horizontalProjection, hb]

end QtSelection.Geometry.Polygraph
