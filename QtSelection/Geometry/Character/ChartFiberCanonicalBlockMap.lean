import QtSelection.Geometry.Character.OrderedLabelAllocation
import QtSelection.Geometry.MonomialChart.Atlas.OrderedCoefficient.Isospectral.FixedFiberBlockTensor

/-!
# The canonical block map in ordered chart coordinates

The actual block isomorphism onto the prescribed-allocation open becomes an
algebra map from the total fibre to the tensor product of the input fibres.
The first and second label blocks map to the corresponding tensor factors.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace QtSelection.Geometry.Character

open MonomialChart.Atlas MonomialChart.Representable QuadraticChart MvPolynomial

universe u

private def algHomOfSpecOver (K A B : Type u) [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A))
    (h : f ≫ Spec.algebraMap K A = Spec.algebraMap K B) : A →ₐ[K] B where
  toRingHom := (Spec.preimage f).hom
  commutes' k := by
    have he : CommRingCat.ofHom (algebraMap K A) ≫ Spec.preimage f =
        CommRingCat.ofHom (algebraMap K B) := Spec.map_injective (by
      rw [Spec.map_comp, Spec.map_preimage]
      exact h)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) k

variable (K : Type u) [Field K] [Algebra ℚ K] {r : ℕ}

/-- Identify an actual scheme fibre with the affine chart fibre of a chosen
Ferrers chart point representing the same plane family. -/
def chartFiberIsoFamilyFiber [IsAlgClosed K] (h : 0 < r) (J : FerrersIndex.{u} r)
    [Algebra (CoordinateRing K (ferrersWords J)) K] (P : AffineFamily PlaneVar K r)
    (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h P) :
    Spec (CommRingCat.of (orderedChartFiberRing K J K)) ≅ isospectralFamilyFiber K h P :=
  (isospectralChartFiberCoordinateIso K J K h).symm ≪≫ pullback.congrHom hJ rfl

@[reassoc]
theorem chartFiberIsoFamilyFiber_toField [IsAlgClosed K] (h : 0 < r) (J : FerrersIndex.{u} r)
    [Algebra (CoordinateRing K (ferrersWords J)) K] (P : AffineFamily PlaneVar K r)
    (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h P) :
    (chartFiberIsoFamilyFiber K h J P hJ).hom ≫ isospectralFamilyFiberToField K h P =
        Spec.algebraMap K (orderedChartFiberRing K J K) := by
  simp only [chartFiberIsoFamilyFiber, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isospectralFamilyFiberToField, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id,
    isospectralChartFiberCoordinateIso_inv_fst]

@[reassoc]
theorem chartFiberIsoFamilyFiber_toOrdered [IsAlgClosed K] (h : 0 < r) (J : FerrersIndex.{u} r)
    [Algebra (CoordinateRing K (ferrersWords J)) K] (P : AffineFamily PlaneVar K r)
    (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h P) :
    (chartFiberIsoFamilyFiber K h J P hJ).hom ≫ isospectralFamilyFiberToOrderedPoints K h P =
        Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K J K)) := by
  simp only [chartFiberIsoFamilyFiber, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    isospectralFamilyFiberToOrderedPoints, pullback.congrHom_hom, pullback.map, pullback.lift_snd_assoc,
    Category.comp_id, isospectralChartFiberCoordinateIso_inv_toOrderedPoints]

variable [IsAlgClosed K] {n m : ℕ}
variable (hn : 0 < n) (hm : 0 < m) (h : 0 < n + m)
variable (F : AffineFamily PlaneVar K n) (G : AffineFamily PlaneVar K m) (hC : IsCoprime F.ideal G.ideal)
variable (a b : Plane (R := K)) (ha : a ∈ F.ideal) (hb : b ∈ G.ideal) (hab : a + b = 1)
variable (D : FerrersIndex.{u} n) (E : FerrersIndex.{u} m) (J : FerrersIndex.{u} (n + m))
variable [Algebra (CoordinateRing K (ferrersWords D)) K] [Algebra (CoordinateRing K (ferrersWords E)) K]
  [Algebra (CoordinateRing K (ferrersWords J)) K]
variable (hD : Spec.algebraMap (CoordinateRing K (ferrersWords D)) K ≫ ferrersChartInclusion K hn D =
      familyToFerrers (S := K) hn F)
    (hE : Spec.algebraMap (CoordinateRing K (ferrersWords E)) K ≫ ferrersChartInclusion K hm E =
      familyToFerrers (S := K) hm G)
    (hJ : Spec.algebraMap (CoordinateRing K (ferrersWords J)) K ≫ ferrersChartInclusion K h J =
      familyToFerrers (S := K) h (F.disjointUnion G hC))

local notation "A" => orderedChartFiberRing K D K
local notation "B" => orderedChartFiberRing K E K
local notation "C'" => orderedChartFiberRing K J K
local notation "T" => A ⊗[K] B
local notation "U" => isospectralUnionFiberSelectorOpen K h F G hC a b
local notation "outIso" => chartFiberIsoFamilyFiber K h J (F.disjointUnion G hC) hJ
local notation "inIso" => isospectralFixedUnionFiberBlockChartTensorIso K hn hm h F G hC ha hb hab D E hD hE

/-- Transport the inclusion of the canonical allocation's open subscheme to
its affine tensor and total chart coordinate presentations. -/
def chartFiberCanonicalBlockSpecMap : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of C') :=
  (inIso).hom ≫ (U).ι ≫ (outIso).inv

local notation "z" => chartFiberCanonicalBlockSpecMap K hn hm h F G hC a b ha hb hab D E J hD hE hJ

@[reassoc]
theorem chartFiberCanonicalBlockSpecMap_toField :
    z ≫ Spec.algebraMap K C' = Spec.algebraMap K T := by
  rw [← chartFiberIsoFamilyFiber_toField K h J (F.disjointUnion G hC) hJ]
  simp only [chartFiberCanonicalBlockSpecMap, Category.assoc, Iso.inv_hom_id_assoc,
    isospectralFixedUnionFiberBlockChartTensorIso_toField]

/-- The actual canonical restriction from the total ordered chart fibre to
the tensor product of the two fixed input chart fibres. -/
def chartFiberCanonicalBlockHom : C' →ₐ[K] T :=
  algHomOfSpecOver K C' T z (chartFiberCanonicalBlockSpecMap_toField K hn hm h F G hC a b ha hb hab D E J hD hE hJ)

local notation "f₀" => chartFiberCanonicalBlockHom K hn hm h F G hC a b ha hb hab D E J hD hE hJ

@[simp]
theorem chartFiberCanonicalBlockHom_Spec : Spec.map (CommRingCat.ofHom (R := C') (S := T) (f₀).toRingHom) = z :=
  Spec.map_preimage _

theorem chartFiberCanonicalBlockHom_isOpenImmersion :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (R := C') (S := T) (f₀).toRingHom)) := by
  rw [chartFiberCanonicalBlockHom_Spec]
  unfold chartFiberCanonicalBlockSpecMap
  infer_instance

/-- The first block coordinate maps to the first tensor factor. -/
theorem chartFiberCanonicalBlockHom_coord_first (i : OrderedLabel.{u} n) (v : Bool) :
    f₀ (orderedChartFiberCoordinate K J K (orderedLabelConsecutiveEquiv n m (Sum.inl i), v)) =
      orderedChartFiberCoordinate K D K (i, v) ⊗ₜ[K] (1 : B) := by
  have he : Spec.map (CommRingCat.ofHom (R := C') (S := T) (f₀).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K J K)) ≫ orderedFirstBlockMap K n m =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := K) («A» := A) («B» := B))) ≫
        Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K D K)) := by
    rw [chartFiberCanonicalBlockHom_Spec, ← chartFiberIsoFamilyFiber_toOrdered K h J (F.disjointUnion G hC) hJ]
    simp only [chartFiberCanonicalBlockSpecMap, Category.assoc, Iso.inv_hom_id_assoc]
    exact isospectralFixedUnionFiberBlockChartTensorIso_toFirstOrdered K hn hm h F G hC ha hb hab D E hD hE
  change Spec.map (CommRingCat.ofHom (R := C') (S := T) (f₀).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K J K)) ≫
        Spec.map (CommRingCat.ofHom (rename (R := K) fun p : OrderedLabel.{u} n × Bool ↦
          (⟨Fin.castAdd m p.1.down⟩, p.2)).toRingHom) = _ at he
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp] at he
  have hp := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) (X (i, v))
  simpa only [CommRingCat.hom_ofHom, RingHom.comp_apply, rename_X, orderedChartFiberProjectionRingHom_X,
    orderedLabelConsecutiveEquiv_inl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeLeftRingHom_apply] using hp

/-- The second block coordinate maps to the second tensor factor. -/
theorem chartFiberCanonicalBlockHom_coord_second (i : OrderedLabel.{u} m) (v : Bool) :
    f₀ (orderedChartFiberCoordinate K J K (orderedLabelConsecutiveEquiv n m (Sum.inr i), v)) =
      (1 : A) ⊗ₜ[K] orderedChartFiberCoordinate K E K (i, v) := by
  have he : Spec.map (CommRingCat.ofHom (R := C') (S := T) (f₀).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K J K)) ≫ orderedSecondBlockMap K n m =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := K) («A» := A) («B» := B)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K E K)) := by
    rw [chartFiberCanonicalBlockHom_Spec, ← chartFiberIsoFamilyFiber_toOrdered K h J (F.disjointUnion G hC) hJ]
    simp only [chartFiberCanonicalBlockSpecMap, Category.assoc, Iso.inv_hom_id_assoc]
    exact isospectralFixedUnionFiberBlockChartTensorIso_toSecondOrdered K hn hm h F G hC ha hb hab D E hD hE
  change Spec.map (CommRingCat.ofHom (R := C') (S := T) (f₀).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (orderedChartFiberProjectionRingHom K J K)) ≫
        Spec.map (CommRingCat.ofHom (rename (R := K) fun p : OrderedLabel.{u} m × Bool ↦
          (⟨Fin.natAdd n p.1.down⟩, p.2)).toRingHom) = _ at he
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp] at he
  have hp := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) (X (i, v))
  simpa only [CommRingCat.hom_ofHom, RingHom.comp_apply, rename_X, orderedChartFiberProjectionRingHom_X,
    orderedLabelConsecutiveEquiv_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply] using hp

end QtSelection.Geometry.Character
