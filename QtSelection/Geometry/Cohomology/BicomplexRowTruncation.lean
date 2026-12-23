import QtSelection.Geometry.Cohomology.SingleRowTotal
import QtSelection.Geometry.Cohomology.BoundedBicomplexComparison
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Concentrating a bicomplex in its column-cohomology row

Vertical good truncations give a monomorphism to the original bicomplex followed by an
epimorphism to the single row. At the truncation index, that row is the horizontal
complex of column cohomology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape
open HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

local notation "c" => ComplexShape.up ℤ
local notation "Bicomplex" => HomologicalComplex₂ C c c

private instance truncLE_preservesZero (q : ℤ) :
    ((embeddingUpIntLE q).truncLEFunctor C).PreservesZeroMorphisms where
  map_zero K L := by
    change CochainComplex.truncLEMap (0 : K ⟶ L) q = 0
    let _ : Mono (CochainComplex.ιTruncLE L q) := inferInstanceAs (Mono (L.ιTruncLE (embeddingUpIntLE q)))
    apply (cancel_mono (CochainComplex.ιTruncLE L q)).mp
    rw [CochainComplex.ιTruncLE_naturality, comp_zero, zero_comp]

private instance truncGE_preservesZero (q : ℤ) :
    ((embeddingUpIntGE q).truncGEFunctor C).PreservesZeroMorphisms where
  map_zero K L := by
    change CochainComplex.truncGEMap (0 : K ⟶ L) q = 0
    let _ : Epi (CochainComplex.πTruncGE K q) := inferInstanceAs (Epi (K.πTruncGE (embeddingUpIntGE q)))
    apply (cancel_epi (CochainComplex.πTruncGE K q)).mp
    rw [CochainComplex.πTruncGE_naturality, zero_comp, comp_zero]

/-- Apply good truncation from above in each vertical column. -/
def bicomplexTruncLE (K : Bicomplex) (q : ℤ) : Bicomplex :=
  (((embeddingUpIntLE q).truncLEFunctor C).mapHomologicalComplex c).obj K

/-- Apply good truncation from below in each vertical column. -/
def bicomplexTruncGE (K : Bicomplex) (q : ℤ) : Bicomplex :=
  (((embeddingUpIntGE q).truncGEFunctor C).mapHomologicalComplex c).obj K

/-- The columnwise truncation from above includes in the original bicomplex. -/
def bicomplexTruncLEInclusion (K : Bicomplex) (q : ℤ) : bicomplexTruncLE K q ⟶ K where
  f p := CochainComplex.ιTruncLE (K.X p) q
  comm' p p' _ := (CochainComplex.ιTruncLE_naturality (K.d p p') q).symm

/-- The columnwise truncation from below is a quotient of the original bicomplex. -/
def bicomplexTruncGEProjection (K : Bicomplex) (q : ℤ) : K ⟶ bicomplexTruncGE K q where
  f p := CochainComplex.πTruncGE (K.X p) q
  comm' p p' _ := CochainComplex.πTruncGE_naturality (K.d p p') q

instance bicomplexTruncLEInclusion_mono_f (K : Bicomplex) (q p : ℤ) :
    Mono ((bicomplexTruncLEInclusion K q).f p) :=
  inferInstanceAs (Mono ((K.X p).ιTruncLE (embeddingUpIntLE q)))

instance bicomplexTruncGEProjection_epi_f (K : Bicomplex) (q p : ℤ) :
    Epi ((bicomplexTruncGEProjection K q).f p) :=
  inferInstanceAs (Epi ((K.X p).πTruncGE (embeddingUpIntGE q)))

instance bicomplexTruncLEInclusion_mono (K : Bicomplex) (q : ℤ) :
    Mono (bicomplexTruncLEInclusion K q) :=
  HomologicalComplex.mono_of_mono_f _ fun _ ↦ inferInstance

instance bicomplexTruncGEProjection_epi (K : Bicomplex) (q : ℤ) :
    Epi (bicomplexTruncGEProjection K q) :=
  HomologicalComplex.epi_of_epi_f _ fun _ ↦ inferInstance

/-- The two good truncations retain just the column cohomology in degree `q`. -/
abbrev bicomplexTruncRow (K : Bicomplex) (q : ℤ) : Bicomplex :=
  bicomplexTruncGE (bicomplexTruncLE K q) q

private theorem isZero_column_of_isZero_obj (K : Bicomplex) (p : ℤ)
    (h : ∀ r, IsZero ((K.X p).X r)) : IsZero (K.X p) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.Hom.ext
  funext r
  exact (h r).eq_of_src _ _

/-- Truncation from above preserves columns whose terms are zero. -/
theorem bicomplexTruncLE_isZero_column (K : Bicomplex) (q p : ℤ)
    (h : ∀ r, IsZero ((K.X p).X r)) (r : ℤ) :
    IsZero (((bicomplexTruncLE K q).X p).X r) :=
  (HomologicalComplex.eval C c r).map_isZero
    (((embeddingUpIntLE q).truncLEFunctor C).map_isZero (isZero_column_of_isZero_obj K p h))

/-- Outside row `q` the two-sided truncation has zero objects. -/
theorem bicomplexTruncRow_isZero (K : Bicomplex) (q p r : ℤ) (hr : r ≠ q) :
    IsZero (((bicomplexTruncRow K q).X p).X r) := by
  let F := CochainComplex.truncLE (K.X p) q
  change IsZero ((F.truncGE q).X r)
  rcases lt_or_gt_of_ne hr with h | h
  · exact (F.truncGE q).isZero_of_isStrictlyGE q r h
  · exact (F.isZero_of_isStrictlyLE q r h).of_iso (F.truncGEXIso q r h)

/-- Truncation from above is a quasi-isomorphism in each column when that column has homology
supported below the truncation index. -/
theorem bicomplexTruncLEInclusion_quasiIso_f (K : Bicomplex) (q p : ℤ)
    (h : ∀ r, q < r → IsZero ((K.X p).homology r)) :
    QuasiIso ((bicomplexTruncLEInclusion K q).f p) := by
  change QuasiIso (CochainComplex.ιTruncLE (K.X p) q)
  rw [CochainComplex.quasiIso_ιTruncLE_iff, CochainComplex.isLE_iff]
  exact fun r hr => (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (h r hr)

/-- The second truncation is a quasi-isomorphism in each column if the original column
has vanishing cohomology below `q`. -/
theorem bicomplexTruncRowProjection_quasiIso_f (K : Bicomplex) (q p : ℤ)
    (h : ∀ r, r < q → IsZero ((K.X p).homology r)) :
    QuasiIso ((bicomplexTruncGEProjection (bicomplexTruncLE K q) q).f p) := by
  let F := CochainComplex.truncLE (K.X p) q
  change QuasiIso (CochainComplex.πTruncGE F q)
  rw [CochainComplex.quasiIso_πTruncGE_iff, CochainComplex.isGE_iff]
  intro r hr
  have := CochainComplex.quasiIsoAt_ιTruncLE (K.X p) q r hr.le
  apply (exactAt_iff_isZero_homology _ _).mpr
  exact (h r hr).of_iso (isoOfQuasiIsoAt (CochainComplex.ιTruncLE (K.X p) q) r)

/-- The horizontal complex of vertical cohomology in row `q`. -/
abbrev bicomplexColumnCohomology (K : Bicomplex) (q : ℤ) : CochainComplex C ℤ :=
  ((homologyFunctor C c q).mapHomologicalComplex c).obj K

/-- The horizontal cohomology-row map induced by a morphism of bicomplexes. -/
abbrev bicomplexColumnCohomologyMap {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    bicomplexColumnCohomology K q ⟶ bicomplexColumnCohomology L q :=
  ((homologyFunctor C c q).mapHomologicalComplex c).map f

private theorem columnIncoming_zero (K : Bicomplex) (p q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) :
    ((K.X p).sc q).f = 0 := by
  change (K.X p).d ((c).prev q) q = 0
  have hh : (c).prev q = q - 1 := (c).prev_eq' (by change q - 1 + 1 = q; omega)
  rw [hh]
  exact (hK p (q - 1) (by omega)).eq_of_src _ _

private theorem columnOutgoing_zero (K : Bicomplex) (p q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) :
    ((K.X p).sc q).g = 0 := by
  change (K.X p).d q ((c).next q) = 0
  have hh : (c).next q = q + 1 := (c).next_eq' rfl
  rw [hh]
  exact (hK p (q + 1) (by omega)).eq_of_tgt _ _

private def supportedColumnCohomologyXIso (K : Bicomplex) (q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) (p : ℤ) :
    (K.X p).homology q ≅ (K.X p).X q := by
  letI : IsIso ((K.X p).homologyπ q) := ((K.X p).sc q).isIso_homologyπ (columnIncoming_zero K p q hK)
  letI : IsIso ((K.X p).iCycles q) := ((K.X p).sc q).isIso_iCycles (columnOutgoing_zero K p q hK)
  exact (asIso ((K.X p).homologyπ q)).symm ≪≫ asIso ((K.X p).iCycles q)

@[reassoc (attr := simp)]
private theorem homologyπ_supportedColumnCohomologyXIso (K : Bicomplex) (q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) (p : ℤ) :
    (K.X p).homologyπ q ≫ (supportedColumnCohomologyXIso K q hK p).hom = (K.X p).iCycles q := by
  let _ : IsIso ((K.X p).homologyπ q) := ((K.X p).sc q).isIso_homologyπ (columnIncoming_zero K p q hK)
  let e := asIso ((K.X p).homologyπ q)
  change e.hom ≫ e.inv ≫ _ = _
  exact e.hom_inv_id_assoc _

/-- For a single-row bicomplex, column cohomology in the supported degree is exactly that row. -/
def supportedColumnCohomologyRowIso (K : Bicomplex) (q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) :
    bicomplexColumnCohomology K q ≅ bicomplexRow K q :=
  HomologicalComplex.Hom.isoOfComponents (supportedColumnCohomologyXIso K q hK) fun p p' _ ↦ by
    apply (cancel_epi ((K.X p).homologyπ q)).mp
    change (K.X p).homologyπ q ≫ ((supportedColumnCohomologyXIso K q hK p).hom ≫ (K.d p p').f q) =
      (K.X p).homologyπ q ≫ (homologyMap (K.d p p') q ≫ (supportedColumnCohomologyXIso K q hK p').hom)
    rw [homologyπ_supportedColumnCohomologyXIso_assoc, ← Category.assoc, homologyπ_naturality,
      Category.assoc, homologyπ_supportedColumnCohomologyXIso, cyclesMap_i]

/-- The retained row of the two good truncations is the original horizontal column-cohomology row. -/
def bicomplexTruncRowColumnCohomologyIso (K : Bicomplex) (q : ℤ) :
    bicomplexRow (bicomplexTruncRow K q) q ≅ bicomplexColumnCohomology K q := by
  let π := bicomplexColumnCohomologyMap (bicomplexTruncGEProjection (bicomplexTruncLE K q) q) q
  let ι := bicomplexColumnCohomologyMap (bicomplexTruncLEInclusion K q) q
  haveI (p : ℤ) : IsIso (π.f p) := by
    change IsIso (homologyMap (CochainComplex.πTruncGE (CochainComplex.truncLE (K.X p) q) q) q)
    infer_instance
  haveI (p : ℤ) : IsIso (ι.f p) := by
    change IsIso (homologyMap (CochainComplex.ιTruncLE (K.X p) q) q)
    infer_instance
  letI : IsIso π := HomologicalComplex.Hom.isIso_of_components π
  letI : IsIso ι := HomologicalComplex.Hom.isIso_of_components ι
  exact (supportedColumnCohomologyRowIso (bicomplexTruncRow K q) q
    (bicomplexTruncRow_isZero K q)).symm ≪≫ (asIso π).symm ≪≫ asIso ι

section BoundedTotal

open HomologicalComplex₂

variable {R : Type u} [CommRing R]

/-- For horizontally bounded module bicomplexes whose column cohomology is concentrated in row
`q`, total cohomology is the cohomology of the column-cohomology row, shifted by `q`. -/
def boundedBicomplexTotalSingleCohomologyRowIso
    (K : HomologicalComplex₂ (ModuleCat.{u} R) c c) (a b q n : ℤ)
    (hK : ∀ p, p ∉ Finset.Icc a b → ∀ r, IsZero ((K.X p).X r))
    (hCol : ∀ p r, r ≠ q → IsZero ((K.X p).homology r)) :
    (K.total c).homology n ≅ (bicomplexColumnCohomology K q).homology (n - q) := by
  let L := bicomplexTruncLE K q
  let T := bicomplexTruncRow K q
  let ι := total.map (bicomplexTruncLEInclusion K q) c
  let π := total.map (bicomplexTruncGEProjection L q) c
  letI : QuasiIso ι := boundedBicomplexTotal_quasiIso_of_mono (bicomplexTruncLEInclusion K q) a b hK
    (fun p ↦ bicomplexTruncLEInclusion_quasiIso_f K q p (fun r hr ↦ hCol p r (ne_of_gt hr)))
  have hL (p : ℤ) (hp : p ∉ Finset.Icc a b) (r : ℤ) : IsZero ((L.X p).X r) :=
    bicomplexTruncLE_isZero_column K q p (hK p hp) r
  letI : QuasiIso π := boundedBicomplexTotal_quasiIso_of_epi (bicomplexTruncGEProjection L q) a b hL
    (fun p ↦ bicomplexTruncRowProjection_quasiIso_f K q p (fun r hr ↦ hCol p r (ne_of_lt hr)))
  let e : T.total c ≅ (bicomplexColumnCohomology K q)⟦-q⟧ :=
    singleRowTotalIso T q (bicomplexTruncRow_isZero K q) ≪≫
      (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-q)).mapIso (bicomplexTruncRowColumnCohomologyIso K q)
  exact (isoOfQuasiIsoAt ι n).symm ≪≫ isoOfQuasiIsoAt π n ≪≫ homologyMapIso e n ≪≫
    (CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) (-q) n (n - q) (by omega)).app _

end BoundedTotal

end QtSelection.Geometry.Cohomology
