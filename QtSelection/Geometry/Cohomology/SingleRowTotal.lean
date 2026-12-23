import Mathlib.Algebra.Homology.TotalComplexShift

/-!
# Totalization of a single row

The total complex of a bicomplex supported in row `q` is that row shifted by `-q`.
The compatibility of the vertical shift with totalization accounts for the sign.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex₂

namespace QtSelection.Geometry.Cohomology

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]

local notation "c" => ComplexShape.up ℤ

/-- The horizontal complex in a fixed vertical degree. -/
abbrev bicomplexRow (K : HomologicalComplex₂ C c c) (q : ℤ) : CochainComplex C ℤ :=
  ((HomologicalComplex.eval C c q).mapHomologicalComplex c).obj K

/-- A bicomplex map restricts to a map in every fixed row. -/
abbrev bicomplexRowMap {K L : HomologicalComplex₂ C c c} (f : K ⟶ L) (q : ℤ) :
    bicomplexRow K q ⟶ bicomplexRow L q :=
  ((HomologicalComplex.eval C c q).mapHomologicalComplex c).map f

variable (K : HomologicalComplex₂ C c c) [K.HasTotal c]

/-- Inclusion of the summand on row zero in a diagonal. -/
def zeroRowTotalInclusion (n : ℤ) : (bicomplexRow K 0).X n ⟶ (K.total c).X n :=
  K.ιTotal c n 0 n (by change n + 0 = n; simp)

private def zeroRowTotalProjection (n : ℤ) : (K.total c).X n ⟶ (bicomplexRow K 0).X n :=
  K.totalDesc (fun p q h ↦ if hq : q = 0 then
    (K.XXIsoOfEq _ _ _ (by change p + q = n at h; omega) hq).hom
  else 0)

@[simp]
private theorem zeroRowTotalInclusion_projection (n : ℤ) :
    zeroRowTotalInclusion K n ≫ zeroRowTotalProjection K n = 𝟙 _ := by
  unfold zeroRowTotalInclusion zeroRowTotalProjection
  rw [K.ι_totalDesc, dite_eq_left rfl, K.XXIsoOfEq_rfl]
  rfl

variable (hK : ∀ p q, q ≠ 0 → IsZero ((K.X p).X q))

include hK in
private theorem zeroRowTotalProjection_inclusion (n : ℤ) :
    zeroRowTotalProjection K n ≫ zeroRowTotalInclusion K n = 𝟙 _ := by
  apply HomologicalComplex₂.total.hom_ext c
  intro p q h
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by change p + 0 = n at h; omega
    subst p
    change zeroRowTotalInclusion K n ≫ _ = zeroRowTotalInclusion K n ≫ _
    rw [← Category.assoc, zeroRowTotalInclusion_projection, Category.id_comp, Category.comp_id]
  · exact (hK p q hq).eq_of_src _ _

/-- Each diagonal of a row-zero bicomplex is the object on its row-zero summand. -/
def zeroRowTotalXIso (n : ℤ) : (bicomplexRow K 0).X n ≅ (K.total c).X n where
  hom := zeroRowTotalInclusion K n
  inv := zeroRowTotalProjection K n
  hom_inv_id := zeroRowTotalInclusion_projection K n
  inv_hom_id := zeroRowTotalProjection_inclusion K hK n

include hK in
private theorem zeroRowTotalInclusion_comm (n : ℤ) :
    zeroRowTotalInclusion K n ≫ (K.total c).d n (n + 1) =
      (bicomplexRow K 0).d n (n + 1) ≫ zeroRowTotalInclusion K (n + 1) := by
  have h₁ : (c).Rel n (n + 1) := rfl
  have h₂ : (c).Rel (0 : ℤ) 1 := rfl
  have h₃ : ComplexShape.π c c c (n + 1, 0) = n + 1 := by change n + 1 + 0 = n + 1; simp
  have h₄ : ComplexShape.π c c c (n, 1) = n + 1 := rfl
  have hz : (K.X n).d 0 1 = 0 := (hK n 1 (by decide)).eq_of_tgt _ _
  unfold zeroRowTotalInclusion
  rw [total_d, Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq c h₁ 0 (n + 1) h₃, K.d₂_eq c n h₂ (n + 1) h₄, hz, zero_comp, smul_zero, add_zero]
  change (1 : ℤˣ) • ((K.d n (n + 1)).f 0 ≫ _) = (K.d n (n + 1)).f 0 ≫ _
  rw [one_smul]

/-- The total complex of a bicomplex concentrated in row zero is its row-zero complex. -/
def zeroRowTotalIso : bicomplexRow K 0 ≅ K.total c :=
  HomologicalComplex.Hom.isoOfComponents (zeroRowTotalXIso K hK) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    exact zeroRowTotalInclusion_comm K hK i

/-- Evaluating a vertically shifted bicomplex amounts to evaluating in the shifted row. -/
def bicomplexRowShift₂Iso (K : HomologicalComplex₂ C c c) (q a : ℤ) :
    bicomplexRow ((shiftFunctor₂ C a).obj K) q ≅ bicomplexRow K (q + a) :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ K.shiftFunctor₂XXIso p q a (q + a) rfl)
    fun _ _ _ ↦ by
      simp only [shiftFunctor₂XXIso_refl, Iso.refl_hom]
      exact (Category.id_comp _).trans (Category.comp_id _).symm

private def shiftedTotalRowIso (q : ℤ) (hKq : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) :
    (K.total c)⟦q⟧ ≅ bicomplexRow K q := by
  let L := (shiftFunctor₂ C q).obj K
  have hL (p r : ℤ) (hr : r ≠ 0) : IsZero ((L.X p).X r) :=
    (hKq p (r + q) (by omega)).of_iso (K.shiftFunctor₂XXIso p r q (r + q) rfl)
  exact (K.totalShift₂Iso q).symm ≪≫ (zeroRowTotalIso L hL).symm ≪≫
    bicomplexRowShift₂Iso K 0 q ≪≫ eqToIso (congrArg (bicomplexRow K) (zero_add q))

/-- The total of a bicomplex supported in vertical degree `q` is the shifted horizontal row. -/
def singleRowTotalIso (q : ℤ) (hKq : ∀ p r, r ≠ q → IsZero ((K.X p).X r)) :
    K.total c ≅ (bicomplexRow K q)⟦-q⟧ :=
  (shiftFunctorCompIsoId (CochainComplex C ℤ) q (-q) (add_neg_cancel q)).symm.app (K.total c) ≪≫
    (shiftFunctor (CochainComplex C ℤ) (-q)).mapIso (shiftedTotalRowIso K q hKq)

theorem inverse_square {D : Type*} [Category D] {A B A' B' : D}
    (a : A ≅ B) (b : A' ≅ B') (f : A ⟶ A') (g : B ⟶ B')
    (h : f ≫ b.hom = a.hom ≫ g) : g ≫ b.inv = a.inv ≫ f := by
  apply (cancel_mono b.hom).mp
  rw [Category.assoc, b.inv_hom_id, Category.comp_id, Category.assoc, h,
    Iso.inv_hom_id_assoc]

section Naturality

variable {K L : HomologicalComplex₂ C c c} (f : K ⟶ L)
variable [K.HasTotal c] [L.HasTotal c]

private theorem zeroRowTotalIso_naturality
    (hK : ∀ p q, q ≠ 0 → IsZero ((K.X p).X q))
    (hL : ∀ p q, q ≠ 0 → IsZero ((L.X p).X q)) :
    bicomplexRowMap f 0 ≫ (zeroRowTotalIso L hL).hom =
      (zeroRowTotalIso K hK).hom ≫ total.map f c := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact (K.ιTotal_map L f c n 0 n (by change n + 0 = n; simp)).symm

omit [K.HasTotal c] [L.HasTotal c] in
private theorem bicomplexRowShift₂Iso_naturality (q a : ℤ) :
    bicomplexRowMap ((shiftFunctor₂ C a).map f) q ≫ (bicomplexRowShift₂Iso L q a).hom =
      (bicomplexRowShift₂Iso K q a).hom ≫ bicomplexRowMap f (q + a) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change _ ≫ (L.shiftFunctor₂XXIso n q a (q + a) rfl).hom =
    (K.shiftFunctor₂XXIso n q a (q + a) rfl).hom ≫ _
  simp only [shiftFunctor₂XXIso_refl, Iso.refl_hom]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [K.HasTotal c] [L.HasTotal c] in
private theorem bicomplexRow_index_naturality (q r : ℤ) (h : q = r) :
    bicomplexRowMap f q ≫ (eqToIso (congrArg (bicomplexRow L) h)).hom =
      (eqToIso (congrArg (bicomplexRow K) h)).hom ≫ bicomplexRowMap f r := by
  subst r
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem shiftedTotalRowIso_naturality (q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r))
    (hL : ∀ p r, r ≠ q → IsZero ((L.X p).X r)) :
    (shiftFunctor (CochainComplex C ℤ) q).map (total.map f c) ≫ (shiftedTotalRowIso L q hL).hom =
      (shiftedTotalRowIso K q hK).hom ≫ bicomplexRowMap f q := by
  let φ := (shiftFunctor₂ C q).map f
  have h₁ := inverse_square (K.totalShift₂Iso q) (L.totalShift₂Iso q) _ _
    (totalShift₂Iso_hom_naturality f q)
  have h₂ := inverse_square _ _ _ _ (zeroRowTotalIso_naturality φ
    (fun p r hr => (hK p (r + q) (by omega)).of_iso (K.shiftFunctor₂XXIso p r q (r + q) rfl))
    (fun p r hr => (hL p (r + q) (by omega)).of_iso (L.shiftFunctor₂XXIso p r q (r + q) rfl)))
  have h₃ := bicomplexRowShift₂Iso_naturality f 0 q
  have h₄ := bicomplexRow_index_naturality f (0 + q) q (zero_add q)
  simp only [shiftedTotalRowIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

/-- The single-row identification commutes with maps of supported bicomplexes. -/
@[reassoc]
theorem singleRowTotalIso_naturality (q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r))
    (hL : ∀ p r, r ≠ q → IsZero ((L.X p).X r)) :
    total.map f c ≫ (singleRowTotalIso L q hL).hom =
      (singleRowTotalIso K q hK).hom ≫ (shiftFunctor (CochainComplex C ℤ) (-q)).map (bicomplexRowMap f q) := by
  let G := shiftFunctor (CochainComplex C ℤ) (-q)
  let F := shiftFunctor (CochainComplex C ℤ) q
  let e := shiftFunctorCompIsoId (CochainComplex C ℤ) q (-q) (add_neg_cancel q)
  have he : total.map f c ≫ e.inv.app (L.total c) =
      e.inv.app (K.total c) ≫ G.map (F.map (total.map f c)) := e.inv.naturality _
  simp only [singleRowTotalIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [reassoc_of% he, ← G.map_comp, shiftedTotalRowIso_naturality f q hK hL, G.map_comp]

end Naturality

end QtSelection.Geometry.Cohomology
