import QtSelection.Geometry.Cohomology.SchemeOrderedCechHorizontal
import QtSelection.Geometry.Cohomology.BicomplexHorizontalCohomology
import QtSelection.Geometry.Canonical.AffineQuasicoherentKernel

/-!
# Cohomology in the sheaf direction of ordered Čech totals

Evaluation on affine intersections commutes with the cohomology of a complex of
quasi-coherent sheaves. The horizontal cohomology of its Čech bicomplex is
therefore the Čech complex of the actual cohomology sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex HomologicalComplex₂
open Stacks.CategoryTheory.CechComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  {ι : Type u} [LinearOrder ι] (U : ι → X.Opens)

local notation "c" => ComplexShape.up ℤ
local notation "c₀" => ComplexShape.up ℕ
local notation "F" => orderedSchemeCechIntFunctor f U

private def orderedIntersectionEvaluation (n : ℕ) :
    X.Modules ⥤ (Discrete (IncreasingCech.Index ι n) ⥤ ModuleCat.{u} R) :=
  schemeModuleSectionFunctor f ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (Discrete.functor fun x : IncreasingCech.Index ι n ↦ op (inter U x.val))

private instance (n : ℕ) : PreservesFiniteLimits (orderedIntersectionEvaluation f U n) := by
  apply preservesFiniteLimits_of_evaluation
  intro x
  exact schemeLinearSections_preservesFiniteLimits f (inter U x.as.val)

private def orderedSchemeCechEvalIso (n : ℕ) :
    orderedSchemeCechFunctor f U ⋙ HomologicalComplex.eval _ c₀ n ≅
      orderedIntersectionEvaluation f U n ⋙ lim := by
  let E := orderedIntersectionEvaluation f U n
  let P := schemeModuleSectionFunctor f
  let d (M : X.Modules) :
      Discrete.functor (fun x : IncreasingCech.Index ι n ↦ (P.obj M).obj (op (inter U x.val))) ≅ E.obj M :=
    Discrete.natIso fun _ ↦ Iso.refl _
  let I (M : X.Modules) : term U (P.obj M) n ≅ limit (E.obj M) := HasLimit.isoOfNatIso (d M)
  have hI (M : X.Modules) (x : IncreasingCech.Index ι n) :
      (I M).hom ≫ limit.π (E.obj M) (.mk x) = projection U (P.obj M) x := by
    change (HasLimit.isoOfNatIso (d M)).hom ≫ limit.π _ (.mk x) = _
    rw [HasLimit.isoOfNatIso_hom_π]
    change projection U (P.obj M) x ≫ 𝟙 _ = _
    simp
  refine NatIso.ofComponents I (fun {M N} g ↦ ?_)
  apply limit.hom_ext
  rintro ⟨x⟩
  change (mapDegree U (P.map g) n ≫ (I N).hom) ≫ limit.π (E.obj N) (.mk x) =
    ((I M).hom ≫ limMap (E.map g)) ≫ limit.π (E.obj N) (.mk x)
  simp only [Category.assoc, hI, limMap_π]
  rw [← Category.assoc, hI]
  exact mapDegree_projection U (P.map g) n x

private instance (n : ℕ) :
    PreservesFiniteLimits (orderedSchemeCechFunctor f U ⋙ HomologicalComplex.eval _ c₀ n) :=
  preservesFiniteLimits_of_natIso (orderedSchemeCechEvalIso f U n).symm

private instance (q : ℤ) : PreservesFiniteLimits (F ⋙ HomologicalComplex.eval _ c q) := by
  by_cases hq : q < 0
  · let G := F ⋙ HomologicalComplex.eval _ c q
    have hz (M : X.Modules) : IsZero (G.obj M) := orderedSchemeCechInt_isZero_neg f U M q hq
    constructor
    intro J _ _
    constructor
    intro K
    constructor
    intro t _
    exact ⟨{ lift := fun _ ↦ 0
             fac := fun _ j ↦ (hz (K.obj j)).eq_of_tgt _ _
             uniq := fun _ _ _ ↦ (hz t.pt).eq_of_tgt _ _ }⟩
  · have h : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (not_lt.mp hq)
    rw [← h]
    exact preservesFiniteLimits_of_natIso (orderedSchemeCechIntEvalIso f U q.toNat).symm

instance orderedSchemeCechIntFunctor_preservesFiniteLimits : PreservesFiniteLimits F := by
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro t ht
  refine ⟨HomologicalComplex.isLimitOfEval _ _ (fun q ↦ ?_)⟩
  exact isLimitOfPreserves (F ⋙ HomologicalComplex.eval _ c q) ht

variable (hInter : ∀ p (x : IncreasingCech.Index ι p), IsAffineOpen (inter U x.val))

include hInter in
private theorem orderedSchemeCechInt_shortExact_of_affine (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] : (S.map F).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  exact orderedSchemeCechIntEval_shortExact_of_affine f U hInter S hS q

include hInter in
set_option backward.isDefEq.respectTransparency false in
private theorem orderedSchemeCechInt_preservesCokernel_of_affine
    {M N : X.Modules} (g : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent]
    [(cokernel g).IsQuasicoherent] : PreservesColimit (parallelPair g 0) F := by
  let Q := F
  let C := cokernel.π g
  let e := Abelian.factorThruImage g
  let i := Abelian.image.ι g
  let S := ShortComplex.mk i C (kernel.condition C)
  have hs : S.ShortExact := ⟨ShortComplex.exact_kernel C⟩
  have he : Epi (Q.map e) := by
    let S' := ShortComplex.kernelSequence e
    let _ : Epi S'.g := inferInstanceAs (Epi (Abelian.factorThruImage g))
    let _ : S'.X₂.IsQuasicoherent := inferInstanceAs M.IsQuasicoherent
    let _ : S'.X₃.IsQuasicoherent := Canonical.isQuasicoherent_kernel C
    exact (orderedSchemeCechInt_shortExact_of_affine f U hInter S'
      ⟨ShortComplex.kernelSequence_exact e⟩).epi_g
  let T := ShortComplex.mk g C (cokernel.condition g)
  let k : T ⟶ S :=
    { τ₁ := e
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by dsimp [T, S]; rw [Category.comp_id]; exact Abelian.image.fac g
      comm₂₃ := by simp [T, S] }
  let kF := Q.mapShortComplex.map k
  let _ : Epi kF.τ₁ := he
  let _ : IsIso kF.τ₂ := by change IsIso (Q.map (𝟙 _)); infer_instance
  let _ : Mono kF.τ₃ := by change Mono (Q.map (𝟙 _)); infer_instance
  have hS := orderedSchemeCechInt_shortExact_of_affine f U hInter S hs
  have hT : (T.map F).Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono kF).2 hS.exact
  have hπ := ((T.map F).exact_and_epi_g_iff_g_is_cokernel).1 ⟨hT, hS.epi_g⟩
  exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel g)
    ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm hπ.some)

include hInter in
set_option backward.isDefEq.respectTransparency false in
private theorem orderedSchemeCechInt_preservesLeftHomologyOf_affine (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    [S.homology.IsQuasicoherent] : (F).PreservesLeftHomologyOf S := by
  let e := S.cyclesIsoKernel
  let _ : (kernel S.g).IsQuasicoherent := Canonical.isQuasicoherent_kernel S.g
  let _ : S.cycles.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e.symm inferInstance
  let d : cokernel S.toCycles ≅ S.homology :=
    (cokernelIsCokernel S.toCycles).coconePointUniqueUpToIso S.homologyIsCokernel
  let _ : (cokernel S.toCycles).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso d.symm inferInstance
  let _ : S.leftHomologyData.IsPreservedBy F :=
    { g := inferInstance
      f' := orderedSchemeCechInt_preservesCokernel_of_affine f U hInter S.toCycles }
  exact Functor.PreservesLeftHomologyOf.mk' F S.leftHomologyData

set_option backward.isDefEq.respectTransparency false in
/-- Cohomology of the Čech bicomplex in the sheaf direction before transposition. -/
def orderedSchemeCechBicomplex_homologyIso
    (K : CochainComplex X.Modules ℤ) (p : ℤ) (hTerm : ∀ i, (K.X i).IsQuasicoherent)
    (hHp : (K.homology p).IsQuasicoherent) :
    (orderedSchemeCechBicomplex f U K).homology p ≅ (F).obj (K.homology p) := by
  let S := K.sc p
  let _ : S.X₁.IsQuasicoherent := hTerm ((c).prev p)
  let _ : S.X₂.IsQuasicoherent := hTerm p
  let _ : S.X₃.IsQuasicoherent := hTerm ((c).next p)
  let _ : S.homology.IsQuasicoherent := hHp
  let _ : (F).PreservesLeftHomologyOf S :=
    orderedSchemeCechInt_preservesLeftHomologyOf_affine f U hInter S
  exact S.mapHomologyIso F

set_option backward.isDefEq.respectTransparency false in
/-- Transposing a bicomplex and taking column cohomology gives its cohomology
in the original horizontal direction as an actual cochain complex. -/
def bicomplexRowCohomologyHomologyIso
    (K : HomologicalComplex₂ (ModuleCat.{u} R) c c) (p : ℤ) :
    bicomplexRowCohomology K p ≅ K.homology p := by
  let S := K.sc p
  let h := S.homologyData.left
  let E (q : ℤ) := HomologicalComplex.eval (ModuleCat.{u} R) c q
  let e (q : ℤ) : (bicomplexRowCohomology K p).X q ≅ (K.homology p).X q :=
    (h.map (E q)).homologyIso
  refine HomologicalComplex.Hom.isoOfComponents e (fun q r _ ↦ ?_)
  let φ := (shortComplexFunctor (ModuleCat.{u} R) c p).map (K.flip.d q r)
  let γ : ShortComplex.LeftHomologyMapData φ (h.map (E q)) (h.map (E r)) :=
    { φK := h.K.d q r
      φH := h.H.d q r
      commi := by exact (h.i.comm q r).symm
      commf' := by
        rw [ShortComplex.LeftHomologyData.map_f', ShortComplex.LeftHomologyData.map_f']
        exact h.f'.comm q r
      commπ := by exact h.π.comm q r }
  exact γ.homologyMap_comm.symm

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal cohomology of the Čech bicomplex is the Čech complex
of the actual cohomology sheaf. -/
def orderedSchemeCechRowCohomologyIso
    (K : CochainComplex X.Modules ℤ) (p : ℤ) (hTerm : ∀ i, (K.X i).IsQuasicoherent)
    (hHp : (K.homology p).IsQuasicoherent) :
    bicomplexRowCohomology (orderedSchemeCechBicomplex f U K) p ≅
      (F).obj (K.homology p) :=
  bicomplexRowCohomologyHomologyIso (orderedSchemeCechBicomplex f U K) p ≪≫
    orderedSchemeCechBicomplex_homologyIso f U hInter K p hTerm hHp

/-- A complex of quasi-coherent sheaves with cohomology concentrated in degree `p`
has total Čech cohomology given by its cohomology sheaf, shifted by `p`. -/
def orderedSchemeCechTotalHomologyIsoOfConcentrated [Fintype ι]
    (K : CochainComplex X.Modules ℤ) (p n : ℤ) (hTerm : ∀ i, (K.X i).IsQuasicoherent)
    (hHp : (K.homology p).IsQuasicoherent)
    (hK : ∀ i, i ≠ p → IsZero (K.homology i)) :
    (orderedSchemeCechTotal f U K).homology n ≅ ((F).obj (K.homology p)).homology (n - p) := by
  let B := orderedSchemeCechBicomplex f U K
  have hBd (q : ℤ) (hq : q ∉ Finset.Icc (0 : ℤ) ((Fintype.card ι : ℤ) - 1)) (i : ℤ) :
      IsZero ((B.X i).X q) := orderedSchemeCechInt_isZero_outside f U (K.X i) q hq
  have hz (q i : ℤ) (hi : i ≠ p) : IsZero ((bicomplexRow B q).homology i) := by
    let _ : (K.X p).IsQuasicoherent := hTerm p
    let e₀ : kernel (𝟙 (K.X p)) ≅ K.homology i :=
      (isZero_kernel_of_mono (𝟙 (K.X p))).iso (hK i hi)
    have hHi : (K.homology i).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e₀
        (Canonical.isQuasicoherent_kernel (𝟙 (K.X p)))
    let E := HomologicalComplex.eval (ModuleCat.{u} R) c q
    let e := E.mapIso (orderedSchemeCechRowCohomologyIso f U hInter K i hTerm hHi)
    exact ((F ⋙ E).map_isZero (hK i hi)).of_iso e
  exact boundedBicomplexTotalSingleHorizontalCohomologyIso B 0
    ((Fintype.card ι : ℤ) - 1) p n hBd hz ≪≫
    homologyMapIso (orderedSchemeCechRowCohomologyIso f U hInter K p hTerm hHp) (n - p)

/-- The Čech bicomplex map obtained from a map of sheaf complexes. -/
abbrev orderedSchemeCechBicomplexMap {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) :
    orderedSchemeCechBicomplex f U K ⟶ orderedSchemeCechBicomplex f U L :=
  ((F).mapHomologicalComplex c).map g

set_option backward.isDefEq.respectTransparency false in
/-- Taking the sheaf-direction cohomology of Čech complexes is natural in the sheaf complex. -/
@[reassoc]
theorem orderedSchemeCechBicomplex_homologyIso_naturality
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (p : ℤ)
    (hTermK : ∀ i, (K.X i).IsQuasicoherent) (hTermL : ∀ i, (L.X i).IsQuasicoherent)
    (hK : (K.homology p).IsQuasicoherent) (hL : (L.homology p).IsQuasicoherent) :
    homologyMap (orderedSchemeCechBicomplexMap f U g) p ≫
      (orderedSchemeCechBicomplex_homologyIso f U hInter L p hTermL hL).hom =
    (orderedSchemeCechBicomplex_homologyIso f U hInter K p hTermK hK).hom ≫
      (F).map (homologyMap g p) := by
  have h (M : CochainComplex X.Modules ℤ) (hTerm : ∀ i, (M.X i).IsQuasicoherent)
      (hM : (M.homology p).IsQuasicoherent) : (F).PreservesLeftHomologyOf (M.sc p) := by
    let S := M.sc p
    let _ : S.X₁.IsQuasicoherent := hTerm ((c).prev p)
    let _ : S.X₂.IsQuasicoherent := hTerm p
    let _ : S.X₃.IsQuasicoherent := hTerm ((c).next p)
    let _ : S.homology.IsQuasicoherent := hM
    exact orderedSchemeCechInt_preservesLeftHomologyOf_affine f U hInter S
  let _ : (F).PreservesLeftHomologyOf (K.sc p) := h K hTermK hK
  let _ : (F).PreservesLeftHomologyOf (L.sc p) := h L hTermL hL
  exact ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor X.Modules c p).map g) F

/-- The complex map on the horizontal cohomology of a bicomplex. -/
abbrev bicomplexRowCohomologyMap {K L : HomologicalComplex₂ (ModuleCat.{u} R) c c}
    (g : K ⟶ L) (p : ℤ) : bicomplexRowCohomology K p ⟶ bicomplexRowCohomology L p :=
  bicomplexColumnCohomologyMap ((flipFunctor (ModuleCat.{u} R) c c).map g) p

set_option backward.isDefEq.respectTransparency false in
/-- The identification of horizontal cohomology with that of the original complex is natural. -/
@[reassoc]
theorem bicomplexRowCohomologyHomologyIso_naturality
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) c c} (g : K ⟶ L) (p : ℤ) :
    bicomplexRowCohomologyMap g p ≫ (bicomplexRowCohomologyHomologyIso L p).hom =
      (bicomplexRowCohomologyHomologyIso K p).hom ≫ homologyMap g p := by
  apply HomologicalComplex.Hom.ext
  funext q
  let C := CochainComplex (ModuleCat.{u} R) ℤ
  let E := HomologicalComplex.eval (ModuleCat.{u} R) c q
  let φ := (shortComplexFunctor C c p).map g
  let HK := (K.sc p).homologyData
  let HL := (L.sc p).homologyData
  let γ : ShortComplex.HomologyMapData φ HK HL := default
  have hγ : γ.left.φH = homologyMap g p := γ.homologyMap'_eq.symm
  have h := (γ.left.map E).homologyMap_comm
  change _ = _ ≫ E.map γ.left.φH at h
  rw [hγ] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal-cohomology comparison with the actual cohomology sheaf is natural. -/
@[reassoc]
theorem orderedSchemeCechRowCohomologyIso_naturality
    {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) (p : ℤ)
    (hTermK : ∀ i, (K.X i).IsQuasicoherent) (hTermL : ∀ i, (L.X i).IsQuasicoherent)
    (hK : (K.homology p).IsQuasicoherent) (hL : (L.homology p).IsQuasicoherent) :
    bicomplexRowCohomologyMap (orderedSchemeCechBicomplexMap f U g) p ≫
      (orderedSchemeCechRowCohomologyIso f U hInter L p hTermL hL).hom =
    (orderedSchemeCechRowCohomologyIso f U hInter K p hTermK hK).hom ≫
      (F).map (homologyMap g p) := by
  simp only [orderedSchemeCechRowCohomologyIso, Iso.trans_hom, Category.assoc]
  rw [bicomplexRowCohomologyHomologyIso_naturality_assoc,
    orderedSchemeCechBicomplex_homologyIso_naturality]

end QtSelection.Geometry.Cohomology
