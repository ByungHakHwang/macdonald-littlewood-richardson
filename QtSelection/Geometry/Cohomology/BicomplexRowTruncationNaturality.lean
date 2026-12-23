import QtSelection.Geometry.Cohomology.BicomplexRowTruncation

/-!
# Naturality of truncation to a single Čech cohomology row
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex ComplexShape HomologicalComplex₂

namespace QtSelection.Geometry.Cohomology

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

local notation "c" => ComplexShape.up ℤ
local notation "Bicomplex" => HomologicalComplex₂ C c c

private def truncLEMap {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    bicomplexTruncLE K q ⟶ bicomplexTruncLE L q :=
  (((embeddingUpIntLE q).truncLEFunctor C).mapHomologicalComplex c).map f

private def truncGEMap {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    bicomplexTruncGE K q ⟶ bicomplexTruncGE L q :=
  (((embeddingUpIntGE q).truncGEFunctor C).mapHomologicalComplex c).map f

private def truncRowMap {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    bicomplexTruncRow K q ⟶ bicomplexTruncRow L q :=
  truncGEMap (truncLEMap f q) q

@[reassoc]
private theorem truncLEMap_comm {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    truncLEMap f q ≫ bicomplexTruncLEInclusion L q = bicomplexTruncLEInclusion K q ≫ f := by
  apply HomologicalComplex.hom_ext
  intro p
  exact CochainComplex.ιTruncLE_naturality (f.f p) q

@[reassoc]
private theorem truncGEMap_comm {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    f ≫ bicomplexTruncGEProjection L q = bicomplexTruncGEProjection K q ≫ truncGEMap f q := by
  apply HomologicalComplex.hom_ext
  intro p
  exact (CochainComplex.πTruncGE_naturality (f.f p) q).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem supportedColumnRow_comm {K L : Bicomplex} (f : K ⟶ L) (q : ℤ)
    (hK : ∀ p r, r ≠ q → IsZero ((K.X p).X r))
    (hL : ∀ p r, r ≠ q → IsZero ((L.X p).X r)) :
    bicomplexColumnCohomologyMap f q ≫ (supportedColumnCohomologyRowIso L q hL).hom =
      (supportedColumnCohomologyRowIso K q hK).hom ≫ bicomplexRowMap f q := by
  apply HomologicalComplex.hom_ext
  intro p
  apply (cancel_epi ((K.X p).homologyπ q)).mp
  change (K.X p).homologyπ q ≫
      (HomologicalComplex.homologyMap (f.f p) q ≫ (supportedColumnCohomologyRowIso L q hL).hom.f p) =
    (K.X p).homologyπ q ≫ ((supportedColumnCohomologyRowIso K q hK).hom.f p ≫ (f.f p).f q)
  simp only [← Category.assoc, HomologicalComplex.homologyπ_naturality]
  simp [supportedColumnCohomologyRowIso, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem truncRowColumn_comm {K L : Bicomplex} (f : K ⟶ L) (q : ℤ) :
    bicomplexRowMap (truncRowMap f q) q ≫ (bicomplexTruncRowColumnCohomologyIso L q).hom =
      (bicomplexTruncRowColumnCohomologyIso K q).hom ≫ bicomplexColumnCohomologyMap f q := by
  let H := (HomologicalComplex.homologyFunctor C c q).mapHomologicalComplex c
  let h₁ := inverse_square _ _ _ _ (supportedColumnRow_comm (truncRowMap f q) q
    (bicomplexTruncRow_isZero K q) (bicomplexTruncRow_isZero L q))
  have h₂ : bicomplexColumnCohomologyMap (truncLEMap f q) q ≫
      bicomplexColumnCohomologyMap (bicomplexTruncGEProjection (bicomplexTruncLE L q) q) q =
      bicomplexColumnCohomologyMap (bicomplexTruncGEProjection (bicomplexTruncLE K q) q) q ≫
        bicomplexColumnCohomologyMap (truncRowMap f q) q := by
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp, truncGEMap_comm]
    rfl
  have h₃ : bicomplexColumnCohomologyMap (truncLEMap f q) q ≫
      bicomplexColumnCohomologyMap (bicomplexTruncLEInclusion L q) q =
      bicomplexColumnCohomologyMap (bicomplexTruncLEInclusion K q) q ≫ bicomplexColumnCohomologyMap f q := by
    change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
    rw [← H.map_comp, ← H.map_comp, truncLEMap_comm]
  let τ (M : Bicomplex) :=
    bicomplexColumnCohomologyMap (bicomplexTruncGEProjection (bicomplexTruncLE M q) q) q
  let (M : Bicomplex) (p : ℤ) : IsIso ((τ M).f p) := by
    change IsIso (HomologicalComplex.homologyMap
      (CochainComplex.πTruncGE (CochainComplex.truncLE (M.X p) q) q) q)
    infer_instance
  let (M : Bicomplex) : IsIso (τ M) := HomologicalComplex.Hom.isIso_of_components (τ M)
  have h₂' := inverse_square (asIso (τ K)) (asIso (τ L))
    (bicomplexColumnCohomologyMap (truncLEMap f q) q)
    (bicomplexColumnCohomologyMap (truncRowMap f q) q) h₂
  simp only [bicomplexTruncRowColumnCohomologyIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂', h₃]

section Total

variable {R : Type u} [CommRing R]

private abbrev ModuleBicomplex (R : Type u) [CommRing R] :=
  HomologicalComplex₂ (ModuleCat.{u} R) c c

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem truncRowTotal_comm {K L : ModuleBicomplex R} (f : K ⟶ L) (q : ℤ) :
    total.map (truncRowMap f q) c ≫
        (singleRowTotalIso (bicomplexTruncRow L q) q (bicomplexTruncRow_isZero L q)).hom ≫
          (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-q)).map
            (bicomplexTruncRowColumnCohomologyIso L q).hom =
      (singleRowTotalIso (bicomplexTruncRow K q) q (bicomplexTruncRow_isZero K q)).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-q)).map
          (bicomplexTruncRowColumnCohomologyIso K q).hom ≫
        (CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-q)).map
          (bicomplexColumnCohomologyMap f q) := by
  rw [singleRowTotalIso_naturality_assoc (truncRowMap f q) q
    (bicomplexTruncRow_isZero K q) (bicomplexTruncRow_isZero L q),
    ← Functor.map_comp, truncRowColumn_comm, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The single-row Čech total-cohomology calculation is natural in the bicomplex. -/
@[reassoc]
theorem boundedBicomplexTotalSingleCohomologyRowIso_naturality
    {K L : ModuleBicomplex R} (f : K ⟶ L) (a b a' b' q n : ℤ)
    (hK : ∀ p, p ∉ Finset.Icc a b → ∀ r, IsZero ((K.X p).X r))
    (hL : ∀ p, p ∉ Finset.Icc a' b' → ∀ r, IsZero ((L.X p).X r))
    (hcK : ∀ p r, r ≠ q → IsZero ((K.X p).homology r))
    (hcL : ∀ p r, r ≠ q → IsZero ((L.X p).homology r)) :
    HomologicalComplex.homologyMap (total.map f c) n ≫
        (boundedBicomplexTotalSingleCohomologyRowIso L a' b' q n hL hcL).hom =
      (boundedBicomplexTotalSingleCohomologyRowIso K a b q n hK hcK).hom ≫
        HomologicalComplex.homologyMap (bicomplexColumnCohomologyMap f q) (n - q) := by
  let D := totalFunctor (ModuleCat.{u} R) c c c
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) c n
  let W := D ⋙ H
  let G := CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (-q)
  let p (M : ModuleBicomplex R) := bicomplexTruncGEProjection (bicomplexTruncLE M q) q
  let i (M : ModuleBicomplex R) := bicomplexTruncLEInclusion M q
  let e (M : ModuleBicomplex R) :
      (bicomplexTruncRow M q).total c ≅ (bicomplexColumnCohomology M q)⟦-q⟧ :=
    singleRowTotalIso (bicomplexTruncRow M q) q (bicomplexTruncRow_isZero M q) ≪≫
      G.mapIso (bicomplexTruncRowColumnCohomologyIso M q)
  have hqi (M : ModuleBicomplex R) (l u : ℤ)
      (h : ∀ p, p ∉ Finset.Icc l u → ∀ r, IsZero ((M.X p).X r))
      (hc : ∀ p r, r ≠ q → IsZero ((M.X p).homology r)) :
      QuasiIso (D.map (i M)) :=
    boundedBicomplexTotal_quasiIso_of_mono (i M) l u h
      (fun p' ↦ bicomplexTruncLEInclusion_quasiIso_f M q p' (fun r hr ↦ hc p' r (ne_of_gt hr)))
  let : QuasiIso (D.map (i K)) := hqi K a b hK hcK
  let : QuasiIso (D.map (i L)) := hqi L a' b' hL hcL
  let eI (M : ModuleBicomplex R) [QuasiIso (D.map (i M))] :=
    isoOfQuasiIsoAt (D.map (i M)) n
  have h₁ : W.map (truncLEMap f q) ≫ (eI L).hom = (eI K).hom ≫ W.map f := by
    change W.map (truncLEMap f q) ≫ W.map (i L) = W.map (i K) ≫ W.map f
    rw [← W.map_comp, ← W.map_comp, truncLEMap_comm]
  have h₂ : W.map (truncLEMap f q) ≫ W.map (p L) = W.map (p K) ≫ W.map (truncRowMap f q) := by
    rw [← W.map_comp, ← W.map_comp, truncGEMap_comm]
    rfl
  have hs : D.map (truncRowMap f q) ≫ (e L).hom = (e K).hom ≫ G.map (bicomplexColumnCohomologyMap f q) := by
    change total.map (truncRowMap f q) c ≫ (e L).hom = (e K).hom ≫ G.map (bicomplexColumnCohomologyMap f q)
    simpa only [e, G, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using truncRowTotal_comm f q
  have h₃ : W.map (truncRowMap f q) ≫ H.map (e L).hom =
      H.map (e K).hom ≫ H.map (G.map (bicomplexColumnCohomologyMap f q)) := by
    change H.map (D.map (truncRowMap f q)) ≫ H.map (e L).hom = _
    rw [← H.map_comp, ← H.map_comp, hs]
  let eS := CochainComplex.ShiftSequence.shiftIso (ModuleCat.{u} R) (-q) n (n - q) (by omega)
  have h₄ : H.map (G.map (bicomplexColumnCohomologyMap f q)) ≫
      eS.hom.app (bicomplexColumnCohomology L q) =
        eS.hom.app (bicomplexColumnCohomology K q) ≫
          HomologicalComplex.homologyMap (bicomplexColumnCohomologyMap f q) (n - q) :=
    eS.hom.naturality _
  have h₁' := inverse_square (eI K) (eI L) _ _ h₁
  simp only [boundedBicomplexTotalSingleCohomologyRowIso, Iso.trans_hom,
    Iso.symm_hom, isoOfQuasiIsoAt_hom, HomologicalComplex.homologyMapIso_hom, Category.assoc]
  change W.map f ≫ (eI L).inv ≫ W.map (p L) ≫ H.map (e L).hom ≫
      eS.hom.app (bicomplexColumnCohomology L q) =
    (eI K).inv ≫ W.map (p K) ≫ H.map (e K).hom ≫ eS.hom.app (bicomplexColumnCohomology K q) ≫ _
  rw [reassoc_of% h₁', reassoc_of% h₂, reassoc_of% h₃, h₄]

end Total

end QtSelection.Geometry.Cohomology
