import QtSelection.Geometry.Cohomology.AffineLinearCokernelSections

/-!
# Homology commutes with sections on affine opens

For a complex of quasi-coherent sheaves, the affine section homology identifies
with sections of the actual cohomology sheaf. The comparison is compatible
with maps of complexes and restrictions between affine opens.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open QtSelection.Geometry.Cohomology.IncreasingCech

namespace QtSelection.Geometry.Cohomology

universe u v

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

/-- The affine section functor preserves the homology of a short complex whose sheaves and
homology sheaf are quasi-coherent. -/
theorem schemeLinearSections_preservesLeftHomologyOf_affine
    (U : X.Opens) (hU : IsAffineOpen U) (S : ShortComplex X.Modules)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    [S.homology.IsQuasicoherent] : (schemeLinearSections f U).PreservesLeftHomologyOf S := by
  let F := schemeLinearSections f U
  let _ : (kernel S.g).IsQuasicoherent := Canonical.isQuasicoherent_kernel S.g
  let _ : S.cycles.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso S.cyclesIsoKernel.symm inferInstance
  let T := ShortComplex.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ
  let _ : T.X₁.IsQuasicoherent := inferInstanceAs S.X₁.IsQuasicoherent
  let _ : T.X₂.IsQuasicoherent := inferInstanceAs S.cycles.IsQuasicoherent
  let _ : T.X₃.IsQuasicoherent := inferInstanceAs S.homology.IsQuasicoherent
  have hT := schemeLinearSections_exact_surjective_of_cokernel f U hU T S.homologyIsCokernel
  have hExact : (T.map F).Exact :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (T.map F)).mpr hT.1
  let _ : Epi (T.map F).g := (ModuleCat.epi_iff_surjective _).mpr hT.2
  let _ : S.leftHomologyData.IsPreservedBy F :=
    { g := inferInstance
      f' := preservesColimit_of_preserves_colimit_cocone S.homologyIsCokernel
        ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm hExact.gIsCokernel) }
  exact Functor.PreservesLeftHomologyOf.mk' F S.leftHomologyData

section Complex

variable {ι : Type v} {c : ComplexShape ι}

private theorem preservesLeftHomologyOf_sc
    (U : X.Opens) (hU : IsAffineOpen U) (K : HomologicalComplex X.Modules c) (i : ι)
    (hK : ∀ j, (K.X j).IsQuasicoherent) (hH : (K.homology i).IsQuasicoherent) :
    (schemeLinearSections f U).PreservesLeftHomologyOf (K.sc i) := by
  let S := K.sc i
  let _ : S.X₁.IsQuasicoherent := hK (c.prev i)
  let _ : S.X₂.IsQuasicoherent := hK i
  let _ : S.X₃.IsQuasicoherent := hK (c.next i)
  let _ : S.homology.IsQuasicoherent := hH
  exact schemeLinearSections_preservesLeftHomologyOf_affine f U hU S

/-- Homology of the actual section complex agrees with sections of the homology sheaf. -/
def schemeLinearSectionsHomologyIso (U : X.Opens) (hU : IsAffineOpen U)
    (K : HomologicalComplex X.Modules c) (i : ι)
    (hK : ∀ j, (K.X j).IsQuasicoherent) (hH : (K.homology i).IsQuasicoherent) :
    (((schemeLinearSections f U).mapHomologicalComplex c).obj K).homology i ≅
      (schemeLinearSections f U).obj (K.homology i) := by
  let _ := preservesLeftHomologyOf_sc f U hU K i hK hH
  exact (K.sc i).mapHomologyIso (schemeLinearSections f U)

/-- The affine section-homology comparison commutes with a map of sheaf complexes. -/
@[reassoc]
theorem schemeLinearSectionsHomologyIso_naturality (U : X.Opens) (hU : IsAffineOpen U)
    {K L : HomologicalComplex X.Modules c} (g : K ⟶ L) (i : ι)
    (hK : ∀ j, (K.X j).IsQuasicoherent) (hL : ∀ j, (L.X j).IsQuasicoherent)
    (hK' : (K.homology i).IsQuasicoherent) (hL' : (L.homology i).IsQuasicoherent) :
    homologyMap (((schemeLinearSections f U).mapHomologicalComplex c).map g) i ≫
      (schemeLinearSectionsHomologyIso f U hU L i hL hL').hom =
    (schemeLinearSectionsHomologyIso f U hU K i hK hK').hom ≫
      (schemeLinearSections f U).map (homologyMap g i) := by
  let _ := preservesLeftHomologyOf_sc f U hU K i hK hK'
  let _ := preservesLeftHomologyOf_sc f U hU L i hL hL'
  exact ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor X.Modules c i).map g)
    (schemeLinearSections f U)

/-- The base-linear section restriction along an inclusion of opens. -/
def schemeLinearSectionsRestrict {U V : X.Opens} (h : U ≤ V) :
    schemeLinearSections f V ⟶ schemeLinearSections f U where
  app M := ((schemeModuleSectionFunctor f).obj M).map (homOfLE h).op
  naturality _ _ g := (((schemeModuleSectionFunctor f).map g).naturality (homOfLE h).op).symm

/-- Affine section homology comparison commutes with restriction to another affine open. -/
@[reassoc]
theorem schemeLinearSectionsHomologyIso_restrict {U V : X.Opens} (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (K : HomologicalComplex X.Modules c) (i : ι)
    (hK : ∀ j, (K.X j).IsQuasicoherent) (hH : (K.homology i).IsQuasicoherent) :
    homologyMap (((schemeLinearSectionsRestrict f h).mapHomologicalComplex c).app K) i ≫
      (schemeLinearSectionsHomologyIso f U hU K i hK hH).hom =
    (schemeLinearSectionsHomologyIso f V hV K i hK hH).hom ≫
      (schemeLinearSectionsRestrict f h).app (K.homology i) := by
  let F := schemeLinearSections f V
  let G := schemeLinearSections f U
  let η := schemeLinearSectionsRestrict f h
  let S := K.sc i
  let _ := preservesLeftHomologyOf_sc f V hV K i hK hH
  let _ := preservesLeftHomologyOf_sc f U hU K i hK hH
  let z := S.homologyData.left
  let γ : ShortComplex.LeftHomologyMapData (S.mapNatTrans η) (z.map F) (z.map G) :=
    { φK := η.app z.K
      φH := η.app z.H
      commi := (η.naturality z.i).symm
      commf' := by
        rw [ShortComplex.LeftHomologyData.map_f', ShortComplex.LeftHomologyData.map_f']
        exact η.naturality z.f'
      commπ := η.naturality z.π }
  exact γ.homologyMap_comm

end Complex

end QtSelection.Geometry.Cohomology
