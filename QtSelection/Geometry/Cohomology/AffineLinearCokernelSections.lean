import QtSelection.Geometry.Canonical.AffineQuasicoherentKernel
import QtSelection.Geometry.Cohomology.AffineLinearSectionsExact

/-!
# Cokernels on affine sections
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace QtSelection.Geometry.Cohomology

universe u


variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
  (U : X.Opens) (hU : IsAffineOpen U) (S : ShortComplex X.Modules)
  [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]

include hU in
/-- An actual cokernel of quasi-coherent scheme modules remains exact
and surjective on any affine open, keeping the base-ring action. -/
theorem schemeLinearSections_exact_surjective_of_cokernel
    (hS : IsColimit (CokernelCofork.ofπ S.g S.zero)) :
    Function.Exact (schemeLinearSections f U |>.map S.f).hom (schemeLinearSections f U |>.map S.g).hom ∧
      Function.Surjective (schemeLinearSections f U |>.map S.g).hom := by
  let G := schemeLinearSections f U
  have hExact : S.Exact := S.exact_of_g_is_cokernel hS
  have hEpi : Epi S.g := epi_of_isColimit_cofork hS
  let l : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  have : Epi l := hExact.epi_kernelLift
  have : (kernel S.g).IsQuasicoherent := Canonical.isQuasicoherent_kernel S.g
  have hLift : Function.Surjective (G.map l).hom :=
    schemeModule_app_surjective_of_epi_affine l U hU
  let K := ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition S.g)
  have hK : K.ShortExact :=
    ShortComplex.ShortExact.mk' (K.exact_of_f_is_kernel (kernelIsKernel S.g)) inferInstance hEpi
  have hΓ := schemeLinearSections_shortExact_of_affine f U hU K hK
  have hKer : Function.Exact (K.map G).f (K.map G).g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (K.map G)).mp hΓ.exact
  refine ⟨fun x => ?_, hΓ.moduleCat_surjective_g⟩
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := (hKer x).mp hx
    obtain ⟨y, hy⟩ := hLift z
    refine ⟨y, ?_⟩
    have he : G.map l ≫ (K.map G).f = (S.map G).f := by
      change G.map l ≫ G.map (kernel.ι S.g) = G.map S.f
      rw [← G.map_comp, kernel.lift_ι]
    change (S.map G).f y = x
    rw [← he]
    exact (congrArg (K.map G).f.hom hy).trans hz
  · rintro ⟨y, rfl⟩
    exact (S.map G).zero_apply y

end QtSelection.Geometry.Cohomology
