# NYLL projective-space Čech sources

This directory includes the 44 upstream Lean modules imported transitively by the project’s negative twisting sheaf and top Čech comparison. The `LICENSE` and `NOTICE` files reproduce the upstream license and attribution notices. Each Lean file retains its source-specific copyright and authorship header.

The extract is from [NYLL revision `85d94d1c4ede2fc5ccd78348876dd22a290185e8`](https://github.com/n-yamaguchi-0729/NYLL/tree/85d94d1c4ede2fc5ccd78348876dd22a290185e8). Upstream pins Lean 4.36.0 with Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The project pins Lean 4.35.0 with Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Imports of `Nyll.*` use the vendored prefix `QtSelection.Upstream.NYLL.*`. The declarations retain their upstream namespaces. Modified files record the changes in their headers. Three files in `SchemeTheory/Cohomology/Cech` use the project’s pinned Mathlib names for endomorphisms.

- `ModulePresheafCechFiniteUnitClosedImmersionProj.lean` uses `Module.End.mul_apply` in two rewrites.
- `ProjSpaceCechGradedModule.lean` uses `Module.End.mul_apply` and `Module.End.one_apply` in five proof lines.
- `ProjSpaceCechGradedModuleHEquivPi.lean` uses `Module.End.mul_apply` in two proof lines.

`../../Geometry/Canonical/ProjectiveNegativeCech.lean` adapts the upstream positive comparison `Nyll/SchemeTheory/ProjectiveSpace/TwistingSheafCechComparison.lean` to negative twisting sheaves and retains the upstream copyright and authorship header.

## Source manifest

Paths in this list are relative to the upstream repository.

- `Nyll/SchemeTheory/Cohomology/Cech/ModulePresheafCechFiniteUnitClosedImmersionProj.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/OrderedAffineCoverCech.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/OrderedFaceMaps.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModule.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModuleDSq.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModuleFiniteCohomology.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModuleFiniteCohomologyFD.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModuleFiniteCohomologyPiFD.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModuleHEquivFD.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModuleHEquivPi.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModulePresentationFiniteH.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechGradedModulePresentationKerIsFG.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechShiftedFractions.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechTwist.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechTwistDSq.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/ProjSpaceCechTwistFiniteCohomology.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/TwoAffineOpenCover.lean`
- `Nyll/SchemeTheory/Cohomology/Cech/TwoChartCech.lean`
- `Nyll/SchemeTheory/Cohomology/Sheaves/CoherentBaseChange.lean`
- `Nyll/SchemeTheory/Cohomology/Sheaves/FrameSectionEquivalence.lean`
- `Nyll/SchemeTheory/Cohomology/Sheaves/ModuleSheafPresheaf.lean`
- `Nyll/SchemeTheory/Cohomology/Sheaves/OModulePresheafHom.lean`
- `Nyll/SchemeTheory/Modules/Descent/GlueOfCocycle.lean`
- `Nyll/SchemeTheory/Modules/FiniteType/FiniteGeneratingSections.lean`
- `Nyll/SchemeTheory/Modules/FiniteType/FiniteTypeAffineSections.lean`
- `Nyll/SchemeTheory/Modules/Frames/Frames.lean`
- `Nyll/SchemeTheory/Modules/InternalHomSheaf.lean`
- `Nyll/SchemeTheory/Modules/Localization/AbelianSectionLocalization.lean`
- `Nyll/SchemeTheory/Modules/Localization/SectionLocalization.lean`
- `Nyll/SchemeTheory/Modules/PresheafInternalHom.lean`
- `Nyll/SchemeTheory/Modules/Quasicoherent/QuasicoherentAffineLocalization.lean`
- `Nyll/SchemeTheory/Modules/Quasicoherent/QuasicoherentLocal.lean`
- `Nyll/SchemeTheory/Modules/Sections/SectionsAlgebra.lean`
- `Nyll/SchemeTheory/Modules/Sections/SectionsGluing.lean`
- `Nyll/SchemeTheory/Modules/Tensor/Monoidal.lean`
- `Nyll/SchemeTheory/Modules/Tensor/SheafificationMonoidal.lean`
- `Nyll/SchemeTheory/Modules/Tensor/TensorPowers.lean`
- `Nyll/SchemeTheory/Modules/Tensor/TensorSections.lean`
- `Nyll/SchemeTheory/ProjectiveSpace/Basic.lean`
- `Nyll/SchemeTheory/ProjectiveSpace/Cover.lean`
- `Nyll/SchemeTheory/ProjectiveSpace/TwistingSheafCocycle.lean`
- `Nyll/SchemeTheory/ProjectiveSpace/TwistingSheafHomogeneousRatios.lean`
- `Nyll/SchemeTheory/ProjectiveSpace/UnitFractionEvaluation.lean`
- `Nyll/SchemeTheory/ProjectiveSpace/UnitFractionSections.lean`
