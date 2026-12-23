import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Transport of linearized equation kernels

A local differentiable inverse pair identifies the kernels of two lists
of linearized equations if the pullbacks of the two equation lists are
continuous linear combinations of the other lists. Only continuity of
the coefficients is used, since both equation lists vanish at the points.
-/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace QtSelection.Geometry.HamiltonianFlow

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- At a zero of a differentiable function, a continuous operator
coefficient acts on the derivative by its value at that zero. -/
theorem hasFDerivAt_clm_apply_of_zero {g : E → F} {dg : E →L[𝕜] F} {x : E}
    (hg : HasFDerivAt g dg x) (hx : g x = 0) {a : E → F →L[𝕜] G}
    (ha : ContinuousAt a x) :
    HasFDerivAt (fun y ↦ a y (g y)) ((a x).comp dg) x := by
  apply HasFDerivAt.of_isLittleO
  have hC : ContinuousAt (fun y ↦ ‖a y - a x‖) x := (ha.sub continuousAt_const).norm
  have hA : (fun y ↦ ‖a y - a x‖) =o[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (by simpa only [sub_self, norm_zero] using hC.tendsto)
  have hg' : (fun y ↦ ‖g y‖) =O[𝓝 x] (fun y ↦ ‖y - x‖) := by
    simpa only [hx, sub_zero] using hg.isBigO_sub.norm_left.norm_right
  have hPart : (fun y ↦ (a y - a x) (g y)) =o[𝓝 x] (fun y ↦ y - x) := by
    apply IsBigO.trans_isLittleO
      (g := fun y ↦ ‖a y - a x‖ * ‖g y‖)
    · apply IsBigO.of_bound 1
      filter_upwards [] with y
      simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (norm_nonneg (a y - a x)) (norm_nonneg (g y)))] using
        (a y - a x).le_opNorm (g y)
    · exact (by simpa only [one_mul] using hA.mul_isBigO hg' :
        (fun y ↦ ‖a y - a x‖ * ‖g y‖) =o[𝓝 x] (fun y ↦ ‖y - x‖)).of_norm_right
  have hRest : (fun y ↦ a x (g y - dg (y - x))) =o[𝓝 x] (fun y ↦ y - x) :=
    ((a x).isBigO_comp _ _).trans_isLittleO (by simpa only [hx, sub_zero] using hg.isLittleO)
  apply (hPart.add hRest).congr_left
  intro y
  simp only [hx, map_zero, sub_zero, ContinuousLinearMap.comp_apply,
    sub_apply, map_sub]
  abel

/-- If a germ pulls back the target equations to linear combinations of
the source equations, its derivative maps source tangent vectors to target
tangent vectors. This only requires continuity of the multipliers. -/
theorem mapsTo_tangentKernel_of_equations
    {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {f : E → F} {df : E →L[𝕜] F} {x : E}
    {g : E → G} {dg : E →L[𝕜] G} {h : F → H} {dh : F →L[𝕜] H}
    {a : E → G →L[𝕜] H} (hFx : HasFDerivAt f df x)
    (hGx : HasFDerivAt g dg x) (hG0 : g x = 0) (hHy : HasFDerivAt h dh (f x))
    (hAx : ContinuousAt a x) (hEq : h ∘ f =ᶠ[𝓝 x] fun y ↦ a y (g y)) :
    Set.MapsTo df dg.toLinearMap.ker dh.toLinearMap.ker := by
  have h₁ := hHy.comp x hFx
  have h₂ := (hasFDerivAt_clm_apply_of_zero hGx hG0 hAx).congr_of_eventuallyEq hEq
  have heq := h₁.unique h₂
  intro v hv
  apply LinearMap.mem_ker.mpr
  have hv' : dg v = 0 := hv
  change dh (df v) = 0
  rw [← ContinuousLinearMap.comp_apply, heq, ContinuousLinearMap.comp_apply, hv', map_zero]

/-- Differentiable inverse germs preserving the equation ideals identify the
kernels of their linearized equations. -/
def tangentKernelEquivOfEquations
    {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {f : E → F} {df : E →L[𝕜] F} {ι : F → E} {dι : F →L[𝕜] E}
    {g : E → G} {dg : E →L[𝕜] G} {h : F → H} {dh : F →L[𝕜] H}
    {a : E → G →L[𝕜] H} {b : F → H →L[𝕜] G} {x : E} {y : F}
    (hy : f x = y) (hx : ι y = x)
    (hF : HasFDerivAt f df x) (hI : HasFDerivAt ι dι y)
    (hLeft : ι ∘ f =ᶠ[𝓝 x] id) (hRight : f ∘ ι =ᶠ[𝓝 y] id)
    (hG : HasFDerivAt g dg x) (hG0 : g x = 0) (hH : HasFDerivAt h dh y) (hH0 : h y = 0)
    (hA : ContinuousAt a x) (hB : ContinuousAt b y)
    (hEqA : h ∘ f =ᶠ[𝓝 x] fun z ↦ a z (g z))
    (hEqB : g ∘ ι =ᶠ[𝓝 y] fun z ↦ b z (h z)) :
    dg.toLinearMap.ker ≃ₗ[𝕜] dh.toLinearMap.ker := by
  have hF' : HasFDerivAt f df (ι y) := hx ▸ hF
  have hI' : HasFDerivAt ι dι (f x) := hy ▸ hI
  have hLL : dι.comp df = ContinuousLinearMap.id 𝕜 E :=
    (hI'.comp x hF).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hLeft)
  have hRR : df.comp dι = ContinuousLinearMap.id 𝕜 F :=
    (hF'.comp y hI).unique ((hasFDerivAt_id y).congr_of_eventuallyEq hRight)
  have hMapA := mapsTo_tangentKernel_of_equations hF hG hG0 (hy ▸ hH) hA hEqA
  have hMapB := mapsTo_tangentKernel_of_equations hI hH hH0 (hx ▸ hG) hB hEqB
  refine
    { toFun := fun z ↦ ⟨df z, hMapA z.property⟩
      invFun := fun z ↦ ⟨dι z, hMapB z.property⟩
      map_add' := fun u v ↦ Subtype.ext (map_add df (u : E) (v : E))
      map_smul' := fun c v ↦ Subtype.ext (map_smul df c (v : E))
      left_inv := ?_
      right_inv := ?_ }
  · intro v
    apply Subtype.ext
    exact DFunLike.congr_fun hLL (v : E)
  · intro v
    apply Subtype.ext
    exact DFunLike.congr_fun hRR (v : F)

end QtSelection.Geometry.HamiltonianFlow
