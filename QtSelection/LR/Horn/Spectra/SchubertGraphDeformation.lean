import QtSelection.LR.Horn.Spectra.SchubertTransversality
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Local intersections of deformed Schubert graph charts

The graph action of a block operator is expressed by a polynomial equation
with no inverse. At the identity the derivative in the graph variables is
the map of differences from the three incidence subspaces.
-/

noncomputable section

open Filter
open scoped Topology

namespace QtSelection.LR.Horn

private abbrev Tangent (n : ℕ) := EuclideanSpace ℂ (Fin n)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The four blocks of a perturbation of the identity on a plane and its
complement. -/
abbrev FlagPerturbation (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  (E →L[ℂ] E) × (F →L[ℂ] E) × (E →L[ℂ] F) × (F →L[ℂ] F)

/-- The equation for the perturbed graph of `x` to lie in the graph of `y`. -/
def flagGraphResidual (P : FlagPerturbation E F) (x y : E →L[ℂ] F) : E →L[ℂ] F :=
  P.2.2.1 + (x - y) + P.2.2.2.comp x - y.comp P.1 - y.comp (P.2.1.comp x)

private theorem hasStrictFDerivAt_clm_comp_zero
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : D → Y →L[ℂ] Z} {g : D → X →L[ℂ] Y}
    {f' : D →L[ℂ] Y →L[ℂ] Z} {g' : D →L[ℂ] X →L[ℂ] Y}
    (hf : HasStrictFDerivAt f f' 0) (hg : HasStrictFDerivAt g g' 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    HasStrictFDerivAt (fun x ↦ (f x).comp (g x)) (0 : D →L[ℂ] X →L[ℂ] Z) 0 := by
  convert hf.clm_comp hg using 1
  ext x y
  simp [hf₀, hg₀]

private def block21 : FlagPerturbation E F →L[ℂ] E →L[ℂ] F :=
  (ContinuousLinearMap.fst ℂ (E →L[ℂ] F) (F →L[ℂ] F)).comp
    ((ContinuousLinearMap.snd ℂ (F →L[ℂ] E) _).comp (ContinuousLinearMap.snd ℂ _ _))

private theorem hasStrictFDerivAt_flagGraphResidual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : X →L[ℂ] FlagPerturbation E F) (x y : X →L[ℂ] E →L[ℂ] F) :
    HasStrictFDerivAt (fun z ↦ flagGraphResidual (P z) (x z) (y z))
      (block21.comp P + (x - y)) 0 := by
  let p := (ContinuousLinearMap.fst ℂ (E →L[ℂ] E) _).comp P
  let q := (ContinuousLinearMap.fst ℂ (F →L[ℂ] E) _).comp
    ((ContinuousLinearMap.snd ℂ _ _).comp P)
  let r := (ContinuousLinearMap.snd ℂ (E →L[ℂ] F) (F →L[ℂ] F)).comp
    ((ContinuousLinearMap.snd ℂ (F →L[ℂ] E) _).comp ((ContinuousLinearMap.snd ℂ _ _).comp P))
  have h₁ := hasStrictFDerivAt_clm_comp_zero r.hasStrictFDerivAt x.hasStrictFDerivAt
    (map_zero r) (map_zero x)
  have h₂ := hasStrictFDerivAt_clm_comp_zero y.hasStrictFDerivAt p.hasStrictFDerivAt
    (map_zero y) (map_zero p)
  have h₃ := hasStrictFDerivAt_clm_comp_zero q.hasStrictFDerivAt x.hasStrictFDerivAt
    (map_zero q) (map_zero x)
  have h₄ := hasStrictFDerivAt_clm_comp_zero y.hasStrictFDerivAt h₃
    (map_zero y) (by simp)
  have h := ((((block21.comp P).hasStrictFDerivAt.add
      (x.hasStrictFDerivAt.sub y.hasStrictFDerivAt)).add h₁).sub h₂).sub h₄
  simp only [sub_zero, add_zero] at h
  change HasStrictFDerivAt (fun z ↦ flagGraphResidual (P z) (x z) (y z))
    (block21.comp P + (x - y)) 0 at h
  exact h

variable {n : ℕ}

private abbrev GraphState (U V W : Submodule ℂ (Tangent n)) := Tangent n × (U × V) × W
private abbrev FlagParameters (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F
private abbrev Residuals (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  ((E →L[ℂ] F) × (E →L[ℂ] F)) × (E →L[ℂ] F)

private theorem bijective_flagGraphDirections (U V W : Submodule ℂ (Tangent n))
    (hSurj : Function.Surjective (schubertQuotientTangent U V W))
    (hKer : (U ⊓ V) ⊓ W = ⊥)
    (a : Tangent n ≃L[ℂ] (E →L[ℂ] F)) :
    Function.Bijective (fun z : GraphState U V W ↦
      ((a z.1 - a z.2.1.1.val, a z.1 - a z.2.1.2.val), a z.1 - a z.2.2.val)) := by
  let M := Tangent n
  let d (S : Submodule ℂ M) : M × S →L[ℂ] (E →L[ℂ] F) :=
    (a.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ M S)) -
      (a.toContinuousLinearMap.comp (S.subtypeL.comp (ContinuousLinearMap.snd ℂ M S)))
  let x : GraphState U V W →L[ℂ] M := ContinuousLinearMap.fst ℂ _ _
  let u : GraphState U V W →L[ℂ] U :=
    (ContinuousLinearMap.fst ℂ _ _).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  let v : GraphState U V W →L[ℂ] V :=
    (ContinuousLinearMap.snd ℂ _ _).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
  let w : GraphState U V W →L[ℂ] W :=
    (ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)
  let L : GraphState U V W →L[ℂ] Residuals E F :=
    (((d U).comp (x.prod u)).prod ((d V).comp (x.prod v))).prod
      ((d W).comp (x.prod w))
  constructor
  · change Function.Injective L
    apply (LinearMap.ker_eq_bot (f := L.toLinearMap)).mp
    apply eq_bot_iff.mpr
    rintro ⟨y, ⟨⟨b, c⟩, e⟩⟩ hy
    change ((a y - a b.val, a y - a c.val), a y - a e.val) = 0 at hy
    have hyb : y = b.val := a.injective (sub_eq_zero.mp (congrArg (fun z ↦ z.1.1) hy))
    have hyc : y = c.val := a.injective (sub_eq_zero.mp (congrArg (fun z ↦ z.1.2) hy))
    have hye : y = e.val := a.injective (sub_eq_zero.mp (congrArg Prod.snd hy))
    have hmem : y ∈ (U ⊓ V) ⊓ W :=
      ⟨⟨hyb ▸ b.property, hyc ▸ c.property⟩, hye ▸ e.property⟩
    rw [hKer] at hmem
    have hy₀ : y = 0 := hmem
    have hb : b = 0 := Subtype.ext (hyb.symm.trans hy₀)
    have hc : c = 0 := Subtype.ext (hyc.symm.trans hy₀)
    have he : e = 0 := Subtype.ext (hye.symm.trans hy₀)
    simp [hy₀, hb, hc, he]
  · rintro ⟨⟨b, c⟩, e⟩
    obtain ⟨y, hy⟩ := hSurj ((U.mkQ (a.symm b), V.mkQ (a.symm c)), W.mkQ (a.symm e))
    have hb : y - a.symm b ∈ U :=
      (Submodule.Quotient.eq U).mp (congrArg (fun z ↦ z.1.1) hy)
    have hc : y - a.symm c ∈ V :=
      (Submodule.Quotient.eq V).mp (congrArg (fun z ↦ z.1.2) hy)
    have he : y - a.symm e ∈ W :=
      (Submodule.Quotient.eq W).mp (congrArg Prod.snd hy)
    refine ⟨(y, (⟨y - a.symm b, hb⟩, ⟨y - a.symm c, hc⟩), ⟨y - a.symm e, he⟩), ?_⟩
    change ((a y - a (y - a.symm b), a y - a (y - a.symm c)), a y - a (y - a.symm e)) =
      ((b, c), e)
    simp [sub_sub_cancel]

set_option maxHeartbeats 650000 in
/-- For nearby flags there is a unique nearby graph state solving the
three incidence equations. The state records the plane and each of its
images in the original flag coordinates. -/
theorem exists_nhds_eventually_existsUnique_flagGraphResiduals
    [CompleteSpace E] [CompleteSpace F]
    (U V W : Submodule ℂ (Tangent n))
    (hSurj : Function.Surjective (schubertQuotientTangent U V W))
    (hKer : (U ⊓ V) ⊓ W = ⊥)
    (a : Tangent n ≃L[ℂ] (E →L[ℂ] F)) :
    ∃ N : Set (Tangent n × (U × V) × W), N ∈ 𝓝 0 ∧
      ∀ᶠ P : (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F in 𝓝 0,
        ∃! z : Tangent n × (U × V) × W, z ∈ N ∧
          flagGraphResidual P.1.1 (a z.1) (a z.2.1.1.val) = 0 ∧
          flagGraphResidual P.1.2 (a z.1) (a z.2.1.2.val) = 0 ∧
          flagGraphResidual P.2 (a z.1) (a z.2.2.val) = 0 := by
  let : CompleteSpace U := FiniteDimensional.complete ℂ U
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let : CompleteSpace (E →L[ℂ] E) := inferInstance
  let : CompleteSpace (F →L[ℂ] E) := inferInstance
  let : CompleteSpace (E →L[ℂ] F) := inferInstance
  let : CompleteSpace (F →L[ℂ] F) := inferInstance
  let D := FlagParameters E F × GraphState U V W
  let P : D →L[ℂ] FlagParameters E F := ContinuousLinearMap.fst ℂ _ _
  let S : D →L[ℂ] GraphState U V W := ContinuousLinearMap.snd ℂ _ _
  let p₀ := (ContinuousLinearMap.fst ℂ (FlagPerturbation E F) _).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp P)
  let p₁ := (ContinuousLinearMap.snd ℂ (FlagPerturbation E F) _).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp P)
  let p₂ := (ContinuousLinearMap.snd ℂ _ (FlagPerturbation E F)).comp P
  let x := a.toContinuousLinearMap.comp
    ((ContinuousLinearMap.fst ℂ (Tangent n) _).comp S)
  let dirs := (ContinuousLinearMap.snd ℂ (Tangent n) _).comp S
  let leftDirs := (ContinuousLinearMap.fst ℂ (U × V) W).comp dirs
  let u := a.toContinuousLinearMap.comp
    (U.subtypeL.comp ((ContinuousLinearMap.fst ℂ U V).comp leftDirs))
  let v := a.toContinuousLinearMap.comp
    (V.subtypeL.comp ((ContinuousLinearMap.snd ℂ U V).comp leftDirs))
  let w := a.toContinuousLinearMap.comp
    (W.subtypeL.comp ((ContinuousLinearMap.snd ℂ (U × V) W).comp dirs))
  let d₀ := block21.comp p₀ + (x - u)
  let d₁ := block21.comp p₁ + (x - v)
  let d₂ := block21.comp p₂ + (x - w)
  let d := (d₀.prod d₁).prod d₂
  have hd := ((hasStrictFDerivAt_flagGraphResidual p₀ x u).prodMk
    (hasStrictFDerivAt_flagGraphResidual p₁ x v)).prodMk
    (hasStrictFDerivAt_flagGraphResidual p₂ x w)
  change HasStrictFDerivAt (fun z : D ↦
    ((flagGraphResidual z.1.1.1 (a z.2.1) (a z.2.2.1.1.val),
      flagGraphResidual z.1.1.2 (a z.2.1) (a z.2.2.1.2.val)),
      flagGraphResidual z.1.2 (a z.2.1) (a z.2.2.2.val))) d (0, 0) at hd
  let L := d.comp (ContinuousLinearMap.inr ℂ (FlagParameters E F) (GraphState U V W))
  have hBij : Function.Bijective L := by
    have he : ⇑L = fun z : GraphState U V W ↦
        ((a z.1 - a z.2.1.1.val, a z.1 - a z.2.1.2.val), a z.1 - a z.2.2.val) := by
      funext z
      change ((0 + (a z.1 - a z.2.1.1.val), 0 + (a z.1 - a z.2.1.2.val)),
        0 + (a z.1 - a z.2.2.val)) = _
      simp only [zero_add]
    rw [he]
    exact bijective_flagGraphDirections U V W hSurj hKer a
  have hInv : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap hBij).toContinuousLinearEquiv, rfl⟩
  let ψ := hd.implicitFunctionOfProdDomain hInv
  have hEq := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv
  rw [nhds_prod_eq] at hEq
  obtain ⟨M, hM, N, hN, hLocal⟩ := eventually_prod_iff.mp hEq
  refine ⟨{z | N z}, hN, ?_⟩
  have hψ : ∀ᶠ Q in 𝓝 0, N (ψ Q) := (hd.tendsto_implicitFunctionOfProdDomain hInv).eventually hN
  filter_upwards [hM, hψ, hd.eventually_apply_implicitFunctionOfProdDomain hInv] with Q hMQ hNQ hQ
  have hzero : flagGraphResidual (0 : FlagPerturbation E F) 0 0 = 0 := by
    unfold flagGraphResidual
    simp
  refine ⟨ψ Q, ⟨hNQ, ?_⟩, ?_⟩
  · simpa only [ψ, Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, map_zero, hzero,
      Prod.mk.injEq, and_assoc] using hQ
  · intro z hz
    apply ((hLocal hMQ hz.1).mp ?_).symm
    rcases hz.2 with ⟨h₀, h₁, h₂⟩
    simp only [h₀, h₁, h₂, Prod.fst_zero, Prod.snd_zero, Submodule.coe_zero, map_zero, hzero]

/-- Transverse graph incidence persists under small independent block
perturbations of the three flags. The three image graphs have directions
in the original incidence subspaces. -/
theorem eventually_flagGraphResiduals_eq_zero
    [CompleteSpace E] [CompleteSpace F]
    (U V W : Submodule ℂ (Tangent n))
    (hSurj : Function.Surjective (schubertQuotientTangent U V W))
    (hKer : (U ⊓ V) ⊓ W = ⊥)
    (a : Tangent n ≃L[ℂ] (E →L[ℂ] F)) :
    ∀ᶠ P : (FlagPerturbation E F × FlagPerturbation E F) × FlagPerturbation E F in 𝓝 0,
      ∃ (y : Tangent n) (u : U) (v : V) (w : W),
        flagGraphResidual P.1.1 (a y) (a u.val) = 0 ∧
        flagGraphResidual P.1.2 (a y) (a v.val) = 0 ∧
        flagGraphResidual P.2 (a y) (a w.val) = 0 := by
  obtain ⟨_, _, h⟩ := exists_nhds_eventually_existsUnique_flagGraphResiduals U V W hSurj hKer a
  filter_upwards [h] with P hP
  obtain ⟨z, ⟨_, h₀, h₁, h₂⟩, _⟩ := hP
  exact ⟨z.1, z.2.1.1, z.2.1.2, z.2.2, h₀, h₁, h₂⟩

end QtSelection.LR.Horn
