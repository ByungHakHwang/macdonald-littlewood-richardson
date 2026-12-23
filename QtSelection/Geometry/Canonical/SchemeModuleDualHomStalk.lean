import QtSelection.Geometry.Canonical.SchemeModuleDualHomRestriction
import QtSelection.Geometry.Canonical.SchemeModuleNativeStalk

/-!
# Evaluation of the actual stalk of internal Hom
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace QtSelection.Geometry.Canonical

universe u

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Evaluating a family on a section commutes with restriction to a subopen. -/
theorem schemeModuleInternalHomSectionEval_restriction {U V : X.Opens} (i : V ⟶ U)
    (φ : Γ(schemeModuleInternalHom M N, U)) (m : Γ(M, U)) :
    N.presheaf.map i.op (schemeModuleInternalHomSectionEval M N U φ m) =
      schemeModuleInternalHomSectionEval M N V ((schemeModuleInternalHom M N).presheaf.map i.op φ)
        (M.presheaf.map i.op m) := by
  change N.val.map i.op (φ.1 (𝟙 (op U)) m) = φ.1 (i.op ≫ 𝟙 (op V)) (M.val.map i.op m)
  exact (φ.2 (𝟙 (op U)) i.op m).trans
    (PresheafOfModules.InternalHom.congr_app φ (Subsingleton.elim _ _) _)

private theorem exists_common_module_germs (M N : X.Modules) (x : X)
    (a : schemeModuleStalk M x) (b : schemeModuleStalk N x) {W : X.Opens} (hx : x ∈ W) :
    ∃ U ≤ W, ∃ (hU : x ∈ U) (m : Γ(M, U)) (n : Γ(N, U)),
      schemeModuleStalkGerm M x U hU m = a ∧ schemeModuleStalkGerm N x U hU n = b := by
  obtain ⟨V, hVW, hV, m, hm⟩ := M.presheaf.exists_le_germ_eq a hx
  obtain ⟨U, hUV, hU, n, hn⟩ := N.presheaf.exists_le_germ_eq b hV
  exact ⟨U, hUV.trans hVW, hU, M.presheaf.map (homOfLE hUV).op m, n,
    (M.presheaf.germ_res_apply (homOfLE hUV) x hU m).trans hm, hn⟩

local notation "H" => schemeModuleInternalHom M N

private structure InternalHomGermPair (x : X) (φ : schemeModuleStalk H x) (m : schemeModuleStalk M x) where
  U : X.Opens
  hx : x ∈ U
  localMap : Γ(H, U)
  sectionArg : Γ(M, U)
  map_germ : schemeModuleStalkGerm H x U hx localMap = φ
  arg_germ : schemeModuleStalkGerm M x U hx sectionArg = m

private def chooseInternalHomGermPair (x : X) (φ : schemeModuleStalk H x) (m : schemeModuleStalk M x) :
    InternalHomGermPair x φ m := Classical.choice (by
  obtain ⟨U, _, hU, f, s, hf, hs⟩ := exists_common_module_germs H M x φ m
    (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨⟨U, hU, f, s, hf, hs⟩⟩)

private def internalHomStalkEvalPair (x : X) (φ : schemeModuleStalk H x) (m : schemeModuleStalk M x) :
    schemeModuleStalk N x :=
  let p := chooseInternalHomGermPair x φ m
  schemeModuleStalkGerm N x p.U p.hx (schemeModuleInternalHomSectionEval M N p.U p.localMap p.sectionArg)

private theorem refine_restriction_equality (F : TopCat.Presheaf Ab.{u} X) {U V W T : X.Opens}
    (jU : W ⟶ U) (jV : W ⟶ V) (k : T ⟶ W) (kU : T ⟶ U) (kV : T ⟶ V)
    (s : F.obj (op U)) (t : F.obj (op V)) (h : F.map jU.op s = F.map jV.op t) :
    F.map kU.op s = F.map kV.op t := by
  have hU : kU = k ≫ jU := Subsingleton.elim _ _
  have hV : kV = k ≫ jV := Subsingleton.elim _ _
  subst kU
  subst kV
  simpa only [op_comp, Functor.map_comp_apply] using congrArg (fun z ↦ F.map k.op z) h

private theorem internalHomStalkEval_germ_agree (x : X) {U V : X.Opens}
    (hU : x ∈ U) (hV : x ∈ V) (f : Γ(H, U)) (g : Γ(H, V)) (m : Γ(M, U)) (n : Γ(M, V))
    (hf : schemeModuleStalkGerm H x U hU f = schemeModuleStalkGerm H x V hV g)
    (hm : schemeModuleStalkGerm M x U hU m = schemeModuleStalkGerm M x V hV n) :
    schemeModuleStalkGerm N x U hU (schemeModuleInternalHomSectionEval M N U f m) =
      schemeModuleStalkGerm N x V hV (schemeModuleInternalHomSectionEval M N V g n) := by
  obtain ⟨A, hA, iU, iV, hfg⟩ := (H).presheaf.germ_eq x hU hV f g hf
  obtain ⟨B, hB, jU, jV, hmn⟩ := M.presheaf.germ_eq x hU hV m n hm
  let W := A ⊓ B
  have hW : x ∈ W := ⟨hA, hB⟩
  let kU : W ⟶ U := homOfLE (inf_le_left.trans (leOfHom iU))
  let kV : W ⟶ V := homOfLE (inf_le_left.trans (leOfHom iV))
  have hfg' := refine_restriction_equality (H).presheaf iU iV (homOfLE inf_le_left) kU kV f g hfg
  have hmn' := refine_restriction_equality M.presheaf jU jV (homOfLE inf_le_right) kU kV m n hmn
  apply N.presheaf.germ_ext W hW kU kV
  exact (schemeModuleInternalHomSectionEval_restriction kU f m).trans
    ((congrArg₂ (fun z s ↦ schemeModuleInternalHomSectionEval M N W z s) hfg' hmn').trans
      (schemeModuleInternalHomSectionEval_restriction kV g n).symm)

private theorem internalHomStalkEvalPair_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (f : Γ(H, U)) (m : Γ(M, U)) :
    internalHomStalkEvalPair x (schemeModuleStalkGerm H x U hx f) (schemeModuleStalkGerm M x U hx m) =
      schemeModuleStalkGerm N x U hx (schemeModuleInternalHomSectionEval M N U f m) := by
  let p := chooseInternalHomGermPair x (schemeModuleStalkGerm H x U hx f) (schemeModuleStalkGerm M x U hx m)
  exact internalHomStalkEval_germ_agree x p.hx hx p.localMap f p.sectionArg m p.map_germ p.arg_germ

private theorem exists_common_three_module_germs (L M N : X.Modules) (x : X)
    (a : schemeModuleStalk L x) (b : schemeModuleStalk M x) (c : schemeModuleStalk N x) :
    ∃ (V : X.Opens) (hV : x ∈ V) (s : Γ(L, V)) (t : Γ(M, V)) (u : Γ(N, V)),
      schemeModuleStalkGerm L x V hV s = a ∧ schemeModuleStalkGerm M x V hV t = b ∧
      schemeModuleStalkGerm N x V hV u = c := by
  obtain ⟨U, _, hU, s, t, hs, ht⟩ := exists_common_module_germs L M x a b
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hVU, hV, u, hu⟩ := N.presheaf.exists_le_germ_eq c hU
  let i := homOfLE hVU
  exact ⟨V, hV, L.presheaf.map i.op s, M.presheaf.map i.op t, u,
    (L.presheaf.germ_res_apply i x hV s).trans hs, (M.presheaf.germ_res_apply i x hV t).trans ht, hu⟩

private theorem exists_common_scalar_module_germs (M N : X.Modules) (x : X)
    (r : X.presheaf.stalk x) (a : schemeModuleStalk M x) (b : schemeModuleStalk N x) :
    ∃ (V : X.Opens) (hV : x ∈ V) (r₀ : Γ(X, V)) (s : Γ(M, V)) (t : Γ(N, V)),
      X.presheaf.germ V x hV r₀ = r ∧ schemeModuleStalkGerm M x V hV s = a ∧
      schemeModuleStalkGerm N x V hV t = b := by
  obtain ⟨U, hU, q, hq⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hVU, hV, s, t, hs, ht⟩ := exists_common_module_germs M N x a b hU
  exact ⟨V, hV, X.presheaf.map (homOfLE hVU).op q, s, t,
    (X.presheaf.germ_res_apply (homOfLE hVU) x hV q).trans hq, hs, ht⟩

set_option maxHeartbeats 1400000 in
/-- A germ of an internal Hom section induces the actual linear map of stalk
modules. The map evaluates two representatives on a common neighborhood. -/
def schemeModuleInternalHomStalkEval (M N : X.Modules) (x : X) :
    schemeModuleStalk (schemeModuleInternalHom M N) x →ₗ[X.presheaf.stalk x]
      (schemeModuleStalk M x →ₗ[X.presheaf.stalk x] schemeModuleStalk N x) where
  toFun f := {
    toFun := internalHomStalkEvalPair x f
    map_add' m n := by
      obtain ⟨V, hV, f₀, m₀, n₀, hf, hm, hn⟩ := exists_common_three_module_germs
        (schemeModuleInternalHom M N) M M x f m n
      rw [← hf, ← hm, ← hn, ← (schemeModuleStalkGerm M x V hV).map_add,
          internalHomStalkEvalPair_germ, internalHomStalkEvalPair_germ,
          internalHomStalkEvalPair_germ, map_add, map_add]
    map_smul' r m := by
      obtain ⟨V, hV, r₀, f₀, m₀, hr, hf, hm⟩ := exists_common_scalar_module_germs
        (schemeModuleInternalHom M N) M x r f m
      rw [← hr, ← hf, ← hm, ← (schemeModuleStalkGerm M x V hV).map_smulₛₗ]
      rw [internalHomStalkEvalPair_germ, internalHomStalkEvalPair_germ]
      rw [map_smul, (schemeModuleStalkGerm N x V hV).map_smulₛₗ]
      rfl }
  map_add' f g := by
    apply LinearMap.ext
    intro m
    change internalHomStalkEvalPair x (f + g) m =
      internalHomStalkEvalPair x f m + internalHomStalkEvalPair x g m
    obtain ⟨V, hV, f₀, g₀, m₀, hf, hg, hm⟩ := exists_common_three_module_germs
      (schemeModuleInternalHom M N) (schemeModuleInternalHom M N) M x f g m
    rw [← hf, ← hg, ← hm, ← (schemeModuleStalkGerm (schemeModuleInternalHom M N) x V hV).map_add,
        internalHomStalkEvalPair_germ, internalHomStalkEvalPair_germ, internalHomStalkEvalPair_germ,
        map_add, LinearMap.add_apply, map_add]
  map_smul' r f := by
    apply LinearMap.ext
    intro m
    change internalHomStalkEvalPair x (r • f) m = r • internalHomStalkEvalPair x f m
    obtain ⟨V, hV, r₀, f₀, m₀, hr, hf, hm⟩ := exists_common_scalar_module_germs
      (schemeModuleInternalHom M N) M x r f m
    rw [← hr, ← hf, ← hm, ← (schemeModuleStalkGerm (schemeModuleInternalHom M N) x V hV).map_smulₛₗ,
        internalHomStalkEvalPair_germ, internalHomStalkEvalPair_germ, map_smul,
        LinearMap.smul_apply, (schemeModuleStalkGerm N x V hV).map_smulₛₗ]

@[simp] theorem schemeModuleInternalHomStalkEval_germ (x : X) (U : X.Opens) (hx : x ∈ U)
    (f : Γ(H, U)) (m : Γ(M, U)) :
    schemeModuleInternalHomStalkEval M N x (schemeModuleStalkGerm H x U hx f)
        (schemeModuleStalkGerm M x U hx m) =
      schemeModuleStalkGerm N x U hx (schemeModuleInternalHomSectionEval M N U f m) :=
  internalHomStalkEvalPair_germ x U hx f m

/-- On the literal stalks, precomposition acts by the literal stalk map of
the source morphism. -/
theorem schemeModuleInternalHomStalkEval_precomp {P : X.Modules} (ψ : P ⟶ M) (x : X)
    (f : schemeModuleStalk H x) :
    schemeModuleInternalHomStalkEval P N x
        (schemeModuleStalkMap x (schemeModuleInternalHomPrecomp ψ) f) =
      (schemeModuleInternalHomStalkEval M N x f).comp (schemeModuleStalkMap x ψ).hom := by
  apply LinearMap.ext
  intro m
  obtain ⟨V, _, hV, g, n, hg, hn⟩ := exists_common_module_germs H P x f m
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← hg, ← hn, LinearMap.comp_apply]
  have h₁ : schemeModuleStalkMap x (schemeModuleInternalHomPrecomp (N := N) ψ)
      (schemeModuleStalkGerm H x V hV g) = schemeModuleStalkGerm (schemeModuleInternalHom P N) x V hV
        ((schemeModuleInternalHomPrecomp (N := N) ψ).app V g) := schemeModuleStalkMap_germ ..
  have h₂ : schemeModuleStalkMap x ψ (schemeModuleStalkGerm P x V hV n) =
      schemeModuleStalkGerm M x V hV (ψ.app V n) := schemeModuleStalkMap_germ ..
  rw [h₁, h₂, schemeModuleInternalHomStalkEval_germ, schemeModuleInternalHomStalkEval_germ,
    schemeModuleInternalHomSectionEval_precomp]
  rfl

end QtSelection.Geometry.Canonical
