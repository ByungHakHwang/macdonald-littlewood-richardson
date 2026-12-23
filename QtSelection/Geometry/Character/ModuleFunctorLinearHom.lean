import QtSelection.Geometry.Character.DerivedInvariants

/-!
# Linear functors and homomorphisms from a finite free module

Evaluation at a vector commutes with an additive linear functor. For a
finite free source these evaluations determine a natural linear equivalence.
-/

noncomputable section

open CategoryTheory Module

namespace QtSelection.Geometry.Character

universe u

variable {R S : Type u} [CommRing R] [AddCommGroup S] [Module R S]
variable {M N : ModuleCat.{u} R}

/-- Evaluation at a vector, as a morphism of modules. -/
def moduleHomEval (s : S) : ModuleCat.of R (S →ₗ[R] M) ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun f ↦ f s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] theorem moduleHomEval_apply (s : S) (f : S →ₗ[R] M) : moduleHomEval s f = f s := rfl

/-- The rank-one map defined by a covector and a vector of the target. -/
def moduleHomInsert (s : S →ₗ[R] R) : M ⟶ ModuleCat.of R (S →ₗ[R] M) :=
  ModuleCat.ofHom
    { toFun := fun m ↦ s.smulRight m
      map_add' := fun m n ↦ by ext t; exact smul_add (s t) m n
      map_smul' := fun r m ↦ by ext t; exact smul_comm (s t) r m }

@[simp] theorem moduleHomInsert_apply (s : S →ₗ[R] R) (m : M) (t : S) :
    moduleHomInsert s m t = s t • m := rfl

variable (F : ModuleCat.{u} R ⥤ ModuleCat.{u} R) [F.Additive] [F.Linear R]

/-- Apply the functor to evaluation at each vector. -/
def moduleFunctorLinearHomMap :
    F.obj (ModuleCat.of R (S →ₗ[R] M)) →ₗ[R] (S →ₗ[R] F.obj M) where
  toFun x :=
    { toFun := fun s ↦ F.map (moduleHomEval s) x
      map_add' s t := by
        have h : moduleHomEval (s + t) = (moduleHomEval s + moduleHomEval t :
            ModuleCat.of R (S →ₗ[R] M) ⟶ M) := by
          ext f
          exact f.map_add s t
        rw [h, Functor.map_add]
        rfl
      map_smul' r s := by
        have h : moduleHomEval (r • s) = r • (moduleHomEval s :
            ModuleCat.of R (S →ₗ[R] M) ⟶ M) := by
          ext f
          exact f.map_smul r s
        rw [h, Functor.map_smul]
        rfl }
  map_add' x y := by ext s; exact map_add (F.map (moduleHomEval s)).hom x y
  map_smul' r x := by ext s; exact (F.map (moduleHomEval s)).hom.map_smul r x

@[simp] theorem moduleFunctorLinearHomMap_apply
    (x : F.obj (ModuleCat.of R (S →ₗ[R] M))) (s : S) :
    moduleFunctorLinearHomMap F x s = F.map (moduleHomEval s) x := rfl

private theorem basis_eval_insert_sum {ι : Type u} [Fintype ι] (b : Basis ι R S) :
    (∑ i, (moduleHomEval (b i) ≫ moduleHomInsert (b.coord i) :
      ModuleCat.of R (S →ₗ[R] M) ⟶ ModuleCat.of R (S →ₗ[R] M))) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  ext f s
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply]
  change (∑ i, b.coord i s • f (b i)) = f s
  calc
    _ = f (∑ i, b.repr s i • b i) := by simp only [map_sum, map_smul, Basis.coord_apply]
    _ = f s := congrArg f (b.sum_repr s)

/-- A linear additive functor commutes with linear Hom from a finite free source. -/
def moduleFunctorLinearHomEquiv [Module.Free R S] [Module.Finite R S] :
    F.obj (ModuleCat.of R (S →ₗ[R] M)) ≃ₗ[R] (S →ₗ[R] F.obj M) := by
  let b := Module.Free.chooseBasis R S
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex R S)
  let ψ : (S →ₗ[R] F.obj M) → F.obj (ModuleCat.of R (S →ₗ[R] M)) :=
    fun y ↦ ∑ i, F.map (moduleHomInsert (b.coord i)) (y (b i))
  refine LinearEquiv.ofBijective (moduleFunctorLinearHomMap F) ⟨?_, ?_⟩
  · have hleft (x : F.obj (ModuleCat.of R (S →ₗ[R] M))) :
        ψ (moduleFunctorLinearHomMap F x) = x := by
      have h := congrArg F.map (basis_eval_insert_sum (M := M) b)
      rw [Functor.map_sum, F.map_id (ModuleCat.of R (S →ₗ[R] M))] at h
      have hx := congrArg (fun f : F.obj (ModuleCat.of R (S →ₗ[R] M)) ⟶ _ ↦ f.hom x) h
      simpa only [ψ, moduleFunctorLinearHomMap_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
        Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] using hx
    exact Function.LeftInverse.injective hleft
  · intro y
    refine ⟨ψ y, b.ext fun j ↦ ?_⟩
    classical
    change (F.map (moduleHomEval (b j) : _ ⟶ M)).hom
      (∑ i, F.map (moduleHomInsert (b.coord i)) (y (b i))) = y (b j)
    rw [map_sum, Finset.sum_eq_single j]
    · have h : moduleHomInsert (b.coord j) ≫ (moduleHomEval (b j) : _ ⟶ M) = 𝟙 M := by
        ext m
        change b.coord j (b j) • m = m
        simp
      have hh := (congrArg F.map h).trans (F.map_id M)
      rw [F.map_comp] at hh
      exact congrArg (fun f : F.obj M ⟶ F.obj M ↦ f.hom (y (b j))) hh
    · intro i _ hij
      have h : moduleHomInsert (b.coord i) ≫ (moduleHomEval (b j) : _ ⟶ M) = 0 := by
        ext m
        change b.coord i (b j) • m = 0
        simp [hij]
      have hh := (congrArg F.map h).trans (Functor.map_zero F M M)
      rw [F.map_comp] at hh
      exact congrArg (fun f : F.obj M ⟶ F.obj M ↦ f.hom (y (b i))) hh
    · simp

@[simp] theorem moduleFunctorLinearHomEquiv_apply [Module.Free R S] [Module.Finite R S]
    (x : F.obj (ModuleCat.of R (S →ₗ[R] M))) (s : S) :
    moduleFunctorLinearHomEquiv F x s = F.map (moduleHomEval s) x := rfl

variable {S' : Type u} [AddCommGroup S'] [Module R S']

/-- Precomposition and postcomposition on a module of linear maps. -/
def moduleHomComp (p : S' →ₗ[R] S) (q : M ⟶ N) :
    ModuleCat.of R (S →ₗ[R] M) ⟶ ModuleCat.of R (S' →ₗ[R] N) :=
  ModuleCat.ofHom
    { toFun := fun f ↦ q.hom.comp (f.comp p)
      map_add' := fun f g ↦ by ext s; exact q.hom.map_add _ _
      map_smul' := fun r f ↦ by ext s; exact q.hom.map_smul r _ }

/-- Naturality in both the test module and the target module. -/
theorem moduleFunctorLinearHomEquiv_natural
    [Module.Free R S] [Module.Finite R S] [Module.Free R S'] [Module.Finite R S']
    (p : S' →ₗ[R] S) (q : M ⟶ N)
    (x : F.obj (ModuleCat.of R (S →ₗ[R] M))) (s : S') :
    moduleFunctorLinearHomEquiv F (F.map (moduleHomComp p q) x) s =
      F.map q (moduleFunctorLinearHomEquiv F x (p s)) := by
  have h : moduleHomComp p q ≫ moduleHomEval s = moduleHomEval (p s) ≫ q := by
    apply ModuleCat.hom_ext
    rfl
  have hf := congrArg F.map h
  simp only [F.map_comp] at hf
  rw [moduleFunctorLinearHomEquiv_apply, moduleFunctorLinearHomEquiv_apply]
  exact congrArg (fun f : F.obj (ModuleCat.of R (S →ₗ[R] M)) ⟶ F.obj N ↦ f.hom x) hf

end QtSelection.Geometry.Character
