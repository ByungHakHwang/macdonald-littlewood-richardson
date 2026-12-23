import QtSelection.Geometry.Character.EulerPoincare

/-!
# Composition of linear chain actions

The endomorphisms commuting with a chain differential form a monoid.
Taking the induced endomorphism of each homology group is multiplicative.
-/

noncomputable section

namespace QtSelection.Geometry.Character.LinearChain.Action

variable {K : Type*} [Field K] {V : ℕ → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {C : LinearChain K V}

/-- Two chain actions agree when their maps on terms agree. -/
@[ext]
theorem ext_term {F G : C.Action} (h : ∀ i, F.term i = G.term i) : F = G := by
  cases F with
  | mk f hf =>
    cases G with
    | mk g hg =>
      obtain rfl : f = g := funext h
      rfl

/-- The identity on every chain term. -/
def id (C : LinearChain K V) : C.Action where
  term _ := LinearMap.id
  commute _ _ := rfl

/-- Compose compatible endomorphisms term by term. -/
def comp (F G : C.Action) : C.Action where
  term i := (F.term i).comp (G.term i)
  commute i x := by
    change C.differential i (F.term (i + 1) (G.term (i + 1) x)) =
      F.term i (G.term i (C.differential i x))
    rw [F.commute, G.commute]

@[simp]
theorem id_term (C : LinearChain K V) (i : ℕ) : (id C).term i = LinearMap.id := rfl

@[simp]
theorem comp_term (F G : C.Action) (i : ℕ) :
    (F.comp G).term i = (F.term i).comp (G.term i) := rfl

instance : Monoid C.Action where
  one := id C
  mul := comp
  one_mul F := ext_term fun i ↦ LinearMap.id_comp (F.term i)
  mul_one F := ext_term fun i ↦ LinearMap.comp_id (F.term i)
  mul_assoc F G H := ext_term fun i ↦ LinearMap.comp_assoc (H.term i) (G.term i) (F.term i)

@[simp]
theorem one_term (i : ℕ) : (1 : C.Action).term i = LinearMap.id := rfl

@[simp]
theorem mul_term (F G : C.Action) (i : ℕ) :
    (F * G).term i = (F.term i).comp (G.term i) := rfl

@[simp]
theorem onCycles_id (C : LinearChain K V) (i : ℕ) :
    (id C).onCycles i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

@[simp]
theorem onCycles_comp (F G : C.Action) (i : ℕ) :
    (F.comp G).onCycles i = (F.onCycles i).comp (G.onCycles i) := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

@[simp]
theorem onHomology_mk (F : C.Action) (i : ℕ) (x : C.cycles i) :
    F.onHomology i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F.onCycles i x) :=
  rfl

@[simp]
theorem onHomology_id (C : LinearChain K V) (i : ℕ) :
    (id C).onHomology i = LinearMap.id := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x fun z ↦ ?_
  simp only [onHomology_mk, onCycles_id, LinearMap.id_apply]

@[simp]
theorem onHomology_comp (F G : C.Action) (i : ℕ) :
    (F.comp G).onHomology i = (F.onHomology i).comp (G.onHomology i) := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x fun z ↦ ?_
  simp only [onHomology_mk, onCycles_comp, LinearMap.comp_apply]

/-- The endomorphism of homology varies multiplicatively with the chain action. -/
def onHomologyMonoidHom (C : LinearChain K V) (i : ℕ) :
    C.Action →* Module.End K (C.homology i) where
  toFun F := F.onHomology i
  map_one' := onHomology_id C i
  map_mul' F G := onHomology_comp F G i

@[simp]
theorem onHomologyMonoidHom_apply (F : C.Action) (i : ℕ) :
    onHomologyMonoidHom C i F = F.onHomology i :=
  rfl

@[simp]
theorem onHomology_one (i : ℕ) :
    (1 : C.Action).onHomology i = 1 :=
  (onHomologyMonoidHom C i).map_one

@[simp]
theorem onHomology_mul (F G : C.Action) (i : ℕ) :
    (F * G).onHomology i = F.onHomology i * G.onHomology i :=
  (onHomologyMonoidHom C i).map_mul F G

end QtSelection.Geometry.Character.LinearChain.Action
