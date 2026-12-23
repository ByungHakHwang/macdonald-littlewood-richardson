import QtSelection.Geometry.Polygraph.Finite

/-!
# Changing the type of the additional labels of a polygraph

A map of added labels acts by renaming their pairs of coordinate variables.
The action descends to the quotient by the common kernel of the sections.
-/

noncomputable section

open MvPolynomial

namespace QtSelection.Geometry.Polygraph

variable (R : Type*) [CommRing R] (ι : Type*) {κ κ' κ'' : Type*}

/-- Move each additional point's two variables together and preserve the original variables. -/
def addedRelabelVariable (g : κ → κ') : ((ι × Bool) ⊕ (κ × Bool)) → ((ι × Bool) ⊕ (κ' × Bool))
  | .inl v => .inl v
  | .inr (j, b) => .inr (g j, b)

theorem sectionEval_rename_addedRelabelVariable (f : κ' → ι) (g : κ → κ') :
    (sectionEval R ι κ' f).comp (rename (addedRelabelVariable ι g)) =
      sectionEval R ι κ (f ∘ g) := by
  apply MvPolynomial.algHom_ext
  rintro (v | ⟨j, b⟩) <;> simp [addedRelabelVariable]

/-- The map of actual polygraph rings from a map of additional labels. -/
def addedRelabelHom (g : κ → κ') : CoordinateRing R ι κ →ₐ[R] CoordinateRing R ι κ' :=
  Ideal.Quotient.liftₐ (relations R ι κ)
    ((Ideal.Quotient.mkₐ R (relations R ι κ')).comp (rename (addedRelabelVariable ι g)))
    fun p hp ↦ by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_iInf.mpr
      intro f
      change sectionEval R ι κ' f (rename (addedRelabelVariable ι g) p) = 0
      rw [show sectionEval R ι κ' f (rename (addedRelabelVariable ι g) p) =
        sectionEval R ι κ (f ∘ g) p from
        DFunLike.congr_fun (sectionEval_rename_addedRelabelVariable R ι f g) p]
      exact Ideal.mem_iInf.mp hp (f ∘ g)

@[simp]
theorem addedRelabelHom_mk (g : κ → κ') (p : AmbientRing R ι κ) :
    addedRelabelHom R ι g (Ideal.Quotient.mk (relations R ι κ) p) =
      Ideal.Quotient.mk (relations R ι κ') (rename (addedRelabelVariable ι g) p) := rfl

@[simp]
theorem restrict_addedRelabelHom (f : κ' → ι) (g : κ → κ') (a : CoordinateRing R ι κ) :
    restrict R ι κ' f (addedRelabelHom R ι g a) = restrict R ι κ (f ∘ g) a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [addedRelabelHom_mk, restrict_mk, restrict_mk]
  exact DFunLike.congr_fun (sectionEval_rename_addedRelabelVariable R ι f g) p

@[simp]
theorem addedRelabelHom_id : addedRelabelHom R ι (id : κ → κ) = AlgHom.id R (CoordinateRing R ι κ) := by
  apply AlgHom.ext
  intro a
  apply toSections_injective R ι κ
  funext f
  change restrict R ι κ f (addedRelabelHom R ι (id : κ → κ) a) = restrict R ι κ f a
  rw [restrict_addedRelabelHom, Function.comp_id]

theorem addedRelabelHom_comp (g : κ' → κ'') (h : κ → κ') :
    (addedRelabelHom R ι g).comp (addedRelabelHom R ι h) = addedRelabelHom R ι (g ∘ h) := by
  apply AlgHom.ext
  intro a
  apply toSections_injective R ι κ''
  funext f
  change restrict R ι κ'' f (addedRelabelHom R ι g (addedRelabelHom R ι h a)) =
    restrict R ι κ'' f (addedRelabelHom R ι (g ∘ h) a)
  rw [restrict_addedRelabelHom, restrict_addedRelabelHom, restrict_addedRelabelHom]
  rfl

/-- Bijections of additional labels give isomorphisms of the actual coordinate rings. -/
def addedRelabelEquiv (e : κ ≃ κ') : CoordinateRing R ι κ ≃ₐ[R] CoordinateRing R ι κ' :=
  AlgEquiv.ofAlgHom (addedRelabelHom R ι e) (addedRelabelHom R ι e.symm)
    (by rw [addedRelabelHom_comp, show (e : κ → κ') ∘ e.symm = id from funext e.apply_symm_apply,
      addedRelabelHom_id])
    (by rw [addedRelabelHom_comp, show (e.symm : κ' → κ) ∘ e = id from funext e.symm_apply_apply,
      addedRelabelHom_id])

@[simp]
theorem addedRelabelEquiv_mk_X_original (e : κ ≃ κ') (v : ι × Bool) :
    addedRelabelEquiv R ι e (Ideal.Quotient.mk (relations R ι κ) (X (.inl v))) =
      Ideal.Quotient.mk (relations R ι κ') (X (.inl v)) := by
  change addedRelabelHom R ι e (Ideal.Quotient.mk _ (X (.inl v))) = _
  rw [addedRelabelHom_mk, rename_X]
  rfl

@[simp]
theorem addedRelabelEquiv_mk_X_additional (e : κ ≃ κ') (j : κ) (b : Bool) :
    addedRelabelEquiv R ι e (Ideal.Quotient.mk (relations R ι κ) (X (.inr (j, b)))) =
      Ideal.Quotient.mk (relations R ι κ') (X (.inr (e j, b))) := by
  change addedRelabelHom R ι e (Ideal.Quotient.mk _ (X (.inr (j, b)))) = _
  rw [addedRelabelHom_mk, rename_X]
  rfl

@[simp]
theorem restrict_addedRelabelEquiv (f : κ' → ι) (e : κ ≃ κ') (a : CoordinateRing R ι κ) :
    restrict R ι κ' f (addedRelabelEquiv R ι e a) = restrict R ι κ (f ∘ e) a :=
  restrict_addedRelabelHom R ι f e a

@[simp]
theorem addedRelabelEquiv_originalCoordinates (e : κ ≃ κ') (p : OrderedRing R ι) :
    addedRelabelEquiv R ι e (originalCoordinates R ι κ p) = originalCoordinates R ι κ' p := by
  apply toSections_injective R ι κ'
  funext f
  change restrict R ι κ' f (addedRelabelEquiv R ι e (originalCoordinates R ι κ p)) =
    restrict R ι κ' f (originalCoordinates R ι κ' p)
  rw [restrict_addedRelabelEquiv]
  exact (DFunLike.congr_fun (restrict_originalCoordinates R ι κ (f ∘ e)) p).trans
    (DFunLike.congr_fun (restrict_originalCoordinates R ι κ' f) p).symm

@[simp]
theorem addedRelabelEquiv_additionalCoordinate (e : κ ≃ κ') (j : κ) (b : Bool) :
    addedRelabelEquiv R ι e (additionalCoordinate R ι κ (j, b)) =
      additionalCoordinate R ι κ' (e j, b) :=
  addedRelabelEquiv_mk_X_additional R ι e j b

@[simp]
theorem addedRelabelEquiv_symm (e : κ ≃ κ') :
    (addedRelabelEquiv R ι e).symm = addedRelabelEquiv R ι e.symm := by
  apply AlgEquiv.ext
  intro a
  rfl

/-- Split the labels into those before, equal to, and after one designated label. -/
def splitFinAt {l : ℕ} (k : ℕ) (hk : k < l) :
    Fin l ≃ {j : Fin l // j.val < k} ⊕ (Unit ⊕ {j : Fin l // k < j.val}) where
  toFun j := if hlt : j.val < k then .inl ⟨j, hlt⟩ else
    if heq : j.val = k then .inr (.inl ()) else
      .inr (.inr ⟨j, Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm heq)⟩)
  invFun := Sum.elim Subtype.val (Sum.elim (fun _ ↦ ⟨k, hk⟩) Subtype.val)
  left_inv j := by
    dsimp only
    split
    · rfl
    · split
      · rename_i heq
        exact Fin.ext heq.symm
      · rfl
  right_inv s := by
    rcases s with j | s
    · simp [j.property]
    · rcases s with ⟨⟩ | j
      · simp
      · have hlt : ¬ j.val.val < k := not_lt_of_ge j.property.le
        have heq : j.val.val ≠ k := ne_of_gt j.property
        simp [hlt, heq]

@[simp]
theorem splitFinAt_lt {l k : ℕ} (hk : k < l) (j : Fin l) (hj : j.val < k) :
    splitFinAt k hk j = .inl ⟨j, hj⟩ := by
  simp [splitFinAt, hj]

@[simp]
theorem splitFinAt_at {l k : ℕ} (hk : k < l) :
    splitFinAt k hk ⟨k, hk⟩ = .inr (.inl ()) := by
  simp [splitFinAt]

@[simp]
theorem splitFinAt_gt {l k : ℕ} (hk : k < l) (j : Fin l) (hj : k < j.val) :
    splitFinAt k hk j = .inr (.inr ⟨j, hj⟩) := by
  simp [splitFinAt, not_lt_of_ge hj.le, ne_of_gt hj]

@[simp]
theorem splitFinAt_symm_lt {l k : ℕ} (hk : k < l) (j : {j : Fin l // j.val < k}) :
    (splitFinAt k hk).symm (.inl j) = j.val := rfl

@[simp]
theorem splitFinAt_symm_at {l k : ℕ} (hk : k < l) :
    (splitFinAt k hk).symm (.inr (.inl ())) = ⟨k, hk⟩ := rfl

@[simp]
theorem splitFinAt_symm_gt {l k : ℕ} (hk : k < l) (j : {j : Fin l // k < j.val}) :
    (splitFinAt k hk).symm (.inr (.inr j)) = j.val := rfl

end QtSelection.Geometry.Polygraph
