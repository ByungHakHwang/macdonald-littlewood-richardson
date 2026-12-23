import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Bounded-below acyclic complexes of flasque sheaves

The cycles of a bounded-below acyclic complex of flasque sheaves are
flasque. Its complex of sections on every open is therefore acyclic.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open HomologicalComplex

namespace QtSelection.Geometry.Cohomology

universe u

variable {X : TopCat.{u}}

namespace FlasqueComplex


private abbrev AbSheaves (Z : TopCat.{u}) := TopCat.Sheaf AddCommGrpCat.{u} Z

local notation "A" => AbSheaves X

private abbrev E (U : Opens X) : A ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)

private instance section_preserves_finite_limits (U : Opens X) : PreservesFiniteLimits (E U) := by
  change PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U))
  infer_instance

private instance section_additive (U : Opens X) : (E U).Additive :=
  Functor.additive_of_preserves_binary_products _

private instance section_preserves_binary_biproducts (U : Opens X) :
    PreservesBinaryBiproducts (E U) :=
  preservesBinaryBiproducts_of_preservesBiproducts (E U)

private theorem next_eq (i : ℤ) : (ComplexShape.up ℤ).next i = i + 1 :=
  (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)

private theorem prev_eq (i : ℤ) : (ComplexShape.up ℤ).prev i = i - 1 :=
  (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (i - 1) i from by
    change i - 1 + 1 = i
    omega)

private theorem cycles_toCycles_zero (K : CochainComplex A ℤ) (j : ℤ) :
    K.iCycles j ≫ K.toCycles j (j + 1) = 0 := by
  rw [← cancel_mono (K.iCycles (j + 1)), Category.assoc, K.toCycles_i, zero_comp]
  exact K.iCycles_d j (j + 1)

private def cycleSequence (K : CochainComplex A ℤ) (j : ℤ) : ShortComplex A :=
  ShortComplex.mk (K.iCycles j) (K.toCycles j (j + 1)) (cycles_toCycles_zero K j)

private theorem cycleSequence_shortExact (K : CochainComplex A ℤ) (hK : K.Acyclic) (j : ℤ) :
    (cycleSequence K j).ShortExact := by
  let S := cycleSequence K j
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := by
    change IsLimit (KernelFork.ofι (K.iCycles j) (cycles_toCycles_zero K j))
    exact isKernelOfComp (K.iCycles (j + 1)) (K.d j (j + 1))
      (K.cyclesIsKernel j (j + 1) (next_eq _)) _ (K.toCycles_i j (j + 1))
  have hep : Epi S.g := by
    have hex := (K.exactAt_iff (i := j + 1)).mp (hK (j + 1))
    have he := hex.epi_toCycles
    change Epi (K.toCycles ((ComplexShape.up ℤ).prev (j + 1)) (j + 1)) at he
    have hp : (ComplexShape.up ℤ).prev (j + 1) = j := (prev_eq _).trans (by omega)
    rw [hp] at he
    exact he
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hker)
    (inferInstanceAs (Mono (K.iCycles j))) hep

private theorem isFlasque_of_isZero (M : A) (h : IsZero M) : M.IsFlasque where
  epi {_ W} i := ((E W.unop).map_isZero h).epi (M.obj.map i)

/-- The cycles are flasque, by dimension shifting starting below the
lowest possible nonzero term. -/
theorem isFlasque_cycles_of_acyclic (K : CochainComplex A ℤ)
    (hK : K.Acyclic) (m : ℤ) [K.IsStrictlyGE m]
    (hF : ∀ j, (K.X j).IsFlasque) (j : ℤ) : (K.cycles j).IsFlasque := by
  have hlow (i : ℤ) (hi : i < m) : (K.cycles i).IsFlasque := by
    apply isFlasque_of_isZero
    have hz := K.isZero_of_isStrictlyGE m i hi
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (K.iCycles i)).mp
    rw [Category.id_comp, zero_comp]
    exact hz.eq_of_tgt _ _
  have hsucc (i : ℤ) (h : (K.cycles i).IsFlasque) : (K.cycles (i + 1)).IsFlasque := by
    let S := cycleSequence K i
    let : S.X₁.IsFlasque := h
    let : S.X₂.IsFlasque := hF i
    exact TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ (cycleSequence_shortExact K hK i)
  by_cases hi : j < m
  · exact hlow j hi
  · obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - m by omega)
    have heq : j = (m - 1) + (q + 1 : ℕ) := by
      push_cast
      omega
    rw [heq]
    generalize (q + 1) = n
    induction n with
    | zero => exact hlow _ (by omega)
    | succ n ih =>
      have hstep : (m - 1) + (n + 1 : ℕ) = (m - 1 + (n : ℤ)) + 1 := by push_cast; ring
      simpa only [Nat.succ_eq_add_one, hstep] using hsucc _ ih

/-- Sections of a bounded-below acyclic complex of flasque sheaves form an
acyclic complex on every open. -/
theorem acyclic_sections (K : CochainComplex A ℤ) (hK : K.Acyclic) (m : ℤ)
    [K.IsStrictlyGE m] (hF : ∀ j, (K.X j).IsFlasque) (U : Opens X) :
    (((E U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  let S := fun i : ℤ ↦ cycleSequence K i
  have hE (i : ℤ) : ((S i).map (E U)).Exact :=
    ((S i).map (E U)).exact_of_f_is_kernel (KernelFork.mapIsLimit _
      (cycleSequence_shortExact K hK i).fIsKernel (E U))
  have hSurj (i : ℤ) : Function.Surjective ((E U).map (K.toCycles i (i + 1))) := by
    let : (S i).X₁.IsFlasque := isFlasque_cycles_of_acyclic K hK m hF i
    exact (AddCommGrpCat.epi_iff_surjective _).mp
      (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) (cycleSequence_shortExact K hK i))
  have hInj (i : ℤ) : Function.Injective ((E U).map (K.iCycles i)) :=
    (AddCommGrpCat.mono_iff_injective _).mp (inferInstanceAs (Mono ((E U).map (K.iCycles i))))
  intro i
  let M := ((E U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  apply (M.exactAt_iff' (i - 1) i (i + 1) (prev_eq _) (next_eq _)).mpr
  apply (ShortComplex.ab_exact_iff _).mpr
  intro s hs
  change ((E U).map (K.d i (i + 1))) s = 0 at hs
  have hz : ((E U).map (K.toCycles i (i + 1))) s = 0 := by
    apply hInj (i + 1)
    rw [map_zero, ← ConcreteCategory.comp_apply, ← (E U).map_comp, K.toCycles_i, hs]
  obtain ⟨z, hz'⟩ := ((S i).map (E U)).ab_exact_iff.mp (hE i) s hz
  have hPrev : ∀ j : ℤ, j = i - 1 + 1 →
      Function.Surjective ((E U).map (K.toCycles (i - 1) j)) := by
    intro j h
    subst j
    exact hSurj (i - 1)
  obtain ⟨a, ha⟩ := hPrev i (by omega) z
  refine ⟨a, ?_⟩
  change ((E U).map (K.d (i - 1) i)) a = s
  rw [← K.toCycles_i, Functor.map_comp, ConcreteCategory.comp_apply, ha]
  exact hz'


/-- An isomorphic abelian sheaf is again flasque. -/
theorem isFlasque_of_iso {M N : A} (e : M ≅ N) (hM : M.IsFlasque) :
    N.IsFlasque where
  epi {P Q} i := by
    let eQ := (E Q.unop).mapIso e
    let eP := (E P.unop).mapIso e
    have h : eP.hom ≫ N.obj.map i = M.obj.map i ≫ eQ.hom := e.hom.hom.naturality i |>.symm
    have := hM.epi i
    have : Epi (eP.hom ≫ N.obj.map i) := h ▸ (inferInstance : Epi (M.obj.map i ≫ eQ.hom))
    exact epi_of_epi eP.hom (N.obj.map i)

/-- The biproduct of two flasque abelian sheaves is flasque. -/
theorem isFlasque_biprod (M N : A) (hM : M.IsFlasque) (hN : N.IsFlasque) :
    (M ⊞ N).IsFlasque where
  epi {P Q} i := by
    let eP := (E P.unop).mapBiprod M N
    let eQ := (E Q.unop).mapBiprod M N
    let r₀ : (E P.unop).obj (M ⊞ N) ⟶ (E Q.unop).obj (M ⊞ N) := (M ⊞ N).obj.map i
    let r₁ : (E P.unop).obj M ⟶ (E Q.unop).obj M := M.obj.map i
    let r₂ : (E P.unop).obj N ⟶ (E Q.unop).obj N := N.obj.map i
    have h : r₀ ≫ eQ.hom = eP.hom ≫ biprod.map r₁ r₂ := by
      apply biprod.hom_ext
      · rw [Category.assoc, Category.assoc, biprod.map_fst, ← Category.assoc eP.hom,
          Functor.mapBiprod_hom, Functor.mapBiprod_hom, biprod.lift_fst, biprod.lift_fst]
        exact ((biprod.fst : M ⊞ N ⟶ M).hom.naturality i)
      · rw [Category.assoc, Category.assoc, biprod.map_snd, ← Category.assoc eP.hom,
          Functor.mapBiprod_hom, Functor.mapBiprod_hom, biprod.lift_snd, biprod.lift_snd]
        exact ((biprod.snd : M ⊞ N ⟶ N).hom.naturality i)
    have : Epi r₁ := hM.epi i
    have : Epi r₂ := hN.epi i
    have : Epi (r₀ ≫ eQ.hom) := h ▸ (inferInstance : Epi (eP.hom ≫ biprod.map r₁ r₂))
    have hh : Epi ((r₀ ≫ eQ.hom) ≫ eQ.inv) := inferInstance
    change Epi r₀
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hh

end FlasqueComplex

end QtSelection.Geometry.Cohomology
