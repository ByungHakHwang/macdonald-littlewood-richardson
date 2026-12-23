import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Simple constituents of sums of isotypic modules

Tensoring a simple module with a vector space on which the larger
algebra acts trivially on that factor gives copies of the same simple
module. Every simple submodule of a sum of semisimple isotypic pieces
has the type of one of the pieces.
-/

noncomputable section

open scoped TensorProduct

namespace QtSelection.LR.Horn

variable {A V ι : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- A simple submodule contained in a sum of semisimple isotypic pieces
is isomorphic to the type of one of those pieces. -/
theorem exists_simple_equiv_of_le_iSup_isotypic (S : ι → Submodule A V) (T : ι → Type*)
    [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)] (hSemisimple : ∀ i, IsSemisimpleModule A (S i))
    (hIso : ∀ i, IsIsotypicOfType A (S i) (T i)) (N : Submodule A V) [IsSimpleModule A N]
    (hN : N ≤ ⨆ i, S i) : ∃ i, Nonempty (N ≃ₗ[A] T i) := by
  let s := Set.range S
  let (m : s) : IsSemisimpleModule A m.val := by
    obtain ⟨i,hi⟩ := m.property
    exact hi ▸ hSemisimple i
  have hle : N ≤ sSup s := by simpa only [s, sSup_range] using hN
  obtain ⟨_,⟨i,rfl⟩,P,hP,⟨e⟩⟩ := N.le_linearEquiv_of_le_sSup s hle
  have : IsSimpleModule A P := IsSimpleModule.congr e.symm
  obtain ⟨e'⟩ := (isIsotypicOfType_submodule_iff.mp (hIso i)) P hP
  exact ⟨i,⟨e.trans e'⟩⟩

private theorem le_isotypicComponent_of_semisimple_isotypic {T : Type*} [AddCommGroup T] [Module A T]
    (S : Submodule A V) [IsSemisimpleModule A S] (hS : IsIsotypicOfType A S T) :
    S ≤ isotypicComponent A V T := by
  have hTop : (⨆ P : {P : Submodule A S // IsSimpleModule A P}, P.val) = ⊤ := by
    exact (sSup_eq_iSup' {P : Submodule A S | IsSimpleModule A P}).symm.trans
      (IsSemisimpleModule.sSup_simples_eq_top A S)
  calc
    S = Submodule.map S.subtype ⊤ := by simp
    _ = ⨆ P : {P : Submodule A S // IsSimpleModule A P}, P.val.map S.subtype := by
      rw [← Submodule.map_iSup, hTop]
    _ ≤ _ := iSup_le fun P ↦ by
      have : IsSimpleModule A P.val := P.property
      obtain ⟨e⟩ := hS P.val
      exact le_sSup ⟨(P.val.equivMapOfInjective S.subtype S.subtype_injective).symm.trans e⟩

/-- Semisimple isotypic pieces with pairwise nonisomorphic simple
types are independent in the ambient module. -/
theorem iSupIndep_of_pairwise_nonisomorphic_isotypic (S : ι → Submodule A V) (T : ι → Type*)
    [∀ i, AddCommGroup (T i)] [∀ i, Module A (T i)] (hSemisimple : ∀ i, IsSemisimpleModule A (S i))
    (hIso : ∀ i, IsIsotypicOfType A (S i) (T i))
    (hSep : Pairwise fun i j ↦ ¬Nonempty (T i ≃ₗ[A] T j)) : iSupIndep S := by
  classical
  rw [← iSupIndep_ne_bot]
  let I := {i : ι // S i ≠ ⊥}
  have hExists (i : I) : ∃ P : Submodule A V, P ≤ S i ∧ IsSimpleModule A P := by
    have : IsSemisimpleModule A (S i) := hSemisimple i
    exact (IsSemisimpleModule.eq_bot_or_exists_simple_le (S i)).resolve_left i.property
  choose P hP hSimple using hExists
  have hType (i : I) : Nonempty (P i ≃ₗ[A] T i) := by
    have : IsSimpleModule A (P i) := hSimple i
    exact (isIsotypicOfType_submodule_iff.mp (hIso i)) (P i) (hP i)
  let C (i : I) : isotypicComponents A V := ⟨isotypicComponent A V (P i), ⟨P i,hSimple i,rfl⟩⟩
  have hC : Function.Injective C := by
    intro i j he
    by_contra hn
    have : IsSimpleModule A (P i) := hSimple i
    have : IsSimpleModule A (P j) := hSimple j
    have he' : isotypicComponent A V (P i) = isotypicComponent A V (P j) := congrArg Subtype.val he
    have hle : P i ≤ isotypicComponent A V (P j) := he' ▸ (P i).le_isotypicComponent
    obtain ⟨e⟩ := (isIsotypicOfType_submodule_iff.mp (IsIsotypicOfType.isotypicComponent A V (P j))) (P i) hle
    exact hSep (Subtype.val_injective.ne hn) ⟨(hType i).some.symm.trans (e.trans (hType j).some)⟩
  have hInd := (sSupIndep_iff _).mp (sSupIndep_isotypicComponents A V)
  refine (hInd.comp hC).mono fun i ↦ ?_
  have : IsSemisimpleModule A (S i) := hSemisimple i
  exact le_isotypicComponent_of_semisimple_isotypic (S i) ((hIso i).of_linearEquiv_type (hType i).some.symm)

private theorem isIsotypicOfType_finsupp [IsSimpleModule A V] : IsIsotypicOfType A (ι →₀ V) V := by
  intro S hs
  have := IsSimpleModule.nontrivial A S
  obtain ⟨x,hx⟩ := exists_ne (0 : S)
  have hf : (x.val : ι →₀ V) ≠ 0 := fun he ↦ hx (Subtype.ext he)
  have hi : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    apply hf
    ext i
    exact h i
  obtain ⟨i,hi⟩ := hi
  let f : S →ₗ[A] V := (Finsupp.lapply i).comp S.subtype
  have hf₀ : f ≠ 0 := fun he ↦ hi (LinearMap.congr_fun he x)
  exact ⟨LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero hf₀)⟩

section Tensor

variable {K W : Type*} [Field K] [Algebra K A] [Module K V] [IsScalarTower K A V]
  [AddCommGroup W] [Module K W]

/-- With the larger algebra acting on the left factor only, a tensor
with a simple left factor is a semisimple module of that type. -/
theorem semisimple_isotypic_tensorProduct_trivialRight [IsSimpleModule A V] :
    IsSemisimpleModule A (V ⊗[K] W) ∧ IsIsotypicOfType A (V ⊗[K] W) V := by
  classical
  let b := Module.Free.chooseBasis K W
  let I := Module.Free.ChooseBasisIndex K W
  let e : (V ⊗[K] W) ≃ₗ[A] I →₀ V :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A V) b.repr).trans
      (TensorProduct.finsuppScalarRight K A V I)
  have : IsSemisimpleModule A (I →₀ V) := IsSemisimpleModule.congr (finsuppLequivDFinsupp A)
  exact ⟨IsSemisimpleModule.congr e, e.isIsotypicOfType_iff.mpr isIsotypicOfType_finsupp⟩

end Tensor

end QtSelection.LR.Horn
