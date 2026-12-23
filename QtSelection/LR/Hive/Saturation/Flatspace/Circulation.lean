import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Abel

/-!
# A circulation from an oriented graph cycle

Count a traversal positively in its own direction and negatively in the
reverse direction. The sum of the outgoing values at a vertex is the net
endpoint contribution of the walk, so it vanishes on a cycle.
-/

namespace QtSelection.LR.Hive.Saturation

open SimpleGraph

variable {V A : Type*} [DecidableEq V] [AddCommGroup A] {G : SimpleGraph V}

private def edgeFlow (c : A) (u v a b : V) : A :=
  (if a = u ∧ b = v then c else 0) - (if a = v ∧ b = u then c else 0)

/-- The signed sum of the traversals of an ordered pair in a graph walk.
Each traversal carries the same value `c`. -/
def walkFlow (c : A) : {u v : V} → G.Walk u v → V → V → A
  | _, _, .nil, _, _ => 0
  | _, _, .cons' u v _ _ p, a, b => edgeFlow c u v a b + walkFlow c p a b

theorem walkFlow_reverse_pair (c : A) {u v : V} (p : G.Walk u v) (a b : V) :
    walkFlow c p b a = -walkFlow c p a b := by
  induction p with
  | nil => simp [walkFlow]
  | @cons u v w huv p ih =>
      simp only [walkFlow, ih, neg_add_rev]
      have he : edgeFlow c u v b a = -edgeFlow c u v a b := by
        simp [edgeFlow, and_comm, neg_sub]
      rw [he, add_comm]

theorem walkFlow_eq_zero_of_not_mem_edges (c : A) {u v a b : V} (p : G.Walk u v)
    (h : s(a, b) ∉ p.edges) : walkFlow c p a b = 0 := by
  induction p with
  | nil => rfl
  | @cons u v w huv p ih =>
      have htail : s(a, b) ∉ p.edges := fun hm ↦ h (by simp [Walk.edges_cons, hm])
      have hForward : ¬(a = u ∧ b = v) := by
        rintro ⟨rfl, rfl⟩
        exact h (by simp)
      have hBackward : ¬(a = v ∧ b = u) := by
        rintro ⟨rfl, rfl⟩
        exact h (by rw [Sym2.eq_swap]; simp)
      simp [walkFlow, edgeFlow, hForward, hBackward, ih htail]

theorem walkFlow_eq_zero_of_not_adj (c : A) {u v a b : V} (p : G.Walk u v)
    (h : ¬ G.Adj a b) : walkFlow c p a b = 0 :=
  walkFlow_eq_zero_of_not_mem_edges c p fun he ↦
    h (G.mem_edgeSet.mp (p.edges_subset_edgeSet he))

private theorem sum_edgeFlow [Fintype V] (c : A) (u v a : V) :
    (∑ b : V, edgeFlow c u v a b) = (if a = u then c else 0) - (if a = v then c else 0) := by
  have h (x y : V) : (∑ b : V, if a = x ∧ b = y then c else 0) = (if a = x then c else 0) := by
    by_cases hx : a = x <;> simp [hx]
  unfold edgeFlow
  rw [Finset.sum_sub_distrib, h u v, h v u]

/-- The divergence of the walk is concentrated at its endpoints. -/
theorem sum_walkFlow [Fintype V] (c : A) {u v : V} (p : G.Walk u v) (a : V) :
    (∑ b : V, walkFlow c p a b) = (if a = u then c else 0) - (if a = v then c else 0) := by
  induction p with
  | nil => simp [walkFlow]
  | @cons u v w huv p ih =>
      simp only [walkFlow, Finset.sum_add_distrib, sum_edgeFlow, ih]
      abel

theorem sum_neighbor_walkFlow [Fintype V] [DecidableRel G.Adj] (c : A)
    {u v : V} (p : G.Walk u v) (a : V) :
    (∑ b ∈ G.neighborFinset a, walkFlow c p a b) =
      (if a = u then c else 0) - (if a = v then c else 0) := by
  calc
    _ = ∑ b : V, walkFlow c p a b := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      exact walkFlow_eq_zero_of_not_adj c p fun hadj ↦ hb ((G.mem_neighborFinset a b).mpr hadj)
    _ = _ := sum_walkFlow c p a

/-- An actual cycle traverses its first edge once and never uses it again. -/
theorem exists_adj_walkFlow_eq_of_isCycle (c : A) {u : V} {p : G.Walk u u} (h : p.IsCycle) :
    ∃ a b, G.Adj a b ∧ walkFlow c p a b = c := by
  cases p with
  | nil => exact (Walk.not_isCycle_nil h).elim
  | @cons u v w huv p =>
      have htail := (Walk.cons_isCycle_iff p huv).mp h |>.2
      have ht := walkFlow_eq_zero_of_not_mem_edges c p htail
      refine ⟨u, v, huv, ?_⟩
      simp [walkFlow, edgeFlow, huv.ne, huv.ne.symm, ht]

/-- A cycle in a finite graph gives a nonzero antisymmetric circulation
supported on its edges, with zero sum at every vertex. -/
theorem exists_circulation_of_not_isAcyclic [Fintype V] [DecidableRel G.Adj]
    (hG : ¬ G.IsAcyclic) {c : A} (hc : c ≠ 0) :
    ∃ F : V → V → A,
      (∀ a b, F b a = -F a b) ∧ (∀ a b, ¬ G.Adj a b → F a b = 0) ∧
      (∀ a, ∑ b ∈ G.neighborFinset a, F a b = 0) ∧
      ∃ a b, G.Adj a b ∧ F a b ≠ 0 := by
  classical
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hG
  obtain ⟨u, p, hp⟩ := hG
  obtain ⟨a, b, hab, hF⟩ := exists_adj_walkFlow_eq_of_isCycle c hp
  refine ⟨walkFlow c p, walkFlow_reverse_pair c p, fun _ _ ↦ walkFlow_eq_zero_of_not_adj c p,
    fun a ↦ ?_, a, b, hab, hF.symm ▸ hc⟩
  rw [sum_neighbor_walkFlow, sub_self]

end QtSelection.LR.Hive.Saturation
