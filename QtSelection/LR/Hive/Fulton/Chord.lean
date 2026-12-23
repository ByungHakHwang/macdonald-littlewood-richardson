import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Splitting a simple directed cycle at a chord

An unused chord joining two vertices of a simple cycle gives two shorter
simple cycles. Each keeps one directed arc of the original cycle and uses
the chord in the opposite direction to the other cycle.
-/

namespace QtSelection.LR.Hive.Fulton

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u x y : V}

private theorem length_gt_two_of_unique_middle {m : V} (p : G.Walk x y) (hxy : x ≠ y)
    (hNotAdj : ¬ G.Adj x y) (hUnique : ∀ z, G.Adj x z → G.Adj z y → z = m)
    (hAbsent : m ∉ p.support) : 2 < p.length := by
  by_contra! hShort
  cases p with
  | nil => exact hxy rfl
  | @cons x z _ hxz q =>
    have hQ : q.length ≤ 1 := by rw [Walk.length_cons] at hShort; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hQ with h | h
    · have he : z = y := (Walk.length_eq_zero_iff.mp h).eq
      exact hNotAdj (he ▸ hxz)
    · have hzy : G.Adj z y := Walk.adj_of_length_eq_one h
      apply hAbsent
      rw [← hUnique z hxz hzy, Walk.support_cons]
      exact List.mem_cons_of_mem _ q.start_mem_support

private theorem cycle_prepend_unused_middle {m : V} (p : G.Walk x y) (hp : p.IsPath) (hxy : x ≠ y)
    (hxm : G.Adj x m) (hmy : G.Adj m y) (hAbsent : m ∉ p.support) :
    ((p.cons hxm.symm).cons hmy.symm).IsCycle := by
  apply (Walk.cons_isCycle_iff _ _).mpr
  refine ⟨hp.cons hAbsent, ?_⟩
  intro hEdge
  rw [Walk.edges_cons, List.mem_cons] at hEdge
  rcases hEdge with hNew | hOld
  · rcases Sym2.eq_iff.mp hNew with ⟨he, _⟩ | ⟨he, _⟩
    · exact hmy.ne.symm he
    · exact hxy he.symm
  · exact hAbsent (p.snd_mem_support_of_mem_edges hOld)

/-- The subdivided form of a chord split. If the only possible length-two
connection between the endpoints passes through an unused middle vertex,
adjoining that two-edge chord produces two strictly shorter simple cycles.
The two retained arcs partition the original directed trace. -/
theorem split_cycle_at_unused_middle [DecidableEq V] (c : G.Walk u u) (hc : c.IsCycle)
    {m : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y) (hNotAdj : ¬ G.Adj x y)
    (hxm : G.Adj x m) (hmy : G.Adj m y) (hUnique : ∀ z, G.Adj x z → G.Adj z y → z = m)
    (hAbsent : m ∉ c.support) :
    ∃ p : G.Walk x y, ∃ q : G.Walk y x,
      ((p.cons hxm.symm).cons hmy.symm).IsCycle ∧ ((q.cons hmy).cons hxm).IsCycle ∧
      ((p.cons hxm.symm).cons hmy.symm).length < c.length ∧ ((q.cons hmy).cons hxm).length < c.length ∧
      (p.append q).darts.Perm c.darts := by
  let r := c.rotate x hx
  have hR : r.IsCycle := hc.rotate hx
  have hRy : y ∈ r.support := (c.mem_support_rotate_iff x hx).mpr hy
  let p := r.takeUntil y hRy
  let q := r.dropUntil y hRy
  have hPQ : p.append q = r := r.take_spec hRy
  have hMiddle : m ∉ r.support := fun h ↦ hAbsent ((c.mem_support_rotate_iff x hx).mp h)
  have hP : m ∉ p.support := fun h ↦ hMiddle (r.support_takeUntil_subset_support hRy h)
  have hQ : m ∉ q.support := fun h ↦ hMiddle (r.support_dropUntil_subset_support hRy h)
  have hLenP := length_gt_two_of_unique_middle p hxy hNotAdj hUnique hP
  have hLenQ := length_gt_two_of_unique_middle q hxy.symm (fun h ↦ hNotAdj h.symm)
    (fun z hyz hzx ↦ hUnique z hzx.symm hyz.symm) hQ
  have hPN : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hQN : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hCycle : (p.append q).IsCycle := hPQ ▸ hR
  have hPC := cycle_prepend_unused_middle p (hCycle.isPath_of_append_left hQN) hxy hxm hmy hP
  have hQC := cycle_prepend_unused_middle q (hCycle.isPath_of_append_right hPN) hxy.symm hmy.symm hxm.symm hQ
  have hLen : p.length + q.length = c.length := by
    rw [← Walk.length_append, hPQ]
    exact c.length_rotate x hx
  refine ⟨p, q, hPC, hQC, ?_, ?_, hPQ ▸ (c.rotate_darts x hx).perm⟩
  · simp only [Walk.length_cons]
    omega
  · simp only [Walk.length_cons]
    omega

end QtSelection.LR.Hive.Fulton
