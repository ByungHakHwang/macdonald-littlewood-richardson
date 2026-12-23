import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Moving units between neighbouring contents

The values at the contents of the cells of one hook are integers with a given
sum. Two passes of moves between neighbours give values between zero and the
number of cells of each content. Every order of the moves of a pass gives the
same result, so a pass is computed here by one fixed order.
-/

namespace QtSelection.ContentRule

/-- The value at one content together with the number of cells of this content. -/
@[ext] structure Entry where
  content : ℤ
  bound : ℕ
  value : ℤ
  deriving DecidableEq, Repr

/-- Move one unit to the next entry. This is allowed if the value exceeds its
bound or the next value is negative. -/
inductive Move : List Entry → List Entry → Prop
  | here (p q : Entry) (r : List Entry) (h : p.bound < p.value ∨ q.value < 0) :
      Move (p :: q :: r) ({p with value := p.value - 1} :: {q with value := q.value + 1} :: r)
  | there (p : Entry) {r r' : List Entry} (h : Move r r') : Move (p :: r) (p :: r')

/-- No move is allowed. -/
def Settled (l : List Entry) : Prop :=
  l.IsChain fun p q ↦ p.value ≤ p.bound ∧ 0 ≤ q.value

/-- Move every excess to the end. The first value receives `e` units. -/
def push : ℤ → List Entry → List Entry
  | _, [] => []
  | e, [p] => [{p with value := p.value + e}]
  | e, p :: q :: r =>
    {p with value := min (p.value + e) p.bound} :: push (max (p.value + e - p.bound) 0) (q :: r)

/-- Fill the negative values from their left neighbours, starting at the end. -/
def fill : List Entry → List Entry
  | [] => []
  | p :: r => match fill r with
    | [] => [p]
    | q :: r' => {p with value := p.value + min q.value 0} :: {q with value := max q.value 0} :: r'

/-- The result of a pass. -/
def pass (l : List Entry) : List Entry := fill (push 0 l)

/-- The final values. The second pass uses the reverse order. -/
def finalValues (l : List Entry) : List Entry := (pass (pass l).reverse).reverse

theorem Settled.not_move {l l' : List Entry} (h : Settled l) : ¬ Move l l' := by
  intro hm
  induction hm with
  | here p q r hpq =>
    have := (List.isChain_cons_cons.mp h).1
    omega
  | there p _ ih => exact ih h.tail

/-- Two different moves can be made in either order. -/
theorem Move.diamond {l m n : List Entry} (h : Move l m) (h' : Move l n) :
    m = n ∨ ∃ k, Move m k ∧ Move n k := by
  induction h generalizing n with
  | here p q r hpq =>
    cases h' with
    | here _ _ _ _ => exact .inl rfl
    | there _ h' =>
      refine .inr ?_
      cases h' with
      | here _ s r hqs =>
        refine ⟨_, .there _ (.here _ _ _ ?_), ?_⟩
        · exact hqs.imp (fun h ↦ by dsimp only; omega) id
        · convert Move.here p {q with value := q.value - 1} _ ?_ using 3
          · simp only [Entry.mk.injEq, true_and]; omega
          · exact hpq.imp id fun h ↦ by dsimp only; omega
      | there _ h' => exact ⟨_, .there _ (.there _ h'), .here _ _ _ hpq⟩
  | there p h ih =>
    cases h' with
    | here _ q r hpq =>
      refine .inr ?_
      cases h with
      | here _ s r hqs =>
        refine ⟨_, ?_, .there _ (.here _ _ _ ?_)⟩
        · convert Move.here p {q with value := q.value - 1} _ ?_ using 3
          · simp only [Entry.mk.injEq, true_and]; omega
          · exact hpq.imp id fun h ↦ by dsimp only; omega
        · exact hqs.imp (fun h ↦ by dsimp only; omega) id
      | there _ h => exact ⟨_, .here _ _ _ hpq, .there _ (.there _ h)⟩
    | there _ h' =>
      rcases ih h' with rfl | ⟨k, hk, hk'⟩
      · exact .inl rfl
      · exact .inr ⟨_, .there _ hk, .there _ hk'⟩

/-- A sequence of `n` moves. -/
inductive Steps : ℕ → List Entry → List Entry → Prop
  | refl (l : List Entry) : Steps 0 l l
  | head {n : ℕ} {l m k : List Entry} (h : Move l m) (hs : Steps n m k) : Steps (n + 1) l k

theorem Steps.trans {a b : ℕ} {l m k : List Entry} (h : Steps a l m) (h' : Steps b m k) :
    Steps (a + b) l k := by
  induction h with
  | refl => simpa using h'
  | head hm _ ih => rw [Nat.add_right_comm]; exact .head hm (ih h')

theorem Steps.there {n : ℕ} {l m : List Entry} (p : Entry) (h : Steps n l m) :
    Steps n (p :: l) (p :: m) := by
  induction h with
  | refl => exact .refl _
  | head hm _ ih => exact .head (.there p hm) ih

/-- After any first move, a sequence to a settled list can be completed with one move less. -/
theorem Steps.of_move {n : ℕ} {l m l' : List Entry} (h : Steps n l m) (hm : Settled m)
    (hl : Move l l') : ∃ k, n = k + 1 ∧ Steps k l' m := by
  induction h generalizing l' with
  | refl => exact absurd hl hm.not_move
  | head h hs ih =>
    rcases h.diamond hl with rfl | ⟨k, hk, hk'⟩
    · exact ⟨_, rfl, hs⟩
    · obtain ⟨j, rfl, hj⟩ := ih hm hk
      exact ⟨_, rfl, .head hk' hj⟩

/-- The number of moves and the result do not depend on the choices. -/
theorem Steps.unique {a b : ℕ} {l m k : List Entry} (h : Steps a l m) (hm : Settled m)
    (h' : Steps b l k) (hk : Settled k) : a = b ∧ m = k := by
  induction h' generalizing a with
  | refl =>
    cases h with
    | refl => exact ⟨rfl, rfl⟩
    | head h _ => exact absurd h hk.not_move
  | head hl _ ih =>
    obtain ⟨j, rfl, hj⟩ := h.of_move hm hl
    exact ⟨congrArg (· + 1) (ih hj hk).1, (ih hj hk).2⟩

private theorem steps_many (k : ℕ) (p q : Entry) (r : List Entry)
    (h : p.bound + k ≤ p.value ∨ q.value + k ≤ 0) :
    Steps k (p :: q :: r) ({p with value := p.value - k} :: {q with value := q.value + k} :: r) := by
  induction k generalizing p q with
  | zero => simpa using Steps.refl (p :: q :: r)
  | succ k ih =>
    rw [show p.value - (k + 1 : ℕ) = p.value - 1 - k by omega,
      show q.value + (k + 1 : ℕ) = q.value + 1 + k by omega]
    exact .head (.here p q r (by omega))
      (ih {p with value := p.value - 1} {q with value := q.value + 1} (by dsimp only; omega))

private def addHead (e : ℤ) : List Entry → List Entry
  | [] => []
  | p :: r => {p with value := p.value + e} :: r

private theorem steps_push (e : ℤ) (l : List Entry) : ∃ n, Steps n (addHead e l) (push e l) := by
  induction l generalizing e with
  | nil => exact ⟨0, .refl _⟩
  | cons p l ih =>
    cases l with
    | nil => exact ⟨0, .refl _⟩
    | cons q r =>
      obtain ⟨n, hn⟩ := ih (max (p.value + e - p.bound) 0)
      change ∃ n, Steps n ({p with value := p.value + e} :: q :: r)
        ({p with value := min (p.value + e) p.bound} :: push (max (p.value + e - p.bound) 0) (q :: r))
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_max_right (p.value + e - p.bound) 0)
      rw [show min (p.value + e) (p.bound : ℤ) = p.value + e - k by omega]
      rw [hk] at hn ⊢
      by_cases h : k = 0
      · subst h
        exact ⟨n, by simpa [addHead] using hn.there {p with value := p.value + e}⟩
      · exact ⟨k + n, (steps_many k {p with value := p.value + e} q r
          (by dsimp only; omega)).trans (hn.there _)⟩

private theorem fill_ne_nil {l : List Entry} (h : l ≠ []) : fill l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons p r => simp only [fill]; split <;> simp

private theorem steps_fill (l : List Entry) : ∃ n, Steps n l (fill l) := by
  induction l with
  | nil => exact ⟨0, .refl _⟩
  | cons p r ih =>
    obtain ⟨n, hn⟩ := ih
    simp only [fill]
    split
    · next h =>
      have : r = [] := by_contra fun hr ↦ fill_ne_nil hr h
      subst this
      exact ⟨0, .refl _⟩
    · next q r' h =>
      rw [h] at hn
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (le_max_right (-q.value) 0)
      rw [show min q.value 0 = -(k : ℤ) by omega, show max q.value 0 = q.value + k by omega]
      by_cases h : k = 0
      · subst h
        exact ⟨n, by simpa using hn.there p⟩
      · exact ⟨n + k, (hn.there p).trans (steps_many k p q r' (by omega))⟩

private theorem push_chain (e : ℤ) (l : List Entry) :
    (push e l).IsChain fun p _ ↦ p.value ≤ p.bound := by
  induction l generalizing e with
  | nil => exact .nil
  | cons p l ih =>
    cases l with
    | nil => exact .singleton _
    | cons q r => exact (ih _).cons fun _ _ ↦ min_le_right _ _

private theorem settled_fill {l : List Entry} (h : l.IsChain fun p _ ↦ p.value ≤ p.bound) :
    Settled (fill l) := by
  induction l with
  | nil => exact .nil
  | cons p r ih =>
    simp only [fill]
    split
    · exact .singleton _
    · next q r' hr =>
      have hs := ih h.tail
      rw [hr] at hs
      have hp : p.value ≤ p.bound := by
        cases r with
        | nil => simp [fill] at hr
        | cons s r => exact (List.isChain_cons_cons.mp h).1
      refine List.isChain_cons_cons.mpr ⟨⟨by dsimp only; omega, le_max_right _ _⟩, ?_⟩
      refine hs.tail.cons fun y hy ↦ ?_
      have := (List.isChain_cons.mp hs).1 y hy
      exact ⟨by dsimp only; omega, this.2⟩

/-- No move is possible after a pass. -/
theorem settled_pass (l : List Entry) : Settled (pass l) := settled_fill (push_chain 0 l)

/-- The fixed order of `pass` is a sequence of moves. -/
theorem exists_steps_pass (l : List Entry) : ∃ n, Steps n l (pass l) := by
  obtain ⟨a, ha⟩ := steps_push 0 l
  obtain ⟨b, hb⟩ := steps_fill (push 0 l)
  refine ⟨a + b, Steps.trans ?_ hb⟩
  convert ha
  cases l <;> simp [addHead]

/-- Every sequence of moves that cannot be continued ends at `pass l`. -/
theorem Steps.eq_pass {n : ℕ} {l m : List Entry} (h : Steps n l m) (hm : Settled m) : m = pass l :=
  (h.unique hm (exists_steps_pass l).choose_spec (settled_pass l)).2

/-- Every pass ends. -/
theorem move_terminates (l : List Entry) : Acc (fun m k ↦ Move k m) l := by
  obtain ⟨n, hn⟩ := exists_steps_pass l
  have hs := settled_pass l
  generalize pass l = m at hn hs
  induction n generalizing l with
  | zero =>
    cases hn
    exact ⟨_, fun k hk ↦ absurd hk hs.not_move⟩
  | succ n ih =>
    refine ⟨_, fun k hk ↦ ?_⟩
    obtain ⟨j, hj, hj'⟩ := hn.of_move hs hk
    obtain rfl := Nat.succ_injective hj
    exact ih k hj'

/-! ### Sums and bounds -/

/-- The sum of the values. -/
def total (l : List Entry) : ℤ := (l.map Entry.value).sum

/-- The number of cells. -/
def capacity (l : List Entry) : ℤ := (l.map fun p ↦ (p.bound : ℤ)).sum

@[simp] theorem total_cons (p : Entry) (l : List Entry) : total (p :: l) = p.value + total l := by
  simp [total]

@[simp] theorem capacity_cons (p : Entry) (l : List Entry) :
    capacity (p :: l) = p.bound + capacity l := by simp [capacity]

@[simp] theorem total_reverse (l : List Entry) : total l.reverse = total l := by
  simp [total, List.sum_reverse]

theorem Move.total_eq {l m : List Entry} (h : Move l m) : total m = total l := by
  induction h with
  | here => simp only [total_cons]; omega
  | there _ _ ih => simp only [total_cons, ih]

/-- The contents and the bounds of a list of entries. -/
def labels (l : List Entry) : List (ℤ × ℕ) := l.map fun p ↦ (p.content, p.bound)

theorem Move.labels_eq {l m : List Entry} (h : Move l m) : labels m = labels l := by
  induction h with
  | here => rfl
  | there _ _ ih => simpa [labels] using ih

theorem Steps.total_eq {n : ℕ} {l m : List Entry} (h : Steps n l m) : total m = total l := by
  induction h with
  | refl => rfl
  | head hm _ ih => rw [ih, hm.total_eq]

theorem Steps.labels_eq {n : ℕ} {l m : List Entry} (h : Steps n l m) : labels m = labels l := by
  induction h with
  | refl => rfl
  | head hm _ ih => rw [ih, hm.labels_eq]

theorem total_pass (l : List Entry) : total (pass l) = total l :=
  (exists_steps_pass l).choose_spec.total_eq

theorem labels_pass (l : List Entry) : labels (pass l) = labels l :=
  (exists_steps_pass l).choose_spec.labels_eq

theorem labels_reverse (l : List Entry) : labels l.reverse = (labels l).reverse := by
  simp [labels]

theorem capacity_eq_labels (l : List Entry) :
    capacity l = ((labels l).map fun p ↦ (p.2 : ℤ)).sum := by
  simp [capacity, labels, Function.comp_def]

theorem total_finalValues (l : List Entry) : total (finalValues l) = total l := by
  simp [finalValues, total_pass]

theorem labels_finalValues (l : List Entry) : labels (finalValues l) = labels l := by
  simp [finalValues, labels_reverse, labels_pass]

private theorem total_le_capacity {l : List Entry} (h : ∀ p ∈ l, p.value ≤ p.bound) :
    total l ≤ capacity l := by
  induction l with
  | nil => simp [total, capacity]
  | cons p l ih =>
    have := h p (by simp)
    have := ih fun q hq ↦ h q (by simp [hq])
    simp only [total_cons, capacity_cons]
    omega

private theorem push_le_bound {e : ℤ} {l : List Entry} (he : 0 ≤ e)
    (h : ∀ p ∈ l.tail, p.value ≤ p.bound) (hl : total l + e ≤ capacity l) :
    ∀ p ∈ push e l, p.value ≤ p.bound := by
  induction l generalizing e with
  | nil => simp [push]
  | cons p l ih =>
    cases l with
    | nil =>
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      simpa [total, capacity] using hl
    | cons q r =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact min_le_right _ _
      · refine ih (le_max_right _ _) (fun t ht ↦ h t (by simp_all)) ?_ s hs
        have := total_le_capacity (l := q :: r) h
        simp only [total_cons, capacity_cons] at hl this ⊢
        omega

private theorem push_nonneg_chain {e : ℤ} {l : List Entry} (he : 0 ≤ e)
    (h : l.IsChain fun p _ ↦ 0 ≤ p.value) : (push e l).IsChain fun p _ ↦ 0 ≤ p.value := by
  induction l generalizing e with
  | nil => exact .nil
  | cons p l ih =>
    cases l with
    | nil => exact .singleton _
    | cons q r =>
      have hp := (List.isChain_cons_cons.mp h).1
      exact (ih (le_max_right _ _) h.tail).cons fun _ _ ↦ by dsimp only; omega

private theorem fill_le_bound {l : List Entry} (h : ∀ p ∈ l, p.value ≤ p.bound) :
    ∀ p ∈ fill l, p.value ≤ p.bound := by
  induction l with
  | nil => simp [fill]
  | cons p r ih =>
    have ih := ih fun q hq ↦ h q (by simp [hq])
    have hp := h p (by simp)
    simp only [fill]
    split
    · simpa using hp
    · next q r' hr =>
      rw [hr] at ih
      have hq := ih q (by simp)
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · dsimp only; omega
      · dsimp only; omega
      · exact ih s (by simp [hs])

private theorem fill_nonneg {l : List Entry} (h : l.IsChain fun p _ ↦ 0 ≤ p.value)
    (hl : 0 ≤ total l) : ∀ p ∈ fill l, 0 ≤ p.value := by
  have key : ∀ l : List Entry, l.IsChain (fun p _ ↦ 0 ≤ p.value) → ∀ q r, fill l = q :: r →
      (∀ p ∈ r, 0 ≤ p.value) ∧ (0 ≤ q.value ∨ q.value = total l) := by
    intro l
    induction l with
    | nil => simp [fill]
    | cons p r ih =>
      intro h s t hst
      simp only [fill] at hst
      split at hst
      · next hr =>
        have : r = [] := by_contra fun h ↦ fill_ne_nil h hr
        subst this
        obtain ⟨rfl, rfl⟩ := List.cons.inj hst
        simp [total]
      · next q r' hr =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hst
        have ih := ih h.tail q r' hr
        have hp : 0 ≤ p.value := by
          cases r with
          | nil => simp [fill] at hr
          | cons s r => exact (List.isChain_cons_cons.mp h).1
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact le_max_right _ _
          · exact ih.1 x hx
        · simp only [total_cons]
          omega
  intro p hp
  cases hf : fill l with
  | nil => simp [hf] at hp
  | cons q r =>
    obtain ⟨h1, h2⟩ := key l h q r hf
    rw [hf] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · exact h1 p hp

private theorem mem_tail_le_bound {l : List Entry}
    (h : l.IsChain fun p q ↦ q.value ≤ q.bound ∧ 0 ≤ p.value) : ∀ p ∈ l.tail, p.value ≤ p.bound := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases l with
    | nil => simp
    | cons q r =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact (List.isChain_cons_cons.mp h).1.1
      · exact ih h.tail s hs

/-- After the two passes, the values lie between zero and the bounds. -/
theorem finalValues_mem_bounds {l : List Entry} (h₀ : 0 ≤ total l) (h₁ : total l ≤ capacity l) :
    ∀ p ∈ finalValues l, 0 ≤ p.value ∧ p.value ≤ p.bound := by
  have hs : (pass l).reverse.IsChain fun p q ↦ q.value ≤ q.bound ∧ 0 ≤ p.value :=
    List.isChain_reverse.mpr (settled_pass l)
  have ht : total (pass l).reverse = total l := by rw [total_reverse, total_pass]
  have hc : capacity (pass l).reverse = capacity l := by
    rw [capacity_eq_labels, labels_reverse, labels_pass, List.map_reverse, List.sum_reverse,
      capacity_eq_labels]
  intro p hp
  rw [finalValues, List.mem_reverse] at hp
  have ⟨n, hn⟩ := steps_push 0 (pass l).reverse
  refine ⟨fill_nonneg (push_nonneg_chain le_rfl (hs.imp fun _ _ h ↦ h.2)) ?_ p hp,
    fill_le_bound (push_le_bound le_rfl (mem_tail_le_bound hs) (by omega)) p hp⟩
  rw [hn.total_eq]
  convert h₀ using 1
  rw [← ht]
  cases (pass l).reverse <;> simp [addHead]

/-! ### Transposition -/

/-- The entry of the opposite content whose value counts the remaining cells. -/
def Entry.compl (p : Entry) : Entry := ⟨-p.content, p.bound, p.bound - p.value⟩

/-- The list of the complementary entries in the opposite order. -/
def complement (l : List Entry) : List Entry := (l.map Entry.compl).reverse

theorem Move.append_left {l m : List Entry} (s : List Entry) (h : Move l m) :
    Move (s ++ l) (s ++ m) := by
  induction s with
  | nil => exact h
  | cons p s ih => exact .there p ih

theorem Move.append_right {l m : List Entry} (h : Move l m) (s : List Entry) :
    Move (l ++ s) (m ++ s) := by
  induction h with
  | here p q r h => exact .here p q (r ++ s) h
  | there p _ ih => exact .there p ih

theorem Move.complement {l m : List Entry} (h : Move l m) :
    Move (complement l) (complement m) := by
  induction h with
  | here p q r h =>
    have : Move [q.compl, p.compl]
        [Entry.compl {q with value := q.value + 1}, Entry.compl {p with value := p.value - 1}] := by
      have := Move.here q.compl p.compl [] (by simp only [Entry.compl]; omega)
      rwa [show ({q.compl with value := q.compl.value - 1} : Entry) =
          Entry.compl {q with value := q.value + 1} from
            Entry.ext rfl rfl (by simp only [Entry.compl]; omega),
        show ({p.compl with value := p.compl.value + 1} : Entry) =
          Entry.compl {p with value := p.value - 1} from
            Entry.ext rfl rfl (by simp only [Entry.compl]; omega)] at this
    simpa [ContentRule.complement] using this.append_left (r.map Entry.compl).reverse
  | there p _ ih => simpa [ContentRule.complement] using ih.append_right [p.compl]

theorem Settled.complement {l : List Entry} (h : Settled l) : Settled (complement l) := by
  refine List.isChain_reverse.mpr ((List.isChain_map _).mpr (h.imp fun p q h ↦ ?_))
  simp only [Entry.compl]
  omega

theorem pass_complement (l : List Entry) : pass (complement l) = complement (pass l) := by
  obtain ⟨n, hn⟩ := exists_steps_pass l
  refine (Steps.eq_pass (n := n) ?_ (settled_pass l).complement).symm
  generalize pass l = m at hn
  induction hn with
  | refl => exact .refl _
  | head h _ ih => exact .head h.complement ih

theorem reverse_complement (l : List Entry) : (complement l).reverse = complement l.reverse := by
  simp [complement]

/-- Replacing the values by the numbers of remaining cells and reversing the
contents has the same effect on the final values. -/
theorem finalValues_complement (l : List Entry) :
    finalValues (complement l) = complement (finalValues l) := by
  simp only [finalValues, pass_complement, reverse_complement]

end QtSelection.ContentRule
