import Std

/-! Physical owner costs. A slot records a layer, site, entry and compression
within that entry. The slot labels describe work, not oracle addresses.
Even two equal inputs cost two calls if they use different slots. -/
namespace Uniform2754.Calls

inductive Width where
  | w16 | w32 | w64
  deriving DecidableEq

def Width.owners : Width → Nat
  | .w16 => 16 | .w32 => 32 | .w64 => 64

structure Layer where
  depth : Nat
  sites : Nat
  entries : Nat
  steps : Nat

structure Slot where
  depth : Nat
  site : Nat
  entry : Nat
  step : Nat

def Layer.cost (l : Layer) := l.sites * l.entries * l.steps
def cost (ls : List Layer) := (ls.map Layer.cost).sum

def Allowed (ls : List Layer) (x : Slot) : Prop :=
  ∃ l ∈ ls, x.depth = l.depth ∧ x.site < l.sites ∧
    x.entry < l.entries ∧ x.step < l.steps

/-- Partial chains and early stops can omit slots. A recomputation must be
billed separately, even if the implementation reuses its original address. -/
structure Trace (ls : List Layer) where
  calls : List Slot
  valid : ∀ x ∈ calls, Allowed ls x
  once : calls.Nodup

private def slots (l : Layer) : List Slot :=
  (List.range l.sites).flatMap fun s =>
    (List.range l.entries).flatMap fun e =>
      (List.range l.steps).map fun k => ⟨l.depth, s, e, k⟩

private theorem length_const {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (h : ∀ a, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

private theorem length_slots (l : Layer) : (slots l).length = l.cost := by
  unfold slots Layer.cost
  rw [length_const _ _ (l.entries * l.steps), List.length_range, Nat.mul_assoc]
  intro s
  rw [length_const _ _ l.steps, List.length_range]
  intro e
  simp

theorem Trace.bound {ls : List Layer} (t : Trace ls) : t.calls.length ≤ cost ls := by
  have h : t.calls ⊆ ls.flatMap slots := by
    intro x hx
    obtain ⟨l, hl, hd, hs, he, hk⟩ := t.valid x hx
    refine List.mem_flatMap.mpr ⟨l, hl, ?_⟩
    unfold slots
    refine List.mem_flatMap.mpr ⟨x.site, List.mem_range.mpr hs, ?_⟩
    refine List.mem_flatMap.mpr ⟨x.entry, List.mem_range.mpr he, ?_⟩
    exact List.mem_map.mpr ⟨x.step, List.mem_range.mpr hk, by rw [← hd]⟩
  have b := t.once.length_le_of_subset h
  simpa only [List.length_flatMap, length_slots, cost] using b

/-- One pair call and cap many unary calls per fixed site.
Rows zero and one are paid only by the lazy search. -/
def cap (j : Nat) : Nat :=
  if j < 4 then 7 else if j < 8 then 6 else if j < 32 then 8
  else if j < 44 then 7 else if j = 44 then 11 else 35

def fixed (w : Width) : List Layer :=
  ((List.range 46).drop 2).map fun j =>
    ⟨j, min (w.owners * 2^(j+1)) 2049, 1, cap j + 1⟩

def limits : Width → List Nat
  | .w16 => [9667,2319,1183,616,25,5]
  | .w32 => [9667,2319,1183,162,274,17,5]
  | .w64 => [9667,2319,1183,162,77,211,15,5]

/-- Each join charges its children. The last two levels pay eight calls
per child output. Root offers and the accepted replay are separate. -/
def search (w : Width) : List Layer :=
  (limits w).zipIdx.map fun (n,j) =>
    ⟨j, 2^(j+1), n, if j+2 ≥ (limits w).length then 8 else 1⟩

theorem exactCosts :
    cost (fixed .w16) = 780143 ∧ cost (fixed .w32) = 793974 ∧
    cost (fixed .w64) = 807293 ∧ cost (search .w16) = 56890 ∧
    cost (search .w32) = 63258 ∧ cost (search .w64) = 82234 := by
  decide +kernel

/-- Calls on one owner visit. The repeated accepted offer sits outside
the prefix of distinct offer indices. Saved openings incur no extra calls. -/
structure Visit (w : Width) where
  base : Trace (fixed w)
  below : Trace (search w)
  offers : List (Fin 722181)
  distinct : (offers.map Fin.val).Nodup
  replay : Option (Fin 722181)
  accepted : ∀ i, replay = some i → offers.getLast? = some i

def Visit.work {w} (v : Visit w) := v.below.calls.length + v.offers.length
def Visit.calls {w} (v : Visit w) :=
  v.base.calls.length + v.replay.toList.length + v.work

theorem Visit.work_le {w} (v : Visit w) : v.work ≤ cost (search w) + 722181 := by
  have h : v.offers.map Fin.val ⊆ List.range 722181 := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr a.isLt
  apply Nat.add_le_add v.below.bound
  simpa using v.distinct.length_le_of_subset h

theorem Visit.calls_le {w} (v : Visit w) :
    v.calls ≤ cost (fixed w) + 1 + v.work := by
  apply Nat.add_le_add_right
  exact Nat.add_le_add v.base.bound (by cases v.replay <;> simp)

#print axioms Trace.bound
#print axioms exactCosts
#print axioms Visit.work_le
#print axioms Visit.calls_le
end Uniform2754.Calls
