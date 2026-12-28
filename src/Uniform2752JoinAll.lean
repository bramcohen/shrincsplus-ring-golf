import Uniform2752JoinRows
import Uniform2752JoinProducer
import Uniform2752JoinTable

/-! The full collision allowance on each of the four tree layouts.
All access to the table goes through the packets of JoinProducer. -/
namespace Uniform2752.JoinAll
open Uniform2752.JoinPackets Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinProducer Uniform2752.JoinRows Uniform2752.JoinTable
open ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {V : Type} (T : Tree) (f : Tree.Prepare) (decode : ℕ → BitVec 256 → V)
  (combine : ℕ → Runs V → Runs V → Runs Body)

def width (r : Row) : ℕ :=
  if T.doubled ∧ leaves T.layer ≤ 2*r.j then 119 else 120

theorem width_ok (r : Row) : width T r = 119 ∨ width T r = 120 := by
  unfold width
  split <;> simp

theorem width_root : width T (root T.layer) = 120 := by
  have one : (root T.layer).j = 1 := by unfold root; split <;> rfl
  have := sizes T.layer
  unfold width
  rw [one, if_neg (by omega)]

def key (r : Row) (x : Slot) :=
  packet (T.producer (if x.1 then 2*r.j+1 else 2*r.j)) x.2

def bad (r : Row) (g : G) : Prop :=
  let A := (T.rules f decode combine).calls g r.j r.left r.right
  ∃ x ∈ A, ∃ y ∈ A, key T r x ≠ key T r y ∧
    JoinSplit.value (width T r) (g (key T r y)) =
    JoinSplit.value (width T r) (g (key T r x))

def other (g : G) : Prop :=
  ∃ r ∈ rows 1 (layout T.layer), bad T f decode combine r g

def select (r : Row) {n : ℕ} (h : r.Fits T.layer n) : Selection X Slot n where
  addr := T.reserve ⟨r.j,h.1⟩
  calls := (T.rules f decode combine).select r.j r.left r.right (T.reserve ⟨r.j,h.1⟩)
  bound v := Nat.le_trans (Rules.select_bound _ _ _ _ _ v) h.2

theorem bad_imp {r : Row} {n : ℕ} (h : r.Fits T.layer n) (g : G)
    (e : bad T f decode combine r g) :
    (select T f decode combine r h).clash (width T r) g := by
  let j : T.Site := ⟨r.j,h.1⟩
  have eq := T.actual f decode combine j r.left r.right g
  obtain ⟨x,hx,y,hy,ne,hv⟩ := e
  refine ⟨x,?_,y,?_,fun he => ne (congrArg (key T r) he),hv⟩
  · exact Eq.mpr (congrArg (fun L => x ∈ L) eq) hx
  · exact Eq.mpr (congrArg (fun L => y ∈ L) eq) hy

private theorem change_draw {Ω : Type} {j : Fintype Ω}
    {Q : Ω → Prop} {c : ℝ} (h : @pr Ω j Q ≤ c)
    (i : Fintype Ω) (P : Ω → Prop)
    (sub : ∀ o, P o → Q o) : @pr Ω i P ≤ c := by
  have e : j = i := Subsingleton.elim _ _
  subst j
  exact (pr_mono sub).trans h

theorem other_le [Fintype X] [Fintype PacketWord] [Fintype JoinSplit.Answer] :
    pr (other T f decode combine) ≤ 1/2^86 := by
  let J := Fin (JoinRows.rest T.layer).length
  let atRow (i : J) := (JoinRows.rest T.layer).get i
  have fits (i : J) := site_ok T.layer (atRow i) (List.get_mem _ i)
  have count : Fintype.card J ≤ 990 := by
    rw [Fintype.card_fin]
    exact (rest_ok T.layer).2
  have bound := JoinTable.other_le
    (select T f decode combine _ (root_ok T.layer))
    (fun i : J => select T f decode combine _ (fits i))
    (fun i => width T (atRow i)) count (fun i => width_ok T _)
  have transport := change_draw bound
  refine transport _ _ ?_
  rintro g ⟨r,hr,e⟩
  rw [enumerate, List.mem_cons] at hr
  rcases hr with rfl | h
  · left
    have hit := bad_imp T f decode combine (root_ok T.layer) g e
    rw [width_root] at hit
    exact hit
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact Or.inr ⟨i,bad_imp T f decode combine (fits i) g e⟩

#print axioms bad_imp
#print axioms other_le
end
end Uniform2752.JoinAll
