import Uniform2754IncompleteD1MoveCover
import Uniform2754IncompleteD1TurnCover

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {r : Row} {s : State} {V : Frame n j → Prop}
variable {w : ℚ} {I A : Demand n j}

theorem modeCover (price : Price) (split m : Marks) (a i mode : ℕ)
    (marks : m = {split with retired := split.retired ++ s.marks.retired})
    (count : i = a + m.active.length)
    (last : t = r.last → i = s.center)
    (idle : idleAllowed r t s mode = true → childCover t V I
      (fun f => w * actionValue price r t f s m (idleAction r t s i mode)))
    (act : childCover t V A (fun f => w * ((newActions r t s i mode).map
        (actionCost price r t f s m mode)).sum)) :
    childCover t V (fun x y b => (idleAllowed r t s mode = true ∧ I x y b) ∨ A x y b)
      (fun f => w * modeCost price r t f s split a mode) := by
  have h := childCover.branch (idleAllowed r t s mode = true)
    (fun f => actionValue price r t f s m (idleAction r t s i mode)) idle
  refine (h.add act).weaken (fun _ _ _ h => h) ?_
  intro f _
  rw [actionSum price r t f s m i mode split a marks count last,mul_add]

variable {k : Fin 3} {u : Frame n j}

def caseDemand (e : Frame.Exposure k t u) (q : Tariff n j) (z : TurnCase n) : Demand n j :=
  fun x y b => 0 < q b x y ∧ Frame.holds t u x y b ∧
    realized e.activeSet e.waiting x y t = z

def caseBudget (e : Frame.Exposure k t u) (price : Price) (z : TurnCase n) : Budget :=
  fun f => u.factor * branchCost e.waiting u.P u.H e.activeSet price (rowFor k n j) t f
    (u.state.reset (rowFor k n j) t) e.mask e.marked z

theorem turnCover (e : Frame.Exposure k t u) (price : Price) (q : Tariff n j)
    (hi : t < 46) (valid : ℕ → Frame n j → Prop)
    (each : ∀ z ∈ branches e.activeSet e.waiting,
      childCover t (valid (t+1)) (caseDemand e q z) (caseBudget e price z)) :
    childCover t (valid (t+1)) (fun x y b => 0 < q b x y ∧ Frame.holds t u x y b)
      (fun f => Frame.allowance u (step price (rowFor k n j) t f)) := by
  have all (z : TurnCase n) : ∃ l : List (Frame n j), z ∈ branches e.activeSet e.waiting →
      (∀ v ∈ l, valid (t+1) v) ∧
      (∀ x y b, caseDemand e q z x y b → ∃ v ∈ l, Frame.holds (t+1) v x y b) ∧
      ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
        (l.map fun v => Frame.allowance v f).sum ≤ caseBudget e price z f := by
    by_cases h : z ∈ branches e.activeSet e.waiting
    · obtain ⟨l,ok⟩ := each z h
      exact ⟨l,fun _ => ok⟩
    exact ⟨[],fun hz => (h hz).elim⟩
  choose l hl using all
  obtain ⟨kids,ok,hit,pay⟩ := Frame.Exposure.cover price q valid e hi l
    (fun z h => (hl z h).1)
    (fun x y b pos hold => (hl _ (realized_mem _ _ _ _ _)).2.1 x y b ⟨pos,hold,rfl⟩)
    (fun z h => (hl z h).2.2)
  exact ⟨kids,ok,fun x y b h => hit x y b h.1 h.2,pay⟩

#print axioms modeCover
#print axioms turnCover
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
