import Uniform2754LatePrefixCore
import Uniform2754IncompleteD1TurnHit
import Uniform2754IncompleteD1ExactLayer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

namespace Frame
variable {n j t : ℕ} {k : Fin 3} {u : Frame n j}

structure Exposure (k : Fin 3) (t : ℕ) (u : Frame n j) where
  activeSet : Finset (Fin n)
  waiting : Option (WaitingPair n)
  marked : List (Fin n)
  mask : Fin n → ℕ
  ready : ∀ i ∈ activeSet, Exposed k t (u.H i)
  parent : Exposed k t u.P
  pending : readyPair k t u.H activeSet waiting
  status : (u.state.reset (rowFor k n j) t).pending = waiting.isSome
  distinct : marked.Nodup
  inside : marked.toFinset ⊆ activeSet
  marks : (u.state.reset (rowFor k n j) t).marks.active = marked.map mask
  size : (u.state.reset (rowFor k n j) t).center = activeSet.card

variable (price : Price) (q : Tariff n j) (valid : ℕ → Frame n j → Prop)

theorem Exposure.cover (e : Exposure k t u) (hi : t < 46)
    (children : TurnCase n → List (Frame n j))
    (ok : ∀ z ∈ branches e.activeSet e.waiting, ∀ v ∈ children z, valid (t+1) v)
    (hit : ∀ x y b, 0 < q b x y → holds t u x y b →
      ∃ v ∈ children (realized e.activeSet e.waiting x y t), holds (t+1) v x y b)
    (budget : ∀ z ∈ branches e.activeSet e.waiting, ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
      ((children z).map fun v => allowance v f).sum ≤ u.factor *
        branchCost e.waiting u.P u.H e.activeSet price (rowFor k n j) t f
          (u.state.reset (rowFor k n j) t) e.mask e.marked z) :
    ∃ l : List (Frame n j),
      (∀ v ∈ l, valid (t+1) v) ∧
      (∀ x y b, 0 < q b x y → holds t u x y b → ∃ v ∈ l, holds (t+1) v x y b) ∧
      ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
        (l.map fun v => allowance v f).sum ≤ allowance u (step price (rowFor k n j) t f) := by
  refine ⟨(branches e.activeSet e.waiting).flatMap children,?_,?_,?_⟩
  · intro v hv
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hv
    exact ok z hz v h
  · intro x y b pos h
    obtain ⟨v,hv,matchV⟩ := hit x y b pos h
    exact ⟨v,List.mem_flatMap.mpr ⟨_,realized_mem _ _ _ _ _,hv⟩,matchV⟩
  · intro f nn
    rw [sum_bind,allowance,mul_left_comm,←branchSum hi e.ready e.parent e.waiting e.pending
      price (rowFor k n j) f u.state _ rfl e.status e.marked e.distinct e.inside e.mask
      e.marks e.size,mul_list_sum,List.map_map]
    exact List.sum_le_sum (fun z hz => budget z hz f nn)

#print axioms Exposure.cover
end Frame
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
