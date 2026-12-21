import Uniform2754LatePrefixInduction
import Uniform2754IncompleteD1RebateSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix

def finalClass (s : State) := (s.count, min s.count (highCount s))

def classCost (z : ℕ × ℕ) (l : Layer) :=
  (l.map fun v => if finalClass v.1 = z then v.2 else 0).sum

def payout (z : ℕ × ℕ) (s : State) : ℚ := if finalClass s = z then 1 else 0

theorem classValue (z : ℕ × ℕ) (l : Layer) :
    value (payout z) l = (classCost z l : ℚ) := by
  induction l with
  | nil => simp [value,classCost]
  | cons v l ih =>
    rw [value_cons,ih]
    by_cases h : finalClass v.1 = z <;> simp [payout,h,classCost]

namespace Frame
variable {n j : ℕ} {k : Fin 3} {price : Price} {z : ℕ × ℕ} {q : Tariff n j}

structure ExactProof (k : Fin 3) (price : Price) (z : ℕ × ℕ) (q : Tariff n j) where
  valid : ℕ → Frame n j → Prop
  nn : ∀ b x y, 0 ≤ q b x y
  start : ∀ o S, valid 0 (first k o S)
  done : ∀ u, valid (j+1) u → ∀ x y, u.P x → history u.H y →
    q u.prefixTrace x y ≤ u.factor * payout z u.state
  next : ∀ t ≤ j, ∀ u, valid t u → ∃ l : List (Frame n j),
    (∀ v ∈ l, valid (t+1) v) ∧
    (∀ x y b, 0 < q b x y → holds t u x y b → ∃ v ∈ l, holds (t+1) v x y b) ∧
    ∀ f : State → ℚ, (∀ s, 0 ≤ f s) →
      (l.map fun v => allowance v f).sum ≤
        allowance u (step price ⟨Event.width k,n,j⟩ t f)

theorem ExactProof.layer (p : ExactProof k price z q) {t : ℕ} (ht : t ≤ j+1) :
    ∃ f : State → ℚ, (∀ s, 0 ≤ f s) ∧
      (∀ u, p.valid t u → (node q t u).charge ≤ allowance u f) ∧
      value f (layers price ⟨Event.width k,n,j⟩ t) ≤
        (classCost z (layers price ⟨Event.width k,n,j⟩ (j+1)) : ℚ) := by
  induction ht using Nat.decreasingInduction with
  | self =>
    refine ⟨payout z,?_,fun u h => finish q u _ (p.done u h),(classValue _ _).le⟩
    intro s
    unfold payout
    split <;> norm_num
  | of_succ t le ih =>
    obtain ⟨f,nn,cap,cost⟩ := ih
    refine ⟨step price ⟨Event.width k,n,j⟩ t f,step_nn _ _ _ _ nn,?_,?_⟩
    · intro u hu
      obtain ⟨l,ok,hit,budget⟩ := p.next t (by omega) u hu
      refine (cover q t u l p.nn hit).trans (le_trans ?_ (budget f nn))
      rw [List.map_map]
      exact List.sum_le_sum (fun v hv => cap v (ok v hv))
    · rw [layers,value_collect] at cost
      exact le_trans (value_edges _ (fun v _ => step_bound price _ t v.1 v.2 f nn)) cost

theorem ExactProof.bound (p : ExactProof k price z q) :
    avg (fun x => avg (fun y => ∑ b, q b x y)) ≤
      (classCost z (layers price ⟨Event.width k,n,j⟩ (j+1)) : ℚ) / 2^256 := by
  obtain ⟨f,nn,cap,cost⟩ := p.layer (Nat.zero_le _)
  refine le_trans (box_root k _ j f ?_) ((root_bound _ (Event.limits k).1 f nn).trans
    (div_le_div_of_nonneg_right cost (by positivity)))
  intro o S
  have h := cap _ (p.start o S)
  rw [first_node] at h
  simpa only [Node.charge,rootNode,allowance,first,one_mul] using h

#print axioms ExactProof.bound
end Frame
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
