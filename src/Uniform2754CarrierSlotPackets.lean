import Uniform2754CarrierSlotMenu
import Uniform2754CarrierSlotStamps

/-! Forget ticket labels while retaining grades, reuse flags and ticket costs.
Membership in a physical bag gives membership in the enumerated packet list. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
variable {n q s b l g : ℕ} {d : Fin 4} {A : Finset (Fin n)}
set_option maxHeartbeats 2200000

def ruleOf (q s : ℕ) (d : Fin 4) (p : Policy) : Rule :=
  ⟨cut s d,capacity s d,fun k => rateOf (stampVisit s d k),stop p,q⟩

theorem ready_eq (q s : ℕ) (d : Fin 4) (p : Policy) (j g : ℕ) :
    (ruleOf q s d p).ready j g = true ↔ feasible q s d j g := by
  rw [Rule.ready,decide_eq_true_eq]
  simp only [ruleOf,feasible]
  omega

def packetOf (R : Finset (Fin n)) (s : ℕ) (d : Fin 4) (g : ℕ) (xs : Packet (Fin n)) :
    _root_.Uniform2754.CarrierSlot.Tail :=
  ⟨xs.map Prod.snd,partsOf R (packetStamps s d xs),ticketCost s d g xs⟩

theorem packet_mem (R : Finset (Fin n)) (p : Policy) (q : ℕ) {xs : Packet (Fin n)}
    (ok : bag s d b l g A xs) :
    packetOf R s d g xs ∈ packets (ruleOf q s d p) b l g := by
  induction xs generalizing l g A with
  | nil =>
    rw [bag] at ok
    cases l with
    | zero => simp [packetOf,packetStamps,partsOf,ticketCost,packets]
    | succ l =>
      have e : g = 0 := by omega
      simp [packetOf,packetStamps,partsOf,ticketCost,packets,e]
  | cons t xs ih =>
    obtain ⟨i,k⟩ := t
    cases l with
    | zero => simp [bag] at ok
    | succ l =>
      rw [bag] at ok
      obtain ⟨pos,_,lo,hi,tail⟩ := ok
      rw [packets,if_neg pos.ne']
      refine List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hi,?_⟩
      rw [if_neg (not_lt.mpr lo)]
      refine List.mem_flatMap.mpr ⟨partOf R (stampVisit s d k) {i},
        choices_mem _ rfl (by rw [part_marks,card_singleton]),?_⟩
      exact List.mem_map.mpr ⟨_,ih tail,rfl⟩

theorem grow_size {xs : Packet (Fin n)} (ok : bag s d b l g A xs) :
    (grow A xs).card = A.card + xs.length := by
  induction xs generalizing l g A with
  | nil => simp [grow]
  | cons t xs ih =>
    obtain ⟨i,k⟩ := t
    cases l with
    | zero => simp [bag] at ok
    | succ l =>
      rw [bag] at ok
      rw [grow,ih ok.2.2.2.2,card_insert_of_notMem ok.2.1,List.length_cons]
      omega

theorem packet_size (R : Finset (Fin n)) (s : ℕ) (d : Fin 4) (xs : Packet (Fin n)) :
    marks (partsOf R (packetStamps s d xs)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨i,k⟩ := t
    change (partOf R (stampVisit s d k) {i}).marks + marks (partsOf R (packetStamps s d xs)) = _
    rw [part_marks,card_singleton,ih,List.length_cons,Nat.add_comm]

#print axioms packet_mem
#print axioms grow_size
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
