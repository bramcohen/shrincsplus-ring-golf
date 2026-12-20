import Uniform2754CarrierSlotPackets

/-! A continued policy either advances the grade or exhausts a positive
remaining allowance. This bounds the depth of the sorted enumeration. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
variable {n q s b l g h j r fuel : ℕ} {d : Fin 4} {A D : Finset (Fin n)}
  {ys : List (Finset (Fin n))} {p : Policy}
set_option maxHeartbeats 2000000

def sortedOf (R : Finset (Fin n)) (s : ℕ) (d : Fin 4) (j r : ℕ) (ys : List (Finset (Fin n)))
    (b h l : ℕ) (xs : Packet (Fin n)) : Entry :=
  ⟨some (ys.length,b,h,l,xs.map Prod.snd),
    partsOf R (sortedStamps s d j r ys ++ packetStamps s d xs),ticketCost s d h xs⟩

theorem route_mem (R : Finset (Fin n)) {xs : Packet (Fin n)}
    (path : route q s d p j r g A ys b h l D) (tickets : bag s d b l h D xs)
    (room : cut s d - j + r < fuel) :
    sortedOf R s d j r ys b h l xs ∈ sorted (ruleOf q s d p) fuel j r g := by
  induction ys generalizing A j r g fuel with
  | nil =>
    rw [route] at path
    obtain ⟨feas,done,rfl,rfl,rfl⟩ := path
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    rw [sorted,if_pos ((ready_eq _ _ _ _ _ _).mpr feas)]
    have e : (ruleOf q s d p).stop b r h = some l := done
    rw [e]
    exact List.mem_map.mpr ⟨_,packet_mem R p q tickets,rfl⟩
  | cons U ys ih =>
    rw [route] at path
    obtain ⟨feas,go,_,size,valid,tail⟩ := path
    have pos : 0 < g := by by_contra z; simp [stop,Nat.eq_zero_of_not_pos z] at go
    have left : 0 < r := by by_contra z; simp [stop,Nat.eq_zero_of_not_pos z,pos.ne'] at go
    have low := (feas pos).1
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have next : cut s d - step j r U.card + (r-U.card) < u := by
      unfold step
      split <;> omega
    rw [sorted,if_pos ((ready_eq _ _ _ _ _ _).mpr feas)]
    have e : (ruleOf q s d p).stop j r g = none := go
    rw [e]
    refine List.mem_flatMap.mpr ⟨U.card,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos (show U.card = 0 ∨ (U.card-1)*(ruleOf q s d p).capacity j < g from valid)]
    refine List.mem_flatMap.mpr ⟨partOf R (stampVisit s d j) U,choices_mem _ rfl (part_marks ..),?_⟩
    exact List.mem_map.mpr ⟨_,ih tail next,rfl⟩

theorem route_size (R : Finset (Fin n)) (path : route q s d p j r g A ys b h l D) :
    D.card = A.card + marks (partsOf R (sortedStamps s d j r ys)) := by
  induction ys generalizing A j r g with
  | nil =>
    rw [route] at path
    rw [path.2.2.2.2]
    rfl
  | cons U ys ih =>
    rw [route] at path
    obtain ⟨_,_,dis,_,_,tail⟩ := path
    rw [ih tail,card_union_of_disjoint dis]
    change _ = A.card + ((partOf R (stampVisit s d j) U).marks +
      marks (partsOf R (sortedStamps s d (step j r U.card) (r-U.card) ys)))
    rw [part_marks,Nat.add_assoc]

#print axioms route_mem
#print axioms route_size
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
