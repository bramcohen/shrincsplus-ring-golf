import Uniform2754CarrierSlotRoute

/-! Direct and ordered records both appear in the abstract slot
menu, and its mark count gives the next active label count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open _root_.Uniform2754.CarrierSlot
open scoped Classical
noncomputable section
namespace Coins.Account.CarrierFinite
open Colors Wide.Repair.Hybrid
variable {n q s g r : ℕ} {d : Fin 4} {A : Finset (Fin n)} {p : Policy}
  {x : Hybrid.Record (Fin n)}
set_option maxHeartbeats 1800000

def entryOf (R : Finset (Fin n)) (s r : ℕ) (d : Fin 4) (x : Hybrid.Record (Fin n)) : Entry :=
  ⟨sketch x,partsOf R (x.stamps s r d),x.cost s d⟩

theorem record_mem (R : Finset (Fin n)) (ok : x.fits p r q s d A g)
    (allow : x.allowed p r q s d g) :
    entryOf R s r d x ∈ _root_.Uniform2754.CarrierSlot.menu (ruleOf q s d p) r g := by
  rw [_root_.Uniform2754.CarrierSlot.menu,List.mem_append]
  cases x with
  | direct i =>
    rw [Hybrid.Record.fits] at ok
    rw [Hybrid.Record.allowed] at allow
    left
    rw [_root_.Uniform2754.CarrierSlot.direct,if_pos (show 0 < g ∧ ¬((ruleOf q s d p).ready 1 g = true ∧
      (ruleOf q s d p).stop 1 r g = some 0) from by rw [ready_eq]; exact ⟨ok.1,allow⟩)]
    exact List.mem_map.mpr ⟨partOf R (stampVisit s d 0) {i},
      choices_mem _ rfl (by rw [part_marks,card_singleton]),rfl⟩
  | ordered ys b h l D xs =>
    rw [Hybrid.Record.fits] at ok
    right
    exact route_mem R ok.1 ok.2 (fuel:=(ruleOf q s d p).cut+r+1)
      (by simp only [ruleOf]; omega)

theorem record_size (R : Finset (Fin n)) (ok : x.fits p r q s d A g) :
    (x.output A).card = A.card + marks (entryOf R s r d x).parts := by
  cases x with
  | direct i =>
    rw [Hybrid.Record.fits] at ok
    rw [Hybrid.Record.output,card_insert_of_notMem ok.2]
    change _ = A.card + ((partOf R (stampVisit s d 0) {i}).marks + 0)
    rw [part_marks,card_singleton]
  | ordered ys b h l D xs =>
    rw [Hybrid.Record.fits] at ok
    rw [Hybrid.Record.output,grow_size ok.2,route_size R ok.1]
    change _ = A.card + marks (partsOf R (sortedStamps s d 1 r ys ++ packetStamps s d xs))
    rw [show partsOf R (sortedStamps s d 1 r ys ++ packetStamps s d xs) =
      partsOf R (sortedStamps s d 1 r ys) ++ partsOf R (packetStamps s d xs) by
        simp only [partsOf,List.map_append],(counts_append _ _).1,packet_size,Nat.add_assoc]

#print axioms record_mem
#print axioms record_size
end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
