import SignLogHT3Adapter2752
import SignLogHT3WalkPair2752
import SignLogBootBanks2752

/-! The reference state is the one reached at the first seek. Its installed
row addresses give a stronger guarantee than Shape.listTop. Heap.outside
then covers any number of successful inserts, including both twin labels. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open HT3.Launch.Layout (walkStart walkCapacity walkShape)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {r s t u v : MachineState} {h : Hash} {seed : BitVec 128} {ra sp : Word}
  {c st : Nat → Nat} {cur : Nat → Word} {j : Nat} {base q : Word}

theorem installedEnd (a : HT3.Launch.Loaded .sign h seed ra sp r) (lo : 2 ≤ j) (hi : j < 824) :
    listStart r j + 32 * cap j ≤ 0x4d7210 := by
  rw [walkStart a (by omega) hi,walkCapacity lo]
  exact (HT3.Launch.Layout.range hi).2

theorem writtenBelow (a : HT3.Launch.Loaded .sign h seed ra sp r) (w : Written r q) :
    q.toNat < 0x4d7210 := by
  rcases w with port | ⟨i,_,hi,rfl|rfl⟩ | ⟨i,lo,hi,_,lt⟩
  · unfold portArea at port
    omega
  · exact lt_trans (frame_lt hi) (by decide)
  · have eq := frame_add_nat hi 24 (by decide)
    change (frame i + BitVec.ofNat 64 24).toNat < _
    omega
  · exact lt_of_lt_of_le lt (installedEnd a lo hi)

theorem Heap.bankFrame (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    BankFrame r s := by
  intro x lo _
  exact heap.outside x fun bad => by have := writtenBelow a bad; omega

theorem Heap.startup (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (banks : StartupBanks r) : StartupBanks s := banks.move (heap.bankFrame a)

theorem Heap.slotEnd (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j) :
    (TopHash.slot s).toNat + 32 ≤ 0x4d7210 := by
  rw [(slot_nat_of heap ptr lo hi).1]
  have bound := installedEnd a lo hi
  omega

theorem Heap.insertFrame (heap : Heap r s c st cur) (a : HT3.Launch.Loaded .sign h seed ra sp r)
    (ptr : s.getReg .x4 = frame j) (lo : 2 ≤ j) (hi : j < 824) (room : c j < cap j)
    (e : Store s t u v (c j) base) : BankFrame s v := by
  intro x low _
  refine store_mem heap (walkShape a) ptr lo hi room e x ?_ ?_ ?_
  · rintro rfl
    have := frame_lt hi
    omega
  · unfold portArea
    omega
  · intro hit
    have := lt_of_lt_of_le hit.2 (installedEnd a lo hi)
    omega

theorem writeFrame {w : Word} (ptr : s.getReg .x4 = frame j) (hi : j < 824)
    (write : TopSeek.Write s t w) : BankFrame s t := by
  intro x low _
  apply write.keep
  rw [stateAddr_frame ptr]
  rintro rfl
  rw [frame_add_nat hi 24 (by decide)] at low
  omega

/-- First pass, including arbitrary alternations of read-only seek and
draw segments, cursor saves, step advances, tip and pair insertions. -/
inductive FirstPass (r : MachineState) : MachineState → Prop
  | start : FirstPass r r
  | read {s t : MachineState} : FirstPass r s → TopSeek.Kept s t → FirstPass r t
  | write {s t : MachineState} {j : Nat} {w : Word} : FirstPass r s → s.getReg .x4 = frame j → j < 824 →
      TopSeek.Write s t w → FirstPass r t
  | insert {s t u v : MachineState} {c st : Nat → Nat} {cur : Nat → Word} {j : Nat} {base : Word} : FirstPass r s → Heap r s c st cur →
      s.getReg .x4 = frame j → 2 ≤ j → j < 824 → c j < cap j →
      Store s t u v (c j) base → FirstPass r v

theorem FirstPass.frameBanks (p : FirstPass r s) (a : HT3.Launch.Loaded .sign h seed ra sp r) :
    BankFrame r s := by
  induction p with
  | start => exact fun _ _ _ => rfl
  | read _ kept ih => exact ih.trans fun x _ _ => congrFun kept.mem x
  | write _ ptr hi w ih => exact ih.trans (writeFrame ptr hi w)
  | insert _ heap ptr lo hi room e ih => exact ih.trans (heap.insertFrame a ptr lo hi room e)

#print axioms installedEnd
#print axioms writtenBelow
#print axioms Heap.bankFrame
#print axioms Heap.startup
#print axioms Heap.slotEnd
#print axioms Heap.insertFrame
#print axioms writeFrame
#print axioms FirstPass.frameBanks
end Alias29.U2752.SignerLog.HT3Walk
