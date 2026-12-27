import HT3LaunchLazyTipInput2752

/-! Fill a nonfull tip in lazy mode. The append raises only that
frame's count and preserves every other suspended row. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s u v z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {j i : Nat} {c : Nat → Nat}

abbrev TipAppend (m : Mode) (h : Hash) (s u v z : MachineState) (c : Nat → Nat) (j : Nat) :=
  Appended m h s u v z mutableWords j (Frames.w (base j)) (cell j (c j)) (c j)

theorem TipAppend.inventory (b : TipAppend m h s u v z c j) (inv : Inventory s u c)
    (room : c j < capacity j) : Inventory s z (bump c j 1) := by
  have hi := b.offer.input.bounds.2
  have low := b.offer.input.low.1
  refine ⟨fold_live b.live (mutable_at hi).1,?_⟩
  intro i lo top
  by_cases eq : i = j
  · subst i
    rw [bump,if_pos rfl]
    refine ⟨b.start,?_,room⟩
    rw [b.finish,cell_nat hi room.le]
    omega
  have node := Frames.addr_nat (j := j) (by omega)
  have other := Frames.addr_nat (j := i) (by omega)
  rw [bump,if_neg eq,Nat.add_zero]
  apply (inv.lists i lo top).move
  apply b.preserved.keep _ (by omega) (by omega)
  simp only [List.mem_singleton]
  intro e
  have := congrArg BitVec.toNat e
  omega

theorem TipAppend.keep (b : TipAppend m h s u v z c j) (room : c j < capacity j)
    (hi : i < 824) (ne : i ≠ j) (q : Word) (safe : Protected i q) :
    z.getMem q = u.getMem q := by
  have small := b.offer.input.bounds.2
  have low := b.offer.input.low.1
  have pos := Frames.addr_nat (j := i) (by omega)
  have node := Frames.addr_nat (j := j) (by omega)
  have baseLow := (pool hi).1
  have baseHigh := (pool small).2
  have start : (Frames.w (base j)).toNat = base j := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rcases safe with rfl|⟨lb,hb⟩
  · have n24 : (24 : Word).toNat = 24 := rfl
    have sum : (addr i+24).toNat = (addr i).toNat + 24 := by rw [BitVec.toNat_add_of_lt (by omega),n24]
    apply b.preserved.keep _ (by omega) (by omega)
    simp only [List.mem_singleton]
    intro e
    rw [e] at sum
    omega
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := separate lt
    apply b.preserved.keep _ (by omega) (by omega)
    simp only [List.mem_singleton]
    intro e
    rw [e] at lb
    omega
  · have := separate gt
    exact b.above q (by rw [cell_nat small room.le]; omega)

def tipSteps (v : MachineState) (n : Nat) := 68 + scanSteps v n

structure Filled (m : Mode) (h : Hash) (s u v z : MachineState) (c : Nat → Nat) (j : Nat) :
    Prop where
  run : Runs m h u z (tipSteps v (c j)) (tipSteps v (c j)+147) 1
  cost : tipSteps v (c j) ≤ 101
  append : TipAppend m h s u v z c j
  work : ∀ i, i < 824 → i ≠ j → Work m h s u z c (bump c j 1) i (tipSteps v (c j)) 1

theorem Inventory.fill (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (pc : u.pc = seek m) (frame : u.getReg .x4 = addr j) (mode : u.getReg .x7 = 0)
    (lo : 412 ≤ j) (hi : j < 824) (room : c j < capacity j) :
    ∃ v z, Filled m h s u v z c j := by
  obtain ⟨tip,_,_⟩ := inv.tip_input r pc frame mode lo hi room
  obtain ⟨v,front,offer⟩ := tip.offer h
  obtain ⟨z,tail,b⟩ := offer.resume (s := s) ⟨pc,frame,mode,saved_link,inv.live⟩
  have run : Runs m h u z (tipSteps v (c j)) (tipSteps v (c j)+147) 1 :=
    LeafAll.price_eq (LeafAll.join front (LeafAll.steps tail)) rfl (by unfold tipSteps; omega) rfl
  have app : TipAppend m h s u v z c j := b
  refine ⟨v,z,run,?_,app,?_⟩
  · have bound := TopTwins.scanCost_bound v 0 (c j)
    have size := tip_size lo
    unfold tipSteps scanSteps
    omega
  · intro i top ne
    exact ⟨run,b.preserved.marks,app.inventory inv room,bump.grows _ _ _,
      by rw [bump,if_neg ne,Nat.add_zero],app.keep room top ne⟩

#print axioms TipAppend.inventory
#print axioms TipAppend.keep
#print axioms Inventory.fill
end Alias29.U2752.HT3.Launch.Group.Lazy
