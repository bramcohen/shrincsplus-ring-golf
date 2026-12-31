import HT3LaunchLazySaved2752

/-! Dispatch every bottom seek, including full parents. After a
successful request, verified caller work can return for another. -/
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
variable {m : Mode} {h : Hash} {s u t z : MachineState} {seed : BitVec 128} {ra sp : Word}
  {a : Draw} {c d e : Nat → Nat} {i j k x y n draws pairs : Nat}

/-- The seek capacity check precedes the STEP and CUR loads.
No cursor or label premise is required when this frame is full. -/
structure Request (m : Mode) (u : MachineState) (c : Nat → Nat) (j : Nat) : Prop where
  lo : 206 ≤ j
  hi : j < 412
  pc : u.pc = seek m
  frame : u.getReg .x4 = addr j
  available : c j < capacity j → ∃ a, a.j = j ∧
    (Asking m u c a ∨ (Arrival m u c a 25 ∧ Balanced c a ∧ 0 < a.seen))

theorem Asking.request (p : Asking m u c a) (lo : 206 ≤ a.j) : Request m u c a.j :=
  ⟨lo,p.hi,p.pc,p.frame,fun _ => ⟨a,rfl,.inl p⟩⟩

theorem Parked.request (p : Parked m s u c a) (lo : 206 ≤ a.j)
    (b : Aside m h s u z c d a.j x y)
    (pc : z.pc = seek m) (frame : z.getReg .x4 = addr a.j) (mode : z.getReg .x7 = 0) :
    Request m z d a.j :=
  ⟨lo,p.hi,pc,frame,fun _ => ⟨a,rfl,.inr (p.resume b pc frame mode)⟩⟩

theorem Request.full (pc : u.pc = seek m) (frame : u.getReg .x4 = addr j)
    (lo : 206 ≤ j) (hi : j < 412) (eq : c j = capacity j)
    (inv : Inventory s u c) (r : Loaded m h seed ra sp s) :
    ∃ z, Service m h s u z c c j 4 0 0 ∧ Kept u z ∧ z.getReg .x4 = addr j := by
  obtain ⟨z,run,here,fr,keep⟩ := inv.full r pc frame (by omega) (by omega) eq
  exact ⟨z,⟨lo,hi,fun _ _ => Work.ordinary inv run keep,rfl,rfl,by decide,by decide,
    .inl ⟨rfl,here,.inl ⟨fr,eq⟩⟩⟩,keep,fr⟩

theorem Request.serve (p : Request m u c j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) :
    ∃ z d n draws pairs, Service m h s u z c d j n draws pairs := by
  have lo := p.lo
  have hi := p.hi
  by_cases room : c j < capacity j
  · obtain ⟨a,rfl,entry⟩ := p.available room
    rcases entry with ask | ⟨resume,balanced,used⟩
    · obtain ⟨z,d,n,draws,pairs,b,out⟩ := ask.persistent lo inv r
      have start (i : Nat) (_ : Away a.j i) : Work m h s u u c c i 0 0 :=
        Work.ordinary inv (.refl _) ⟨fun _ _ => rfl,rfl⟩
      exact ⟨z,d,_,_,_,b.extend lo hi out start (by decide) (.inl rfl)⟩
    exact resume.saved lo room balanced used inv r
  have eq := le_antisymm (inv.lists j (by omega) (by omega)).bound (Nat.le_of_not_lt room)
  obtain ⟨z,out,_⟩ := Request.full p.pc p.frame lo hi eq inv r
  exact ⟨z,c,4,0,0,out⟩

/-- A successful service supplies the next request after intervening
work. In particular the last insertion can fill the parent. -/
theorem Service.again (p : Service m h s u t c d j n draws 1)
    (b : Aside m h s t z d e j x y)
    (pc : z.pc = seek m) (frame : z.getReg .x4 = addr j) (mode : z.getReg .x7 = 0) :
    Request m z e j := by
  obtain ⟨_,row,rfl,park⟩ := p.result.resolve_left (fun h => by have := h.1; omega)
  exact park.request p.lo b pc frame mode

#print axioms Asking.request
#print axioms Parked.request
#print axioms Request.full
#print axioms Request.serve
#print axioms Service.again
end Alias29.U2752.HT3.Launch.Group.Lazy
