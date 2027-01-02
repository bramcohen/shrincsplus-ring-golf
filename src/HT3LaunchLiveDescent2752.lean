import HT3LaunchLiveHeap2752

/-! Lazy descent through a frame whose list bounds and child link
are still installed. Either side consumes eighteen ordinary instructions. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u : MachineState}
  {seed : BitVec 128} {ra sp : Word} {writes : List Word} {j : Nat}

/-- The dynamic cursor can differ from the installed one. Only
START/END, LIMIT and the left-child pointer must remain live. -/
def openRow (writes : List Word) (j : Nat) : Prop :=
  2 ≤ j ∧ j < 412 ∧ untouched writes (addr j + 0) ∧
  untouched writes (addr j + 8) ∧ untouched writes (addr j + 16) ∧
  (((Frames.lists j).truncate 32).zeroExtend 64).ult
    (((Frames.limit j (Frames.lists j)).truncate 32).zeroExtend 64) = true

structure Seeking (m : Mode) (s u : MachineState) (writes : List Word) (j : Nat) : Prop where
  pc : u.pc = seek m
  frame : u.getReg .x4 = addr j
  mode : u.getReg .x7 = 0
  link : 0xb2000 ∉ writes
  live : LiveHeap s u writes

private theorem geometry : ∀ i : Fin 412, let j := i.val
    2 ≤ j → Span (addr j) 64 ∧ addr j ≠ 0x92040 ∧
      ((addr (2*j)).truncate 32).zeroExtend 64 = addr (2*j) ∧ addr (2*j) ≠ 0 ∧
      ∀ side : Fin 2, addr (2*j) + offset (Frames.w side.val) = addr (2*j+side.val) := by
  unfold Span
  decide +kernel

theorem Seeking.down (a : Seeking m s u writes j) (r : Loaded m h seed ra sp s)
    (ok : openRow writes j) {side : Nat} (hs : side < 2)
    (step : word u (addr j) 24 = Frames.w side) (cursor : word u (addr j) 28 = 0) :
    ∃ v, Steps m.image u 18 18 v ∧ Seeking m s v writes (2*j+side) ∧ Kept u v := by
  obtain ⟨low,high,st,lim,child,space⟩ := ok
  obtain ⟨span,nr,small,ne,atChild⟩ := geometry ⟨j,high⟩ low
  obtain ⟨ref,_,_,_,x,y,heap,mem⟩ := a.live.installed r a.link
  have get (off : Nat) := live_word mem j off span.1
  have data := heap.readback j (by omega) (by omega)
  have room : (word u (addr j) 4).ult (word u (addr j) 8) = true := by
    rw [get 4 st,get 8 lim]
    rw (config := {transparency := .default}) [data.finish,data.limit]
    exact space
  have left : word u (addr j) 16 = addr (2*j) := by
    have eq := data.left
    rw [if_pos high] at eq
    exact (get 16 child).trans ((congrArg (BitVec.zeroExtend 64) eq).trans small)
  have code : CodeAt m.image (seek m) TopSeek.code := mode_seek m
  obtain ⟨v,run,pc,frame,keep⟩ := descend_child code a.pc a.frame (by rw [ref]; exact nr)
    a.mode span room left ne step cursor
  exact ⟨v,run,⟨pc,frame.trans (atChild ⟨side,hs⟩),(keep.regs _ (by decide)).trans a.mode,
    a.link,a.live.descend keep⟩,keep⟩

theorem Seeking.left (a : Seeking m s u writes j) (r : Loaded m h seed ra sp s)
    (ok : openRow writes j) (fresh : untouched writes (addr j + 24)) :
    ∃ v, Steps m.image u 18 18 v ∧ Seeking m s v writes (2*j) ∧ Kept u v := by
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := a.live.installed r a.link
  have lo := ok.1
  have hi := ok.2.1
  have data := heap.readback j (by omega) (by omega)
  have al := (geometry ⟨j,hi⟩ lo).1.1
  exact a.down r ok (side := 0) (by decide)
    ((live_word mem j 24 al fresh).trans (congrArg (BitVec.zeroExtend 64) data.step))
    ((live_word mem j 28 al fresh).trans (congrArg (BitVec.zeroExtend 64) data.cur))

#print axioms Seeking.down
#print axioms Seeking.left
end Alias29.U2752.HT3.Launch
