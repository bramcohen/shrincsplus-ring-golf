import SignLogHT3LowPrice2752

/-! See SignLogHT3LowPrice2752. -/
namespace Alias29.U2752.SignerLog.HT3Return.Low
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3
open SignerLog (image)
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 750000

structure Handoff (s : MachineState) (z : FrameFive.Sizes) : Prop where
  pc : s.pc = 0x5cb8
  installed : Grandchild.Installed s 0x1010
  header : FrameFive.Header s
  input : FrameFive.Input s z
  four : Resume.Ready .four s
  three : Resume.Ready .three s

def done (t : MachineState) := t.pc = 0x1010

variable {s t : MachineState} {z : FrameFive.Sizes} {h : Hash} {b o : Nat}

theorem Handoff.tail (a : Handoff t z) (h : Hash) :
    FixedSegment image h done t (blocks z) (phi z + 190000000) := by
  obtain ⟨u,x,c,r,_,_,le,path⟩ := priced a.pc a.installed a.header a.input a.four a.three h
  obtain ⟨hb,ho⟩ := reserve z
  have hi := r.blocks
  have last : done u := r.pc
  exact (path.bind (b' := 0) (o' := 0) (fun _ eq => .next (eq ▸ last))).weaken
    (by omega) (by omega)

def Within (b o : Nat) (t : MachineState) :=
  ∃ z, Handoff t z ∧ b + blocks z ≤ 499864 ∧ o + phi z ≤ 4197830338

def Fits (b o total : Nat) (t : MachineState) :=
  ∃ z, Handoff t z ∧ b + blocks z ≤ 499864 ∧ o + phi z + 190000000 ≤ total

theorem join {total : Nat} {post : MachineState → Prop} (run : FixedSegment image h post s b o)
    (hb : b ≤ 609051) (ho : o ≤ total)
    (handoff : ∀ t, post t → Fits b o total t) :
    FixedSegment image h done s 609051 total := by
  refine (run.bind (b' := 609051-b) (o' := total-o) ?_).weaken (by omega) (by omega)
  intro t out
  obtain ⟨z,a,blocksLeft,ordinaryLeft⟩ := handoff t out
  exact (a.tail h).weaken (by omega) (by omega)

theorem Within.fits (w : Within b o t) : Fits b o 4408522852 t := by
  obtain ⟨z,a,blocksLeft,ordinaryLeft⟩ := w
  exact ⟨z,a,blocksLeft,by omega⟩

#print axioms Handoff.tail
#print axioms join
#print axioms Within.fits
end Alias29.U2752.SignerLog.HT3Return.Low
