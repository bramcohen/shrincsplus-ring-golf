import SignOwnerHeapAppend

/-! Use the installed inventory at any first-pass owner seek. A child
descent or scan preserves every list length. Returning rows use actual
counts to supply the loaded records and the child's parent link. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
open Lazy (source peer count)

structure Active (h : Height) (s : MachineState) (c : Nat → Nat) : Prop
    extends Inventory h s c where
  base : s.getReg .x2 = 0x18d0
  root : s.getReg .x6 = 0x101040
  pass : s.getReg .x7 = 0
  ports : TopHash.Ports s

theorem Active.kept (v : Active h s c) (a : Kept s t) : Active h t c :=
  ⟨v.toInventory.kept a.mem,(a.regs _ (by decide)).trans v.base,(a.regs _ (by decide)).trans v.root,
    (a.regs _ (by decide)).trans v.pass,⟨(a.regs _ (by decide)).trans v.ports.mode,
      (a.regs _ (by decide)).trans v.ports.src,(a.regs _ (by decide)).trans v.ports.bytes,
      (a.regs _ (by decide)).trans v.ports.dst,(a.regs _ (by decide)).trans v.ports.radix⟩⟩

theorem Active.changed (v : Active h s c) (lo : 1 ≤ j) (hi : j < 2*h.count)
    (a : Lazy.Change s t j) : Active h t c :=
  ⟨v.same lo hi a.mem,(a.regs _ (by decide)).trans v.base,(a.regs _ (by decide)).trans v.root,
    (a.regs _ (by decide)).trans v.pass,a.ports v.ports⟩

theorem Active.node (v : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (step : (word s (framePtr j) 24).toNat = n) : Lazy.Parent s j n :=
  ⟨lo,lt_of_lt_of_le hi (width h).2,v.root,v.pass,(v.cells j lo (by omega)).inner hi,step⟩

theorem Active.descend (v : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j) (room : Lazy.openAt s j)
    (step : (word s (framePtr j) 24).toNat = n) (fresh : word s (framePtr j) 28 = 0) :
    ∃ t, Steps image s (Lazy.tests j+12) (Lazy.tests j+12) t ∧ t.pc = h.seek ∧
      t.getReg .x4 = framePtr (source j n) ∧ Kept s t ∧ Active h t c ∧
      word t (framePtr (source j n)) 20 = framePtr j := by
  obtain ⟨t,run,next,node,keep⟩ := (v.node lo hi step).descend pc ptr room fresh
  have active := v.kept keep
  have back := (active.cells (source j n) (by unfold source; omega) (by unfold source; omega)).parent
  rw [show source j n / 2 = j by unfold source; omega] at back
  exact ⟨_,run,next,node,keep,active,back⟩

theorem Active.full (v : Active h s c) (lo : 1 < j) (hi : j < 2*h.count)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j)
    (done : limitAt s j ≤ endAt s j) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = loc h.seek 150 ∧
      t.getReg .x4 = framePtr j ∧ Kept s t ∧ Active h t c ∧ endAt t j = limitAt t j := by
  have high := (width h).2
  obtain ⟨t,run,next,node,keep⟩ := Lazy.full_seek pc ptr v.root lo (by omega) done
  refine ⟨_,run,next,node,keep,v.kept keep,?_⟩
  have eq := Nat.le_antisymm (v.cells j (by omega) hi).size done
  rw [endAt,limitAt,word,word,MachineState.getMem,MachineState.getMem,keep.mem]
  exact eq

def Available (c : Nat → Nat) (j n : Nat) :=
  n/2+1 ≤ c (source j n) ∧ count n ≤ c (peer j n)

theorem Active.row (v : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (step : (word s (framePtr j) 24).toNat = n) (ready : Available c j n)
    (seen : k ≤ count n) : Lazy.Row s j n k :=
  ⟨v.node lo hi step,
    (v.cells (source j n) (by unfold source; omega) (by unfold source; omega)).records ready.1,
    (v.cells (peer j n) (by unfold peer; omega) (by unfold peer; omega)).records ready.2,seen⟩

structure Scanned (h : Height) (s t : MachineState) (c : Nat → Nat)
    (j n k cost : Nat) : Prop where
  row : Lazy.Row s j n k
  result : Lazy.Result h s t j n k cost
  after : Active h t c

theorem Active.resume (v : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (pc : s.pc = loc h.seek 18) (ptr : s.getReg .x4 = framePtr (source j n))
    (step : (word s (framePtr j) 24).toNat = n) (ready : Available c j n) :
    ∃ t r, Steps image s (16+r) (16+r) t ∧ Scanned h s t c j n 0 r := by
  have row := v.row lo hi step ready (Nat.zero_le _)
  have back := (v.cells (source j n) (by unfold source; omega) (by unfold source; omega)).parent
  rw [show source j n / 2 = j by unfold source; omega] at back
  obtain ⟨t,r,run,out⟩ := row.resume pc ptr back
  exact ⟨_,_,run,row,out,v.changed lo (by omega) out.change⟩

theorem Active.restart (v : Active h s c) (lo : 1 ≤ j) (hi : j < h.count)
    (pc : s.pc = h.seek) (ptr : s.getReg .x4 = framePtr j) (room : Lazy.openAt s j)
    (step : (word s (framePtr j) 24).toNat = n) (ready : Available c j n)
    (seen : k ≤ count n) (saved : word s (framePtr j) 28 = Lazy.partner s j n k) :
    ∃ t r, Steps image s (Lazy.tests j+19+r) (Lazy.tests j+19+r) t ∧ Scanned h s t c j n k r := by
  have row := v.row lo hi step ready seen
  obtain ⟨t,r,run,out⟩ := row.restart pc ptr room saved
  exact ⟨_,_,run,row,out,v.changed lo (by omega) out.change⟩

#print axioms Active.descend
#print axioms Active.full
#print axioms Active.resume
#print axioms Active.restart
end Alias29.U2752.Signer.Scan.Stores.Owner.Heap
