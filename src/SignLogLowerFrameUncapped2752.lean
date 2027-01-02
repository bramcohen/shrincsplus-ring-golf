import SignLogLowerCall2752
import SignLogAppend2752
import SignLogRefusalRetry2752
import SignRouteTree
import LowerLeafRanges

/-! The leaf call on the log signer preserves the position, both bitmap
regions and all 27 log words. The frame used here is the same one used
for the later offer callbacks. It deliberately excludes the refusal counter. -/

namespace Alias29.U2752.SignerLog.TreeCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2752.Loop (History)
open Alias29.U2752.Signer.Scan
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route.LowerCall
open LowerLeaf.All (Fixed Protected)
set_option autoImplicit false
set_option maxRecDepth 12000

variable {l : Layer} {s a u t : MachineState} {fs : History Place}

/-- This conversion also works after later pieces of the search whenever
the original lower-call frame has been proved. -/
theorem history (f : Preserved s t) (q : Word) (hq : Refusal.Region q) :
    t.getMem q = s.getMem q := by
  apply f
  right; right; left
  rcases hq with h | h | ⟨i,hi,rfl⟩
  · omega
  · omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

theorem log (f : Preserved s t) (h : Keys.LogInv fs s) : Keys.LogInv fs t :=
  h.frame fun i hi => history f _ (.inr (.inr ⟨i,hi,rfl⟩))

theorem bitmap (f : Preserved s t) (h : Bitmap.inv fs (Bitmap.mem s)) :
    Bitmap.inv fs (Bitmap.mem t) := by
  apply Bitmap.preserve h
  intro q hq
  exact history f q (hq.elim Or.inl (fun x => Or.inr (Or.inl x)))

theorem position (f : Preserved s t) : t.getMem 4320 = s.getMem 4320 :=
  f _ (by unfold Safe; decide)

/-- The builder returns through x1 with the low bit cleared. -/
theorem returned (e : LowerFrames.Leaf l (resultPC l) s a)
    (pc : u.pc = a.getReg .x1 &&& ~~~1#64) (sp : u.getReg .x2 = a.getReg .x2)
    (fixed : Fixed a u) : LeafReturn l a u := by
  refine ⟨?_,sp,fixed _ (by unfold Protected; decide),fixed _ (by unfold Protected; decide),
    fixed _ (.inl (by decide)),?_⟩
  · rw [pc,e.ret]
    cases l <;> decide
  · intro x hx
    apply fixed
    unfold Safe at hx
    unfold Protected
    omega

theorem Ports.slots_eq (p : Ports l u t) : slots t = (offers l).toNat := by
  change (extractWord32 (t.getMem 0xb2010) 0).toNat = _
  rw [p.count,LowerFrames.low,(WordMem.extractWord32_replaceWord32_same _ _).1]
  cases l <;> decide

/-- The search has its inputs but the heap is not yet initialized. -/
structure Started (l : Layer) (s u t : MachineState) : Prop where
  setup : Ports l u t
  stack : t.getReg .x2 = s.getReg .x2
  link : t.getMem 0xb2000 = resultPC l
  saved : t.getMem 0xb2008 = s.getReg .x11
  index : t.getMem 0x2008 = s.getReg .x11
  pad : t.getMem 0x18f8 = s.getMem 0x18f8
  frame : Preserved s t

theorem Started.env (out : Started l s u t) (sp : s.getReg .x2 = 0x18d0)
    (tab : allCounts (Bitmap.mem s)) : Environment l t :=
  ⟨out.stack.trans sp,out.link,out.frame.counts tab⟩

/-- The ten instructions after the leaf builder charge no extra HASH.
Keep the connection to the original caller, including its x11 tree index. -/
theorem start (e : LowerFrames.Leaf l (resultPC l) s a) (back : LeafReturn l a u) :
    ∃ t, Steps image u 10 10 t ∧ Started l s u t := by
  obtain ⟨t,steps,p⟩ := ports back.pc
  have preserve : Preserved u t := by
    intro q safe
    apply p.mem <;> rintro rfl <;> exact absurd safe (by unfold Safe; decide)
  have idx := back.index.trans e.index
  exact ⟨t,steps,p,(p.kept _ (by decide)).trans (back.base.trans (e.kept _ (by decide))),
    (p.mem _ (by decide) (by decide)).trans (back.link.trans e.saved),
    (p.mem _ (by decide) (by decide)).trans idx,p.index.trans idx,
    (p.mem _ (by decide) (by decide)).trans (back.pad.trans (e.mem _ (by decide) (by decide))),
    ((prologue e).trans back.frame).trans preserve⟩

#print axioms history
#print axioms log
#print axioms bitmap
#print axioms position
#print axioms returned
#print axioms Ports.slots_eq
#print axioms Started.env
#print axioms start
end Alias29.U2752.SignerLog.TreeCall
