import SignLogScanBanks2752
import SignLogExitLink2752
import SignLogSkip2752
import SignLogPaid2752
import SignFirstScan
import SignLogCapFailure2752

/-! Banked refinements of IndexedFirst, IndexedSkip and IndexedFailure.
The log update is disjoint from the retained marks, including on reentry.

Open goal after the indexed traversal lands, with the paid progress premise
strengthened to return TopBank at the failure site.

ScanB.issue_fuel (loaded : Loop.Loaded entry m)
    (paid : PaidProgressB entry tree h mark V)
    (d : ScanB entry tree h mark fs i j s) (ok : Issues entry h m mark V n i j fs) :
    Succeeds SignerLog.image h s (reserve i j)

Use direct_exact and marked_exact for skips and failure_exact after a paid
failure. The first resume also returns a full frame for startup consumers. -/
namespace Alias29.U2752.LogCap.Banks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Signer.Scan (FirstResume Frame Advanced restored)
open SignerLog.Scan (ExitLink Both logInv_nil FailureAt')
open SignerLog.Scan.TargetStages.Retry.A5 (ScanB TopBank BankFrame)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

theorem first_exact {entry tree s : MachineState} {h : Hash} {mark : Mark}
    (installed : Windows SignerLog.image) (bank : TopBank s)
    (d : FirstResume entry h mark s) (zero : s.getMem SignerLog.Log.LOG = 0)
    (counts : Signer.Scan.allCounts (Signer.Scan.Bitmap.mem s))
    (path : Signer.Scan.SavedPath.Data tree s)
    (high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x)
    (seed : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = entry.getMem x)
    (stored : StoredRoot tree s mark) (pads : PadZero s) :
    ∃ t, ExitLink SignerLog.image h s t 33 ∧ ScanB entry tree h mark [] 0 0 t ∧ BankFrame s t := by
  have paid : (s.getMem 0x18d8).toNat = 0 := by rw [d.paid]; rfl
  have run := resume_steps installed d.pc d.state (i := 0) (j := 0)
    (by decide) (by decide) d.index paid
  have data : Carry entry tree h mark s := ⟨d.saved,d.table,d.tokens,path,high,seed,counts,stored,pads⟩
  have both : Both [] s := ⟨d.bitmap,logInv_nil zero⟩
  let u := (restored (resumed s)).setPC (guardPC 0 0)
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) :
      u.getMem x = s.getMem x := Signer.Scan.resumed_mem s 0 x hx
  have b : Carry entry tree h mark u :=
    data.transfer fun x hx => keep x (by have := hx.away; omega)
  have bound : u.getReg .x26 = limit 0 :=
    returned_limit (s := called s) d.state paid (by decide)
  have active : Active 0 0 := by decide
  have init : ScanAt entry tree h mark [] 0 0 u := by
    refine ⟨active,le_rfl,rfl,?_,?_,?_,?_,bound,?_,rfl,?_,
      ⟨d.state,rfl,rfl,rfl,rfl,rfl,rfl,rfl,b.table,b.tokens⟩,b⟩
    · have msg := d.saved.message
      exact ⟨rfl,msg 48 (by decide),msg 56 (by decide),msg 64 (by decide),msg 72 (by decide),rfl⟩
    · change s.getMem (s.getReg .x2 + 16) = _
      rw [d.state]
      exact d.saved.lo
    · change s.getMem (s.getReg .x2 + 24) = _
      rw [d.state]
      exact d.saved.hi
    · change s.getMem (s.getReg .x2) = _
      rw [d.state]
      exact d.index
    · rw [keep _ (by decide)]
      exact paid
    · exact both.frame fun x hx => keep x (.inr (by have := history_band hx; omega))
  have banks : BankFrame s u := fun q lo _ => keep q (.inr (by omega))
  exact ⟨u,ExitLink.steps run,⟨init,banks.top bank⟩,banks⟩

variable {s t entry tree : MachineState} {i j : ℕ} {fs : History Place}
    {h : Hash} {mark : Mark} {a : BitVec 256}

theorem again_exact (d : ScanB entry tree h mark fs i j s)
    (ix : t.getReg .x25 = BitVec.ofNat 64 (i+1))
    (frame : Frame s (t.setReg .x25 (s.getReg .x25))) :
    Active (i+1) j → ScanB entry tree h mark fs (i+1) j (t.setPC (guardPC (i+1) j)) := by
  intro live
  obtain ⟨d,top⟩ := d
  rw [guardPC,if_pos live]
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4192 ≤ x.toNat) :
      (t.setPC 0x1238).getMem x = s.getMem x := by
    apply frame.mem
    refine ⟨?_,?_,hx.imp_left (fun _ => by omega)⟩ <;> rintro rfl <;> exact absurd hx (by decide)
  have banks : BankFrame s (t.setPC 0x1238) := fun q lo _ => keep q (.inr (by omega))
  refine ⟨?_,banks.top top⟩
  have data : Carry entry tree h mark (t.setPC 0x1238) :=
    d.carry.transfer (fun x hx => keep x hx.away)
  have hd := frame.header d.header
  have aim := frame.ready d.target
  refine ⟨live,Nat.le.step d.order,rfl,
    ⟨hd.first,hd.m0,hd.m1,hd.m2,hd.m3,hd.pad⟩,
    (frame.regs .x8 (by decide)).trans d.lo,(frame.regs .x9 (by decide)).trans d.hi,
    ix,(frame.regs .x26 (by decide)).trans d.bound,?_,d.length,?_,
    ⟨aim.state,aim.lut,aim.period,aim.radix,aim.stride,aim.offset,aim.first,aim.second,
      data.table,data.tokens⟩,data⟩
  · rw [keep _ (by decide)]
    exact d.paid
  · exact d.both.frame fun x hx => keep x (.inr (by have := history_band hx; omega))

theorem direct_exact (d : ScanB entry tree h mark fs i j s) (f : Frame s t) :
    Active (i+1) j → ScanB entry tree h mark fs (i+1) j
      ((t.setReg .x25 (BitVec.ofNat 64 (i+1))).setPC (guardPC (i+1) j)) := by
  refine again_exact d (t := t.setReg .x25 (BitVec.ofNat 64 (i+1))) rfl ?_
  refine ⟨?_,f.mem⟩
  intro r hr
  by_cases e : r = .x25
  · subst r; rfl
  · refine Eq.trans ?_ (f.regs r hr)
    cases r <;> first | rfl | exact absurd rfl e

theorem marked_exact (d : ScanB entry tree h mark fs i j s) (adv : Advanced s t i a) :
    Active (i+1) j → ScanB entry tree h mark fs (i+1) j ((restored t).setPC (guardPC (i+1) j)) := by
  refine again_exact d (t := restored t) adv.counter ?_
  refine ⟨?_,adv.outside⟩
  intro r hr
  cases r <;> first | rfl | exact d.1.target.stride.symm | exact d.1.target.offset.symm |
    exact d.1.target.first.symm | (refine Eq.trans ?_ (adv.keep _ ?_); rfl; decide) |
    exact absurd hr (by decide)

theorem failure_exact {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {f : Stage}
    (installed : Windows SignerLog.image) (bank : TopBank s)
    (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    Active (i+1) (j+1) → ∃ u, ExitLink SignerLog.image h s u 50 ∧
      ScanB entry tree h mark ((p,f)::fs) (i+1) (j+1) u := by
  intro more
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
  have slots := slot_more installed.slots pc sp (by rw [paid']; exact more.1)
  have hi : i+1 ≤ 2^25 := by unfold Active at live; omega
  have resume := resume_steps installed (s := atResume t) rfl sp hi more.1 ix' paid'
  rw [guardPC,if_pos more] at resume
  refine ⟨reenter t,(ExitLink.steps (h := h) ((run.trans slots).trans resume)).weaken (by omega),?_⟩
  have banks : BankFrame s t := by
    intro x lo _
    apply mem
    intro bad
    have := history_band bad
    omega
  apply SignerLog.Scan.TargetStages.Retry.A5.ScanB.reenter (banks.top bank)
  exact restored_scan sp ix' paid' more (Nat.succ_le_succ order) (congrArg Nat.succ len) ok data

#print axioms first_exact
#print axioms again_exact
#print axioms direct_exact
#print axioms marked_exact
#print axioms failure_exact
end Alias29.U2752.LogCap.Banks
