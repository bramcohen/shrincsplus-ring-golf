import SignLogA5DeepBlocks2752

/-! See SignLogA5DeepRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height framePtr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

open Alias29.U2752.Signer.Scan.Stores.Owner.Lazy (AtRow Loaded partner count peer drawn record source frame_ne)
open Stores.Owner.LogRows (scanning call_scan)

def linked (h : Height) (s : MachineState) := s.setReg .x1 (h.seek+152+4)

theorem rowLink (h : Height) (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row (linked h s) j n k :=
  ⟨⟨a.low,a.high,a.root,a.pass,a.left,a.step⟩,
    ⟨a.input.low,a.input.align,a.input.formed,a.input.high⟩,
    ⟨a.others.low,a.others.align,a.others.formed,a.others.high⟩,a.seen⟩

private def enter (h : Height) : Walk.Blocks := [(loc h.seek 18,part 18 15)]

private theorem old (h : Height) : Walk.Placed Signer.image (enter h) := by
  cases h <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

private theorem new (h : Height) : Walk.Placed image (enter h) := by
  cases h <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

theorem returning (a : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Parent s j n) (pc : s.pc = loc h.seek 18)
    (child : s.getReg .x4 = framePtr (source j n))
    (link : word s (framePtr (source j n)) 20 = framePtr j) :
    ∃ t, Steps image s 6 6 t ∧ AtRow h s t j n 0 := by
  obtain ⟨t,go,out⟩ := a.returning pc child link
  have ok : Walk.ownerCheck (enter h) 6 s.pc := by rw [pc]; cases h <;> decide +kernel
  exact ⟨t,Walk.ownerSteps (old h) (new h) ok go le_rfl,out⟩

private theorem disp (a : AtRow h s t j n k) (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) :
    displacement t = atByte (32*(n/2)) := by
  have := b.small
  apply BitVec.eq_of_toNat_eq
  rw [displacement,a.step,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,atByte,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2^64 by omega),atByte,BitVec.toNat_ofNat]
  omega

private theorem stopAt (a : AtRow h s t j n k) (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) :
    limit t = partner s j n (count n) := by
  have bit : (atByte (n%2) <<< (5:Nat)) = atByte (32*(n%2)) := by
    rcases show n%2 = 0 ∨ n%2 = 1 by omega with hn|hn <;> rw [hn] <;> rfl
  have addr : startAt t .x8 = TopSeek.first s (framePtr (peer j n)) := by
    rw [startAt,a.other,TopSeek.first,MachineState.getMem,a.mem]; rfl
  rw [limit,addr,disp a b,a.side,bit,partner,show count n = n/2+n%2 by unfold count; omega,
    record_add]
  rfl

def scanned (h : Height) (v : MachineState) :=
  (LogHeads.Scan.tagged (scanning h v)).setPC ((h.seek+152+4) &&& ~~~1#64)

private theorem keptLink (h : Height) (a : Kept s v) : Kept (linked h s) (scanned h v) := by
  refine ⟨?_,a.mem⟩
  intro reg hr
  cases reg <;> first | exact absurd (by decide) hr | rfl | exact a.regs _ hr

private theorem rowRange (a : AtRow h s t j n k) (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) :
    ∃ v, Steps image t 9 9 v ∧ v.pc = loc h.seek 38 ∧ TopSeek.Range t v ∧ batch t = false := by
  obtain ⟨v,test,here,d⟩ := h.site.shared.range a.pc
    (by rw [a.other]; exact b.children.2) (by rw [a.draw]; exact b.children.1)
  have lazy : batch t = false := by rw [batch,a.regs _ (by decide),b.pass]; rfl
  rw [rowCost,lazy] at test
  rw [rowPC,lazy] at here
  have ok : Walk.ownerCheck (enter h) 9 t.pc := by rw [a.pc]; cases h <;> decide +kernel
  have first := Walk.ownerSteps (old h) (new h) ok test le_rfl
  exact ⟨v,first,here,d,lazy⟩

theorem loadRun (a : AtRow h s t j n k) (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s j n k) (deep : 1 < j) :
    ∃ u, Steps image t 13 13 u ∧ Loaded h (linked h s) u j n k := by
  obtain ⟨v,first,here,d,lazy⟩ := rowRange a b
  have dr : v.getReg .x20 = drawn s j n := by
    rw [d.drawPtr,current,disp a b,startAt,a.draw,TopSeek.first,MachineState.getMem,a.mem]
    rfl
  have stop : v.getReg .x22 = partner s j n (count n) := by
    rw [d.stop,clipped,lazy,Bool.false_and,Bool.false_and,if_neg (by decide),stopAt a b]
  have shared := a.toKept.trans d.toKept
  have call := call_scan (h := h) (s := v) here
  have span : Span (v.getReg .x20) 32 := by rw [dr]; exact ⟨b.drawn.align,b.drawn.hi⟩
  have below : v.getReg .x4 ≠ v.getReg .x6 := by
    rw [d.frame,a.ptr,shared.regs _ (by decide),b.root]
    exact frame_ne deep (by have := b.high; omega)
  have last : Steps image (scanning h v) 3 3 (scanned h v) :=
    LogHeads.Scan.deeper LogHeads.Scan.scanSite rfl (span.load 24 (by decide) (by decide)) below
  have key : (scanned h v).getReg .x21 = label s (drawn s j n) := by
    change (v.getWord32 (v.getReg .x20+24)).zeroExtend 64 = _
    rw [← word_eq_getWord32 span.1 v 24,dr,label,word,MachineState.getMem,shared.mem]
    rfl
  have pc : (scanned h v).pc = loc h.seek 39 := by cases h <;> rfl
  exact ⟨_,(first.trans call).trans last,keptLink h shared,pc,d.frame.trans a.ptr,
    d.step.trans a.step,d.side.trans a.side,d.cursor.trans a.cursor,dr,key,stop⟩

/-! See SignLogA5RootStart2752.md. -/
structure AtHead (h : Height) (s u : MachineState) (n : ℕ) : Prop extends Kept s u where
  pc : u.pc = h.seek+152
  ptr : u.getReg .x4 = framePtr 1
  peerPtr : u.getReg .x8 = framePtr (peer 1 n)
  step : u.getReg .x13 = atByte n
  bit : u.getReg .x14 = atByte (n%2)
  addr : u.getReg .x20 = drawn s 1 n
  shift : ((atByte n >>> (1 : Nat)) <<< (5 : Nat)) = atByte (32*(n/2))

theorem rootRange (b : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Row s 1 n 0) (pc : s.pc = loc h.seek 18)
    (child : s.getReg .x4 = framePtr (source 1 n))
    (link : word s (framePtr (source 1 n)) 20 = framePtr 1) :
    ∃ u, Steps image s 15 15 u ∧ AtHead h s u n := by
  obtain ⟨t,back,a⟩ := returning b.toParent pc child link
  obtain ⟨u,run,here,d,_⟩ := rowRange a b
  refine ⟨u,back.trans run,a.toKept.trans d.toKept,here,d.frame.trans a.ptr,
    d.other.trans a.other,d.step.trans a.step,d.side.trans a.side,?_,by simpa only [displacement,a.step] using disp a b⟩
  rw [d.drawPtr,current,disp a b,startAt,a.draw,TopSeek.first,MachineState.getMem,a.mem]
  rfl

#print axioms disp
#print axioms stopAt
#print axioms rowRange
#print axioms rootRange
#print axioms rowLink
#print axioms returning
#print axioms loadRun
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
