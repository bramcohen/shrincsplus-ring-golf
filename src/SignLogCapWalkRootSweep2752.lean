import SignLogCapWalkRootOrient2752
import SignLogCapLowerSuffix2752
import SignLogCapRootWindow2752

/-! The owner root sweep (CERT.8.2.3.3 of docs/reduction/Carbon3OwnerWalkLive.md).
In the capped image, word 38 of each owner seek is a call into the bucket
scan at 0x3c18. From the root at `loc l.seek 38`, the scan either exhausts
the selected chain and the root advances one half-step back to `l.seek`
(at most 18 cycles), or it meets the next partner, saves the cursor and
orients the pair into `x17`/`x18` at the offer entry `l.base` (at most 19
cycles). A port of OnScan.hit in SignLogCapLowerHit2752 to the owner root
`0x101040`.

Hypotheses: none. Every premise is a machine fact supplied by the cut
being left (cuts 7b and 7c). -/
namespace Alias29.U2752.LogCap.OwnerWalk.RootSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open SignerLog (image)
open Signer.Scan.Stores.OwnerOffer (Tree)
open TopSeek (loc)
open LogHeads.FreshDraw (RootState RootFresh advance_half_step)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Tree} {s t : MachineState} {step : Nat} {live : Word → Prop}
  {xs : List Word} {d : Word}

/-- The state entering the bucket scan from the owner root. -/
def enter (l : Tree) (s : MachineState) : MachineState :=
  (s.setReg .x1 (loc l.seek 38 + 4)).setPC 0x3c18

private def opcode : Tree → BitVec 32
  | .four => 0xbe8fc0ef
  | .five => 0xc05fb0ef
  | .six => 0xba0fb0ef

theorem scan_call (pc : s.pc = loc l.seek 38) : Steps image s 1 1 (enter l s) := by
  have site : CodeAt image (loc l.seek 38) [opcode l] := by
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  refine LogHeads.Append.one (m := .jal .x1 (0x3c18 - loc l.seek 38))
    (CodeAt.fetch_at site 0 _ rfl s (by rw [pc]; exact (BitVec.add_zero _).symm)) ?_ ?_ ?_
  · cases l <;> rfl
  · cases l <;> rfl
  · rw [Micro.exec,pc]
    cases l <;> rfl

theorem seek_eq (l : Tree) : (LogHeads.Bucket.Site.owner l).seek = l.seek := by
  cases l <;> rfl

theorem advance_pc (l : Tree) : (loc l.seek 38 + 4 + 48) &&& ~~~1#64 = loc l.seek 51 := by
  cases l <;> decide

theorem pair_pc (l : Tree) : (loc l.seek 38 + 4 + 20) &&& ~~~1#64 = RootOrient.pairPC l := by
  cases l <;> decide

theorem RootState.keep (st : RootState s 0x101040 step) (x6 : t.getReg .x6 = s.getReg .x6)
    (x7 : t.getReg .x7 = s.getReg .x7) (mem : t.mem = s.mem) : RootState t 0x101040 step := by
  have w (off : Nat) : TopSeek.word t 0x101040 off = TopSeek.word s 0x101040 off := by
    unfold TopSeek.word
    rw [MachineState.getMem,MachineState.getMem,mem]
  exact ⟨st.layout,st.stepLt,x6.trans st.rootReg,x7.trans st.lazyMode,
    (w 16).trans st.leftPtr,(congrArg BitVec.toNat (w 24)).trans st.stepVal⟩

theorem root_write (st : RootState s 0x101040 step)
    (ref : t.getReg .x6 = 0x101040) (mode : t.getReg .x7 = 0)
    (v : BitVec 32) (mem : t.mem = (s.setWord32 0x10105c v).mem) :
    RootState t 0x101040 step := by
  have word (off : ℕ) (valid : accessValid (0x101040 + BitVec.ofNat 64 off) 4 = true)
      (ne : (0x10105c : Word) ≠ 0x101040 + BitVec.ofNat 64 off) :
      TopSeek.word t 0x101040 off = TopSeek.word s 0x101040 off := by
    rw [TopSeek.word_eq_getWord32 (by decide),TopSeek.word_eq_getWord32 (by decide)]
    have eq := LogHeads.Append.other_link (s := s) (by decide) valid ne v
    simp only [LogHeads.Append.pointer,WordMem.getWord32_eq,MachineState.getMem,mem] at eq ⊢
    exact eq
  exact ⟨st.layout,st.stepLt,ref,mode,(word 16 (by decide) (by decide)).trans st.leftPtr,
    (congrArg BitVec.toNat (word 24 (by decide) (by decide))).trans st.stepVal⟩

/-- The pair registers after the orient: the drawn record `x20` and the partner `y`,
ordered by the side bit `x14`. -/
def Placed (t : MachineState) (side x y : Word) : Prop :=
  (side = 0 → t.getReg .x17 = x ∧ t.getReg .x18 = y) ∧
  (side ≠ 0 → t.getReg .x17 = y ∧ t.getReg .x18 = x)

theorem sweep (pc : s.pc = loc l.seek 38) (st : RootState s 0x101040 step)
    (atRoot : s.getReg .x4 = 0x101040) (index : s.getReg .x13 = BitVec.ofNat 64 step)
    (next : step + 1 < 2^32)
    (valid : accessValid (s.getReg .x20 + 24) 4 = true)
    (limit : saved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true)
    (suf : Suffix s live xs d)
    (apart : ∀ x, live x → (0x10105c : Word) ≠ x+28)
    (fits : ∀ x, live x → ((x+28).truncate 32).zeroExtend 64 = x+28)
    (nz : ∀ x, live x → x+28 ≠ 0) :
    (xs = [] ∧ ∃ t n, Steps image s n n t ∧ n ≤ 18 ∧ t.pc = l.seek ∧
      RootFresh t 0x101040 (step+1) ∧ t.getReg .x13 = BitVec.ofNat 64 (step+1) ∧
      (∀ a, a ≠ 0x101040 + 24 → t.getMem a = s.getMem a) ∧
      (∀ z : Reg, z ∉ [.x1,.x16,.x21,.x23] → z ∉ TopSeek.scratch → t.getReg z = s.getReg z)) ∨
    (∃ x ys, xs = x::ys ∧ live x ∧ ∃ t n, Steps image s n n t ∧ n ≤ 19 ∧ t.pc = l.base ∧
      RootState t 0x101040 step ∧ t.getReg .x4 = 0x101040 ∧
      Placed t (s.getReg .x14) (s.getReg .x20) x ∧ Held t live ys d ∧
      t.mem = (s.setWord32 0x10105c ((x+28).truncate 32)).mem ∧
      ∀ z : Reg, z ∉ [.x1,.x16,.x17,.x18,.x21,.x23] → t.getReg z = s.getReg z) := by
  let v := enter l s
  have call : Steps image s 1 1 v := scan_call pc
  have curV : cur v = 0x10105c := by
    change s.getReg .x4 + 28 = _
    rw [atRoot]; rfl
  have ready : LogHeads.Scan.Ready v := by
    refine ⟨rfl,valid,atRoot.trans st.rootReg.symm,?_,limit⟩
    rw [curV]; decide
  have sufV : Suffix v live xs d := ⟨suf.chain.keep rfl,suf.used⟩
  obtain ⟨u,n,run,cost,out,result⟩ :=
    sufV.step ready (fun x hx => by rw [curV]; exact apart x hx) fits nz
  have keepReg (z : Reg) (hz : z ∉ LogHeads.Scan.scratch) (h1 : z ≠ .x1) :
      u.getReg z = s.getReg z := by
    rw [out.regs z hz]
    change (s.setReg .x1 _).getReg z = _
    cases z <;> first | exact absurd rfl h1 | rfl
  have x4 : u.getReg .x4 = 0x101040 := (keepReg .x4 (by decide) (by decide)).trans atRoot
  have x6 : u.getReg .x6 = s.getReg .x6 := keepReg .x6 (by decide) (by decide)
  have x7 : u.getReg .x7 = s.getReg .x7 := keepReg .x7 (by decide) (by decide)
  rcases result with ⟨empty,upc,umem⟩|⟨x,ys,eq,hx,upc,reg,umem,_,held⟩
  · refine .inl ⟨empty,?_⟩
    have upc' : u.pc = loc (LogHeads.Bucket.Site.owner l).seek 51 := by
      rw [upc,seek_eq]; exact advance_pc l
    have ust : RootState u 0x101040 step := RootState.keep st x6 x7 umem
    obtain ⟨t,adv,tpc,fresh,tix,tregs,_,tmem⟩ :=
      advance_half_step (LogHeads.Bucket.Site.rootWindow (.owner l)) upc' ust x4
        ((keepReg .x13 (by decide) (by decide)).trans index) next
    refine ⟨t,_,(call.trans run).trans adv,by omega,tpc.trans (seek_eq l),fresh,tix,?_,?_⟩
    · intro a ha
      rw [tmem a ha]
      exact congrFun umem a
    · intro z hz hs
      rw [tregs z hs]
      cases z <;> first | exact absurd (by decide) hz | (apply keepReg <;> decide)
  · refine .inr ⟨x,ys,eq,hx,?_⟩
    have upc' : u.pc = RootOrient.pairPC l := by rw [upc]; exact pair_pc l
    have root : u.getReg .x4 = u.getReg .x6 := x4.trans (x6.trans st.rootReg).symm
    have side : u.getReg .x14 = s.getReg .x14 := keepReg .x14 (by decide) (by decide)
    have x20 : u.getReg .x20 = s.getReg .x20 := keepReg .x20 (by decide) (by decide)
    rw [curV] at umem
    have common (a b : Word) (fin : Steps image u 5 5 (RootOrient.placed l u a b))
        (pl : Placed (RootOrient.placed l u a b) (s.getReg .x14) (s.getReg .x20) x) :
        ∃ t n, Steps image s n n t ∧ n ≤ 19 ∧ t.pc = l.base ∧
          RootState t 0x101040 step ∧ t.getReg .x4 = 0x101040 ∧
          Placed t (s.getReg .x14) (s.getReg .x20) x ∧ Held t live ys d ∧
          t.mem = (s.setWord32 0x10105c ((x+28).truncate 32)).mem ∧
          ∀ z : Reg, z ∉ [.x1,.x16,.x17,.x18,.x21,.x23] → t.getReg z = s.getReg z := by
      have write : (RootOrient.placed l u a b).mem =
          (s.setWord32 0x10105c ((x+28).truncate 32)).mem := umem
      refine ⟨_,_,(call.trans run).trans fin,by omega,rfl,
        root_write st ((x6.trans st.rootReg)) (x7.trans st.lazyMode) _ write,x4,pl,
        held.frame rfl (fun _ _ => rfl),write,?_⟩
      have e (z : Reg) (h1 : z ≠ .x17) (h2 : z ≠ .x18) :
          (RootOrient.placed l u a b).getReg z = u.getReg z := by
        cases z <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl
      intro z hz
      cases z <;> first | exact absurd (by decide) hz |
        (rw [e] <;> first | decide | (apply keepReg <;> decide))
    by_cases zero : s.getReg .x14 = 0
    · refine common _ _ (RootOrient.left upc' root reg (side.trans zero)) ⟨fun _ => ?_,fun h => absurd zero h⟩
      exact ⟨x20,rfl⟩
    · refine common _ _ (RootOrient.right upc' root reg (fun e => zero (side.symm.trans e)))
        ⟨fun h => absurd h zero,fun _ => ?_⟩
      exact ⟨rfl,x20⟩

#print axioms scan_call
#print axioms RootState.keep
#print axioms root_write
#print axioms sweep
end Alias29.U2752.LogCap.OwnerWalk.RootSweep
