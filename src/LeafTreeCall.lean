import LeafTreeRun
import TopCall2752

/-! From the keygen loader or signer tree call through setup of
the first packet after the 412 leaves. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

def caller : Mode → Word | .keygen => 0x1148 | .sign => 0x5808

variable {m : Mode} {s t : MachineState} {h : Hash} {seed : BitVec 128}
  {ra sp : Word}

structure AtPorts (m : Mode) (h : Hash) (seed : BitVec 128) (ra sp : Word)
    (t : MachineState) : Prop where
  pc : t.pc = caller m + 0x34
  stack : t.getReg .x2 = sp
  saved : t.getMem 0xb2000 = ra
  tree : t.getMem 0xb2008 = 0
  index : t.getReg .x8 = 0
  packet : t.getMem 0x2008 = 0
  trace : ∃ a b, Returned m h seed a b ∧ TopCall.Ports (caller m) b t

private theorem setup (result : Returned m h seed s t)
    (link : s.getReg .x1 = caller m + 0x10) (stack : s.getReg .x2 = sp)
    (saved : s.getMem 0xb2000 = ra) (index : s.getMem 0xb2008 = 0) :
    ∃ u, Steps m.image t 9 9 u ∧ AtPorts m h seed ra sp u := by
  have code : TopCall.Code m.image (caller m) := by
    cases m with
    | keygen => exact TopCall.keygen
    | sign => exact TopCall.signer
  have pc : t.pc = caller m + 0x10 := by rw [result.pc, link]; cases m <;> rfl
  obtain ⟨u,run,p⟩ := code.ports pc
  have zero := result.saved.2.trans index
  exact ⟨u,run,p.pc,(p.regs _ (by decide)).trans (result.stack.trans stack),
    (p.frame _ (by decide) (by decide)).trans (result.saved.1.trans saved),
    (p.frame _ (by decide) (by decide)).trans zero, p.index.trans zero,
    p.packet.trans zero,s,t,result,p⟩

theorem AtPorts.written (q : AtPorts m h seed ra sp t) (f : Nat) (hf : f < 412) :
    Written m h t (f/12) (f%12) := by
  obtain ⟨_,_,result,p⟩ := q.trace
  obtain ⟨a,b,out,copy⟩ := result.written f hf
  refine ⟨a,b,out,fun i hi => ?_⟩
  have eq : 12*(f/12)+f%12 = f := by omega
  rw [eq] at copy ⊢
  refine (p.frame _ ?_ ?_).trans (copy i hi)
  all_goals
    apply ne_of_apply_ne BitVec.toNat
    rw [BitVec.toNat_add, triples_nat hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (show 8*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  · change 0x80000 + 72*f + 8*i ≠ 0xb2010
    omega
  · change 0x80000 + 72*f + 8*i ≠ 0x2008
    omega

/-- The actual initial keygen state, with no register or memory premises. -/
theorem keygen (sg vf : Image) (sk : SecretKey) (h : Hash) :
    let s := initialState (submission Keygen.Image2752.image sg vf) .keygen sk
    ∃ t, Runs .keygen h s t 29215308 87035337 380723 ∧
      AtPorts .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t := by
  obtain ⟨u,v,first,inv,out,saved,index,zero⟩ := TopCall.keygen_leaves sg vf sk
  obtain ⟨w,all,done⟩ := tree .keygen out.pc zero (out.seed inv.key) h
  obtain ⟨t,last,p⟩ := setup done out.ra ((out.regs _ (by decide)).trans inv.sp) saved index
  exact ⟨t,join (join (steps (m := .keygen) first) all) (steps last),p⟩

/-- Signer tree call with the tree number, key buffer and PC supplied. -/
theorem signer {sk : SecretKey} (pc : s.pc = 0x5808) (zero : s.getReg .x11 = 0)
    (key : readBuffer s 0 32 = sk) (h : Hash) :
    ∃ t, Runs .sign h s t 31165296 88986561 380723 ∧
      AtPorts .sign h (sk.extractLsb' 128 128) (s.getReg .x1) (s.getReg .x2) t := by
  obtain ⟨v,first,out⟩ := TopCall.signer.call pc
  obtain ⟨w,all,done⟩ := tree .sign out.pc ((out.regs _ (by decide)).trans zero) (out.seed key) h
  obtain ⟨t,last,p⟩ := setup done out.ra (out.regs _ (by decide)) out.saved (out.index.trans zero)
  exact ⟨t,join (join (steps (m := .sign) first) all) (steps last),p⟩

end Alias29.U2752.LeafAll
