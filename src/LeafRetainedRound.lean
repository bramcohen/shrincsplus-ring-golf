import LeafRetained

/-! Stop on the live registers at each signer mark, then execute
through the plain or absorbing HASH path to the next mark. -/

namespace Alias29.U2752.Retained
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery_blocks)
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {s t : MachineState} {f d k : Nat} {h : Hash}

def extra (d k : Nat) :=
  if a : 13 ≤ d ∧ d < 22 then Fold.steps ⟨d-13,by omega⟩ k else 0

def price (d k : Nat) := 27 + extra d k

theorem ordinary {n c : Nat} (a : Steps Signer.image s n c t) : Trace h s t n :=
  ⟨c,0,LeafAll.steps a⟩

private theorem route (pc : s.pc = Mode.sign.test + 4) (hd : d < 22)
    (hk : k < LeafMark.last d) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (step : s.getReg .x29 = BitVec.ofNat 64 k) (dst : s.getReg .x10 = 0x2000)
    (base : s.getReg .x28 = 0x6000) (h : Hash) :
    ∃ t, Trace h s t (2 + extra d k) ∧ t.pc = Mode.sign.header ∧
      RegsPreserved Fold.changed s t ∧ ∀ a, Bank a → t.getMem a = s.getMem a := by
  obtain ⟨u,su,atU,regs,mem⟩ := select_run (m := .sign) pc digit hd
  by_cases small : d < 13
  · rw [if_pos small] at atU
    rw [extra, dif_neg (by omega)]
    exact ⟨_,ordinary su,atU,regs.mono (by decide),fun a _ => mem a⟩
  · rw [if_neg small] at atU
    let i : Fin 9 := ⟨d-13,by omega⟩
    have ix : 13+i.val = d := by change 13+(d-13) = d; omega
    have limit : k < 42 := by unfold LeafMark.last at hk; split at hk <;> omega
    obtain ⟨t,ut,atT,pair⟩ := Fold.select_pair i limit atU
      (by rw [ix,regs _ (by decide),digit]) ((regs _ (by decide)).trans step)
      ((regs _ (by decide)).trans dst) ((regs _ (by decide)).trans base)
    rw [extra,dif_pos (show 13 ≤ d ∧ d < 22 by omega)]
    refine ⟨t,ordinary (su.trans ut),atT,regs.trans pair.regs (by decide) (by decide),?_⟩
    intro a ha
    have far := ha.1
    exact (pair.frame a (by omega)).trans (mem a)

private theorem hash_step (pc : s.pc = Mode.sign.header) (p : Ports s) (h : Hash) :
    ∃ t, Trace h s t 19 ∧ t.pc = Mode.sign.mark ∧
      t.getReg .x29 = s.getReg .x29 + 1 ∧ RegsPreserved scratch s t ∧
      ∀ a, Bank a → t.getMem a = s.getMem a := by
  obtain ⟨u,su,pu,op,ports,valid,query,regs,mem⟩ := header_tree pc p
  have blocks : (hashInput u).blocks = 1 := by rw [query,mkQuery_blocks]
  have call : Trace h u (writeHash u (h (hashInput u))) 1 := by
    refine ⟨ORACLE_QUERY_RISCV_CYCLES,1,?_⟩
    intro fuel
    rw [execute_hash fuel op ports.mode valid,evalWithAnswerFn_bind,evalWithAnswerFn_map,
      blocks,Nat.mul_one]
    rfl
  obtain ⟨t,ut,pt,step,_,rt,mt⟩ := answer_run pu ports (h (hashInput u))
  refine ⟨t,((ordinary su).trans call).trans (ordinary ut),pt,?_,
    regs.trans rt (by decide) (by decide),?_⟩
  · rw [step,regs _ (by decide)]
  · intro a ha
    have far := ha.1
    exact (mt a (by omega)).trans (mem a (by omega))

theorem round (ready : Ready .sign s f d k) (hf : f < 412) (hd : d < 22)
    (hk : k < LeafMark.last d) (h : Hash) :
    ∃ t, Ready .sign t f d (k+1) ∧
      Range h s t (LeafMark.index f d k) (LeafMark.index f d (k+1)) (price d k) := by
  obtain ⟨b,sb,pc,ptr,rb,e⟩ := mark ready.pc hf hd hk.le ready.step ready.stop ready.ptr
  rw [if_neg hk.ne] at pc
  obtain ⟨u,bu,pu,ru,mu⟩ := route pc hd hk ((rb _ (by decide)).trans ready.digit)
    ((rb _ (by decide)).trans ready.step) ((rb _ (by decide)).trans ready.ports.input)
    ((rb _ (by decide)).trans ready.ends) h
  have pre : RegsPreserved [.x6,.x15,.x20,.x21,.x22,.x24] s u :=
    rb.trans ru (by decide) (by decide)
  have ports : Ports u := ⟨(pre _ (by decide)).trans ready.ports.mode,
    (pre _ (by decide)).trans ready.ports.input,(pre _ (by decide)).trans ready.ports.len,
    (pre _ (by decide)).trans ready.ports.output,(pre _ (by decide)).trans ready.ports.radix⟩
  obtain ⟨t,ut,pt,step,rt,mt⟩ := hash_step pu ports h
  have keep : RegsPreserved Fold.modified s t := pre.trans rt (by decide) (by decide)
  refine ⟨t, ⟨pt, ⟨(keep _ (by decide)).trans ready.ports.mode,
    (keep _ (by decide)).trans ready.ports.input,(keep _ (by decide)).trans ready.ports.len,
    (keep _ (by decide)).trans ready.ports.output,(keep _ (by decide)).trans ready.ports.radix⟩,
    (keep _ (by decide)).trans ready.ends,?_,?_,(keep _ (by decide)).trans ready.stop,?_⟩,?_⟩
  · rw [rt _ (by decide),pre _ (by decide),ready.digit]
  · rw [step,pre _ (by decide),ready.step,BitVec.ofNat_add]
    rfl
  · intro sign
    rw [rt _ (by decide),rt _ (by decide),ru _ (by decide),ru _ (by decide)]
    exact ptr sign
  · have a := save ready hf hd hk.le (ordinary (h := h) sb) e
    have b := skip (bu.trans ut) a.bound (fun p hp => (mt p hp).trans (mu p hp))
    exact (a.trans b).cast rfl rfl (by unfold price; change 6 + (2 + extra d k + 19) = _; omega)

end Alias29.U2752.Retained
