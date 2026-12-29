import HT3KeygenSimChain
import HT3MarksStart

/-! Starting from the current group's coefficients, execute one
polynomial evaluation and its full chain. The earlier endpoints, table
and control registers all survive for the next chain. -/

namespace Alias29.U2752.Keygen.LeafSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree LeafMark Signer.HT3Marks
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

open LeafAll (AtChain loopRegs OutsideLoop)

variable {s t u : MachineState} {f d n X : Nat} {es : List Node} {x : Node}

private theorem activate (a : Inputs s f n X) (pos : AtChain .keygen s f n d)
    (hd : d < 22) (ends : Ends s d es)
    (setup : LeafPoly.ChainExit s t (LeafAll.signed .keygen) n) (ready : Ready .keygen t f d 0) :
    HT3Triple.Active t f d 0 es (startOf (coefsOf n X) f d) := by
  refine ⟨ready,⟨setup.hdr.trans (header_eq a.bound hd a.leaf pos.digit),
    (setup.frame _ (by unfold LeafPoly.OutsidePacket; decide)).trans a.tree,
    fun _ => setup.pad,ends.keep hd.le ?_⟩,?_⟩
  · intro p lo _
    exact setup.frame _ (.inr (by omega))
  · have hx : L_MAX * (f%12) + d + 1 < 2^32 := by unfold L_MAX; omega
    have point : LeafPoly.evalPoint s = BitVec.ofNat 64 (L_MAX * (f%12) + d + 1) := by
      rw [LeafPoly.evalPoint,a.offset,pos.digit,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_mul]
      rfl
    have eq := (setup.values a.small a.table pos.ports.radix hx point).2
    simp only [LeafPoly.acc,LeafPoly.encode,Prod.mk.injEq] at eq
    exact nodeRegs_nat (polyAt_lt _ _) eq

/-- The unmodified part of memory includes the completed prefix of
the endpoint array. -/
private def Kept (s u : MachineState) (d : Nat) :=
  ∀ p, Outside .keygen p → (p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) →
    u.getMem p = s.getMem p

private theorem keep (hd : d < 22)
    (setup : LeafPoly.ChainExit s t (LeafAll.signed .keygen) n)
    (done : Complete .keygen t u f d) : Kept s u d := by
  intro p hp far
  have addr := endpoint_nat hd
  have avoid (w : Word) (hw : w.toNat ≤ 16) : p ≠ endpointAddr d + w := by
    apply ne_of_apply_ne BitVec.toNat
    rw [BitVec.toNat_add,addr,Nat.mod_eq_of_lt (by omega)]
    omega
  have out := hp.1
  exact (done.frame p hp (ne_of_apply_ne BitVec.toNat (by omega)) (avoid 8 (by decide))
    (avoid 16 (by decide))).trans (setup.frame _ (by unfold LeafPoly.OutsidePacket; omega))

private theorem extend (ends : Ends s d es) (hd : d < 22) (mem : Kept s u d)
    (last : End u d x) : Ends u (d+1) (es ++ [x]) := by
  have prior : Ends u d es := by
    apply ends.keep hd.le
    intro p lo hi
    exact mem p ⟨.inr (.inl (by omega)),by simp⟩ (.inl hi)
  refine ⟨by rw [List.length_append,prior.length]; rfl,?_⟩
  intro j hj
  rw [List.getD_eq_getElem?_getD]
  by_cases lt : j < d
  · rw [List.getElem?_append_left (by rw [prior.length]; exact lt)]
    rw [← List.getD_eq_getElem?_getD]
    exact prior.get j lt
  · have : j = d := by omega
    subst j
    rw [List.getElem?_append_right (by rw [prior.length]),prior.length,Nat.sub_self]
    exact last

private theorem next_inputs (a : Inputs s f n X) (regs : RegsPreserved loopRegs s u)
    (mem : Kept s u d) : Inputs u f n X := by
  refine ⟨a.bound,a.small,(regs _ (by decide)).trans a.leaf,
    (regs _ (by decide)).trans a.offset,
    (mem 0x2008 (by unfold Outside; decide)
      (.inl (by change 0x2008 < 0x6000 + 24*d; omega))).trans a.tree,?_⟩
  have table (p : Word) (lo : 0x5000 ≤ p.toNat) (hi : p.toNat < 0x6000) :
      u.getMem p = s.getMem p :=
    mem p ⟨.inr (.inl (by omega)),by simp⟩ (.inl (by omega))
  intro i hi
  have := a.small
  obtain ⟨c0,c1,c2⟩ := LeafPoly.coeff_offsets (i := i) (by omega)
  rw [← a.table i hi,LeafPoly.words,LeafPoly.words,table,table,table] <;> omega

def chainCost (n d : Nat) : ExecCost :=
  ⟨22 + 46*n + LeafAll.instr .keygen d,
    25 + 67*n + (LeafAll.ordinary .keygen d + LeafAll.calls d * ORACLE_QUERY_RISCV_CYCLES),
    LeafAll.calls d,LeafAll.calls d⟩

/-- The ideal list of marks fixes the new endpoint in this same run. -/
theorem one (a : Inputs s f n X) (pos : AtChain .keygen s f n d) (hn : 0 < n)
    (hd : d < 22) (ends : Ends s d es) :
    SimRun Mode.keygen.image s
      (Top.chain f d es 0 (Top.width d - 1) (startOf (coefsOf n X) f d))
      (chainCost n d).steps
      (fun u xs c => AtChain .keygen u f n (d+1) ∧ Inputs u f n X ∧
        Ends u (d+1) (es ++ [xs.getLastD 0]) ∧ RegsPreserved loopRegs s u ∧
        (∀ p, OutsideLoop .keygen p → u.getMem p = s.getMem p) ∧ c = chainCost n d) := by
  obtain ⟨t,st,setup,ready⟩ := LeafAll.prepare pos hd hn a.small
  have active := activate a pos hd ends setup ready
  refine (SimRun.steps_then st (chain active a.bound hd)).conseq le_rfl ?_
  rintro u xs _ ⟨_,⟨done,last,rfl⟩,_,rfl⟩ _
  have regs : RegsPreserved loopRegs s u := setup.regs.trans done.regs (by decide) (by decide)
  have mem := keep hd setup done
  refine ⟨⟨done.pc,⟨(regs _ (by decide)).trans pos.ports.mode,
    (regs _ (by decide)).trans pos.ports.input,(regs _ (by decide)).trans pos.ports.len,
    (regs _ (by decide)).trans pos.ports.output,(regs _ (by decide)).trans pos.ports.radix⟩,
    (regs _ (by decide)).trans pos.top,(regs _ (by decide)).trans pos.ends,
    done.digit,done.ptr⟩,next_inputs a regs mem,extend ends hd mem last,regs,?_,?_⟩
  · intro p hp
    have := hp.2
    exact mem p hp.1 (by omega)
  · simp only [ExecCost.add,chainCost,Nat.zero_add]

#print axioms one
end Alias29.U2752.Keygen.LeafSim
