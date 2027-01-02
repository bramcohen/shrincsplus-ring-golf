import VerifierLeafMask

/-! The live endpoint cursor supplies six payload words at the first
ECALL. Only the eight words of the leaf packet are overwritten. -/
namespace Alias29.U2752.Verifier.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PairWrite (Ends src)
open LeafDispatch (Answer Ports Block)
open VerifyPlan (candidate)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1450000

def setupRegs : List Reg := [.x5,.x6,.x8,.x10,.x11,.x12,.x23]

theorem ports (u : MachineState) : Ports (start u) := ⟨rfl,rfl,rfl,rfl⟩

theorem setup_regs (u : MachineState) : RegsPreserved setupRegs u (start u) :=
  SymState.regsPreserved (st := setup.res.st) (by decide) u _

theorem setup_mem (u : MachineState) (a : Word) (ha : a.toNat < 4096 ∨ 4160 ≤ a.toNat) :
    (start u).getMem a = u.getMem a := by
  rw [start,Result.toState_getMem]
  apply memEval_frame
  intro kv h eq
  rw [eq] at ha
  simp only [setup.res,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval] at ha <;> exact absurd ha (by decide)

variable {s u : MachineState} {l : Fin 4} {xs : Ends} {k : Fin 4} {sig : Wire.Sig2752 k}

private theorem offsets : ∀ l : Fin 4,
    let i := first l
    let p := src i 0
    p + 8 = src i 8 ∧ p + 16 = src (i+1) 0 ∧ p + 24 = src (i+1) 8 ∧
      p + 32 = src (i+2) 0 ∧ p + 40 = src (i+2) 8 := by decide +kernel

theorem Entry.block (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
    Block (start u) (packet s sig l xs).input := by
  obtain ⟨b,c,d,f,g⟩ := offsets l
  intro j hj
  interval_cases j
  · exact e.head fields
  · change u.getReg .x27 = BitVec.ofNat 64 (LayerDraw.tree s l).toNat
    rw [e.tree,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · change u.getMem (u.getReg .x20) = _
    rw [e.endpointPtr]
    exact e.bank.lo _ (by omega)
  · change u.getMem (u.getReg .x20 + 8) = _
    rw [e.endpointPtr,b]
    exact e.bank.mid _ (by omega)
  · change u.getMem (u.getReg .x20 + 16) = _
    rw [e.endpointPtr,c]
    exact e.bank.lo _ (by omega)
  · change u.getMem (u.getReg .x20 + 24) = _
    rw [e.endpointPtr,d]
    exact e.bank.mid _ (by omega)
  · change u.getMem (u.getReg .x20 + 32) = _
    rw [e.endpointPtr,f]
    exact e.bank.lo _ (by omega)
  · change u.getMem (u.getReg .x20 + 40) = _
    rw [e.endpointPtr,g]
    exact e.bank.mid _ (by omega)

structure Ready (v : MachineState) (p : Packet) : Prop where
  site : CodeAt image v.pc LeafDispatch.code
  ports : Ports v
  layer : v.getReg .x8 = BitVec.ofNat 64 p.layer.val
  contents : Block v p.input

theorem Entry.ready (e : Entry s u l xs) (fields : FixedWire.Fields u sig) :
    Ready (start u) (packet s sig l xs) :=
  ⟨dispatch,ports _,e.layerWord,e.block fields⟩

theorem Ready.first {v : MachineState} {p : Packet} (r : Ready v p) :
    Issued.QueryAt image p.query v :=
  ⟨(CodeAt.fetch_at r.site 0 0x73 rfl v (by simp)).trans rfl,
    r.ports.mode,r.ports.valid,r.ports.query r.contents⟩

end Alias29.U2752.Verifier.Leaf
