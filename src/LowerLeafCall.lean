import LowerLeafPacket
import LowerLeafExact

/-! One PRF request in a lower signer leaf group. Its second word is
the tree index saved by the subroutine, including for a nonzero tree. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.FieldTree Alias29.Images.Dp
open Signer.Scan.Attached (Layer)
open TreeLeaf (dst Answer prfClob tailBlock)
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 900000

def remaining := (TreeLeaf.code.drop 32).take 14

theorem remaining_at (l : Layer) : CodeAt Signer.image (prf l) remaining := by
  cases l
  case ht0 => exact CodeAt.sub (code_at .ht0) 31 14 (by decide)
  case ht1 => exact CodeAt.sub (code_at .ht1) 32 14 (by decide)
  case ht2 => exact CodeAt.sub (code_at .ht2) 32 14 (by decide)

def reply (h : Hash) (l : Layer) (seed : BitVec 128) (tree : Word) (g j : Nat) :=
  h (wirePrfHt (layer l) tree.toNat g j seed)

variable {l : Layer} {s t : MachineState} {seed : BitVec 128} {tree : Word} {g j n : Nat}

private def store (l : Layer) (s : MachineState) (g j : Nat) :=
  (s.setMem 0x2000 (header l g j)).setPC (prf l + 4)

private theorem issue (h : Hash) (c : Calling l s seed tree g j n) (hj : j < 13) :
    Exact h s (writeHash (store l s g j) (reply h l seed tree g j)) 2 131 1 := by
  have hc := remaining_at l
  have sd : fetch Signer.image s = some (.base (.SD .x10 .x20 0)) :=
    (CodeAt.fetch_at hc 0 _ rfl s (by simpa using c.pc)).trans rfl
  have op : ordinaryStep s (.base (.SD .x10 .x20 0)) = some (store l s g j) := by
    rw [classify_sound (m := .store .d .x10 .x20 0#64) rfl, Micro.exec, c.src, c.tag,
      StoreKind.width, if_pos (by decide), StoreKind.write, c.pc]
    rfl
  let u := store l s g j
  have valid : hashArgumentsValid u = true := by
    apply hashArgumentsValid_of u 0x2000 (dst j) 1 c.src c.bytes c.out le_rfl (by decide) (by decide)
    · rw [dst, bv_ofNat_toNat_of_lt (by omega)]
      omega
    · rw [dst, bv_ofNat_toNat_of_lt (by omega)]
      unfold MEMORY_BYTES
      omega
  have input : hashInput u = wirePrfHt (layer l) tree.toNat g j seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery u 0x2000 1 le_rfl _ c.src c.bytes (by decide) (by decide)
    intro i hi
    have q := c.packet
    interval_cases i
    · rfl
    · exact q.index.trans (by simp)
    · exact q.lo
    · exact q.hi
    · exact q.pad₀
    · exact q.pad₁
    · exact q.pad₂
    · exact q.pad₃
  have ecall : fetch Signer.image u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 1 _ rfl u rfl).trans decode_ecall
  have call : Exact h u (writeHash u (reply h l seed tree g j)) 1 130 1 := by
    have blocks : (hashInput u).blocks = 1 := by rw [input]; rfl
    have path := Exact.hash (h := h) ecall c.zero valid blocks
    rw [input] at path
    exact path
  have steps : Steps Signer.image s 1 1 u := .step sd op (.refl _)
  exact Exact.trans (Exact.steps steps) call

def Before (l : Layer) (s : MachineState) (seed : BitVec 128) (tree : Word) (g j n : Nat) : Prop :=
  if n = 0 then s.pc = prf l + 24 ∧ s.getReg .x12 = dst j else Calling l s seed tree g j n

def CallFrame (s t : MachineState) (j n : Nat) : Prop :=
  ∀ z : Word, z ≠ 0x2000 →
    (z.toNat < 0x4000 + 32*j ∨ 0x4000 + 32*(j+n) ≤ z.toNat) → t.getMem z = s.getMem z

private theorem header_next (l : Layer) (g : Nat) (hj : j < 13) :
    header l g j + 0x10000000#64 = header l g (j+1) := by
  unfold header packHdr0
  rw [show (0x10000000#64 : Word) = BitVec.ofNat 64 (2^28) from rfl, bv_ofNat_add]
  refine congrArg (BitVec.ofNat 64) ?_
  omega

theorem turn_exact (h : Hash) (c : Calling l s seed tree g j (n+1)) (hj : j+n < 13) :
    ∃ t, Exact h s t 6 135 1 ∧ Before l t seed tree g (j+1) n ∧
      RegsPreserved prfClob s t ∧ Answer t j (reply h l seed tree g j) ∧ CallFrame s t j 1 := by
  let a := reply h l seed tree g j
  let u := writeHash (store l s g j) a
  have pc : u.pc = prf l + 8 := by
    change prf l + 4 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have regs (r : Reg) : u.getReg r = s.getReg r := by cases r <;> rfl
  have steps := symRun_reloc tailBlock rfl (CodeAt.sub (remaining_at l) 2 4 (by decide)) u pc trivial
  obtain ⟨ans,mem⟩ := TreeLeaf.write_answer (s := store l s g j) a c.out (by omega)
  have frame : CallFrame s u j 1 := fun z hz away =>
    (mem z away).trans (MachineState.getMem_setMem_ne hz)
  have sub : u.getReg .x22 + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
    rw [regs,c.remaining]
    exact bv_add_neg_one (by omega)
  have branch : (u.getReg .x22 + 0xffffffffffffffff#64 != 0#64) = true ↔ n ≠ 0 := by
    rw [sub,bne_iff_ne,Ne,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
    rfl
  let t := tailBlock.res.st.toState u (tailBlock.res.pc.eval u + (prf l + 8 - 4096))
  have out : t.getReg .x12 = dst (j+1) := by
    change u.getReg .x12 + 32#64 = _
    rw [regs,c.out,dst,dst,Nat.mul_succ,← Nat.add_assoc,BitVec.ofNat_add (x := 0x4000+32*j)]
  have jump : t.pc = if n = 0 then prf l + 24 else prf l := by
    simp only [t,SymState.toState_pc,tailBlock.res,E.eval,BinOp.eval,CmpOp.eval,branch]
    by_cases eq : n = 0
    · rw [if_neg (not_not.mpr eq),if_pos eq]
      exact bv_reloc_off (prf l) 8 4112 24 rfl
    · rw [if_pos eq,if_neg eq]
      simpa using bv_reloc_off (prf l) 8 4088 0 rfl
  have kept : RegsPreserved prfClob s t := fun r hr =>
    (SymState.regsPreserved (st := tailBlock.res.st) (clob := prfClob) rfl u _ r hr).trans (regs r)
  refine ⟨t,Exact.trans (issue h c (by omega)) (Exact.steps steps),?_,kept,ans,frame⟩
  unfold Before
  split
  · rename_i eq
    exact ⟨jump.trans (if_pos eq),out⟩
  · rename_i ne
    refine ⟨jump.trans (if_neg ne),(kept _ (by decide)).trans c.zero,(kept _ (by decide)).trans c.src,
      (kept _ (by decide)).trans c.bytes,out,?_,(kept _ (by decide)).trans c.delta,sub,?_⟩
    · change u.getReg .x20 + u.getReg .x21 = _
      rw [regs,regs,c.tag,c.delta]
      exact header_next l g (by omega)
    · have same (z : Word) (lo : 0x2008 ≤ z.toNat) (hi : z.toNat < 0x2040) :
          t.getMem z = s.getMem z := frame z (by rintro rfl; exact absurd lo (by decide)) (by omega)
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := c.packet
      constructor <;> rw [same _ (by decide) (by decide)] <;> assumption

theorem turn (h : Hash) (c : Calling l s seed tree g j (n+1)) (hj : j+n < 13) :
    ∃ t, Runs .sign h s t 6 135 1 ∧ Before l t seed tree g (j+1) n ∧
      RegsPreserved prfClob s t ∧ Answer t j (reply h l seed tree g j) ∧ CallFrame s t j 1 := by
  obtain ⟨t,r,result⟩ := turn_exact h c hj
  exact ⟨t,r.runs,result⟩

end Alias29.U2752.LowerLeaf
