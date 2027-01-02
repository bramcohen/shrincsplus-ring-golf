import VerifierLayerCarry
import VerifierLayerCheckRows

/-! The sibling words occupy 4416 and 4424. x3 is the number of
plain chains, which also determines where the last nine digits start.
Coverage is the verifier's only test on a valid decoded word. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (nodeLo0 nodeLo1)
open Uniform2752.CountScreen hiding row
open LayerDraw (Decoded row cases4 partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

structure Prepared (t u : MachineState) (l : Fin 4) (n : Nat) : Prop where
  plain : u.getReg .x3 = BitVec.ofNat 64 (layer l.val).plain
  lo : u.getMem 4416 = nodeLo0 (BitVec.ofNat 128 n)
  hi : u.getMem 4424 = nodeLo1 (BitVec.ofNat 128 n)
  regs : RegsPreserved clobber t u
  mem : Keeps t u

variable {s t u w : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

private theorem Prepared.keep {n : Nat} (p : Prepared t u l n)
    (f : VerifyCoverage.Frame u w) : Prepared t w l n :=
  ⟨(f.regs .x3 (by decide)).trans p.plain, (f.mem 4416).trans p.lo,
   (f.mem 4424).trans p.hi, p.regs.trans f.regs (fun _ h => h) (by decide),
   fun q a b => (f.mem q).trans (p.mem q a b)⟩

private theorem setup (d : Decoded s t l x v)
    (r : Restored t u l (sibling s l v)) (ok : sibling s l v < radix l) :
    ∃ w, Steps image u 8 8 w ∧ w.pc = 8828 ∧ Prepared t w l (sibling s l v) ∧
      VerifyCoverage.Input w l.val v.word := by
  have ptr := (r.regs .x4 (by decide)).trans d.ptr
  have valid : save.res.obligs u := by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    rcases cases4 l with rfl|rfl|rfl|rfl <;> decide
  have st := symRun_sound save (partAt 155 8 (by decide)) u (r.pc.trans (if_pos ok)) valid
  have mem : Keeps t (save.res.toState u) := by
    intro q a b
    rw [Result.toState_getMem]
    simp only [save.res,memEval,Addr.eval,if_neg (show q ≠ 4424#64 from b),
      if_neg (show q ≠ 4416#64 from a),r.mem]
  have plain : u.getMem (u.getReg .x4 + 40) = BitVec.ofNat 64 (layer l.val).plain := by
    rw [r.mem,r.regs .x4 (by decide),d.control.2]
  have regs : RegsPreserved clobber u (save.res.toState u) :=
    SymState.regsPreserved (st := save.res.st) (by decide) u _
  refine ⟨_,st,rfl,⟨plain,r.lo,r.hi,r.regs.trans regs (fun _ h => h) (fun _ h => h),mem⟩,
    input d mem (congrArg (· + 104) ptr) ?_⟩
  change ((u.getMem (u.getReg .x4 + 40) <<< (3 : Nat)) + 16384#64) = _
  rw [plain]
  rcases cases4 l with rfl|rfl|rfl|rfl <;> rfl

theorem branch (d : Decoded s t l x v) (q : quotient s l < fieldRadix l)
    (ok : sibling s l v < radix l) :
    ∃ w, Steps image t 142 181 w ∧ Prepared t w l (sibling s l v) ∧
      w.pc = if Coverage.wide l.val v.word then 8920 else 8908 := by
  obtain ⟨u,tu,r⟩ := guard d q
  obtain ⟨a,ua,pc,p,ready⟩ := setup d r ok
  have valid := d.valid.1
  rw [d.digits] at valid
  have codeAt : CodeAt image a.pc (VerifyCoverage.code.take 19) := by rw [pc]; exact inlineAt
  obtain ⟨b,ab,out⟩ := VerifyCoverage.Inline.run codeAt l.isLt valid ready
  have here : b.pc = 8904 := by rw [out.pc,pc]; rfl
  have st := symRun_sound testCover (partAt 182 1 (by decide)) b here trivial
  have same : VerifyCoverage.Frame b (testCover.res.toState b) :=
    ⟨SymState.regsPreserved (st := testCover.res.st) (by decide) b _,fun _ => rfl⟩
  refine ⟨_,((tu.trans ua).trans ab).trans st,(p.keep out.toFrame).keep same,?_⟩
  change (if (b.getReg .x12 != 0#64) then (8920 : Word) else 8908) = _
  rw [out.flag]
  cases Coverage.wide l.val v.word <;> rfl

end Alias29.U2752.Verifier.LayerCheck
