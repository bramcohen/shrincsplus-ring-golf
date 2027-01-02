import VerifierLayerReply
import Uniform2752Draw
import EvaluatedPrefixHalt

/-! Compare the computed quotient to the limit loaded from the current
row. The rejected branch takes two instructions and a halting ECALL. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Pk (bv_ult_eq)
open Uniform2752.CountScreen (newNX newCT)
open Uniform2752.CountScreen.Draw (read cutoff widths)
open Uniform2753.CountScreen.Rates (hits)
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {l : Fin 4} {p : Pair} {a : BitVec 256}

def clobber := scratch ++ DrawArithmetic.clobber

structure Gate (s t : MachineState) (l : Fin 4) (x : BitVec 144) : Prop extends Frame s t l where
  pc : t.pc = if x.toNat < cutoff l.val then 8420 else 8408
  quotient : (t.getReg .x29).toNat = x.toNat / newNX l.val
  remainder : DrawResidual.words (t.getReg .x6) (t.getReg .x5) = x.toNat % newNX l.val

private theorem branch (e : Entry s l p)
    (d : DrawArithmetic.Output (loadedRow s a) u l (read a)) :
    ∃ t, Steps image u 2 2 t ∧ Gate s t l (read a) ∧ RegsPreserved clobber s t := by
  have f := e.frame a
  have ptr := (d.regs .x4 (by decide)).trans f.ptr
  have ok : threshold.res.obligs u := by
    simp only [Result.obligs,threshold.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    rcases cases4 l with rfl|rfl|rfl|rfl <;> decide
  have st := symRun_sound threshold (partAt 56 2 (by decide)) u (show u.pc = 8400 from d.pc) ok
  have fr : Frame s (threshold.res.toState u) l := by
    refine ⟨(d.regs .x23 (by decide)).trans f.index, ptr,
      (d.regs .x26 (by decide)).trans f.leaf, (d.regs .x27 (by decide)).trans f.tree,
      (d.mem 4400).trans f.saved, fun q h ne => (d.mem q).trans (f.outside q h ne)⟩
  refine ⟨_,st,⟨fr,?_,d.quotient,d.remainder⟩,?_⟩
  · change (if (u.getReg .x29).ult (u.getMem (u.getReg .x4 + 24)) then
      (8420 : Word) else 8408) = _
    rw [ptr, d.mem, ((f.rows e.data).constants l).2.2.1]
    obtain ⟨n,_,_,_,_,_,bound⟩ := widths l.val l.isLt
    have small : hits * newCT l.val < 2^64 := by omega
    simp only [bv_ult_eq, decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
      d.quotient, Nat.div_lt_iff_lt_mul n, cutoff]
    exact if_congr Iff.rfl rfl rfl
  · have post : RegsPreserved DrawArithmetic.clobber u (threshold.res.toState u) :=
      SymState.regsPreserved (st := threshold.res.st) (by decide) u _
    exact (regs s a).trans (d.regs.trans post (fun _ h => h) (fun _ h => h))
      (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h)

def instructions (l : Fin 4) (x : BitVec 144) := 27 + (DrawArithmetic.instructions l x + 2)
def cycles (l : Fin 4) (x : BitVec 144) := 156 + (DrawArithmetic.cycles l x + 2)

theorem charges (l : Fin 4) (x : BitVec 144) :
    (instructions l x, cycles l x) ∈ [(48,189),(50,191),(54,195),(55,196)] := by
  have h := DrawArithmetic.charges l x
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨i,c⟩|⟨i,c⟩|⟨i,c⟩|⟨i,c⟩ <;> rw [instructions,cycles,i,c] <;> decide

theorem Entry.gate (e : Entry s l p) (h : Hash) :
    let x := read (h (query s l p))
    ∃ t, Gate s t l x ∧ RegsPreserved clobber s t ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + instructions l x) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (cycles l x) 1 := by
  obtain ⟨u,div,out⟩ := e.divide (h (query s l p))
  obtain ⟨t,st,g,keep⟩ := branch e out
  refine ⟨t,g,keep,fun fuel => ?_⟩
  rw [instructions, Nat.add_comm 27, ← Nat.add_assoc, e.receive h, (div.trans st).execute,
    evalWithAnswerFn_map, charge_charge]
  rfl

theorem reject (pc : t.pc = 8408) (h : Hash) :
    ∃ z : MachineState, z.pc = 8416 ∧ z.getReg .x10 = 1 ∧ z.mem = t.mem ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + 3) t) = ⟨.failure,z,3,0⟩ := by
  have atFail := partAt 58 3 (by decide)
  have st := symRun_sound fail atFail t pc trivial
  have op := symRun_ecall fail atFail t trivial rfl
  refine ⟨fail.res.toState t,rfl,rfl,rfl,fun fuel => ?_⟩
  exact evaluated_prefix_halt st h fuel op rfl

end Alias29.U2752.Verifier.LayerDraw
