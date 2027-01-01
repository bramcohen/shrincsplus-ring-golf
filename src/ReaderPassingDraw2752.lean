import ReaderPassingOwner2752

/-! The sole draw query before the ordinary split decoder. See ReaderPassingQueries2752. -/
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
private theorem calls_branch (e : Entry s l p)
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

open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease

theorem Entry.decode_calls (e : Entry s l p) (bank : RankFront.Loaded s) (h : Hash)
    {v : Uniform2752.CountScreen.Draw.Entry l.val}
    (ok : Uniform2752.CountScreen.Draw.decode l.val (read (h (query s l p))) = some v) :
    ∃ u, Decoded s u l (read (h (query s l p))) v ∧
      PrefixCalls h image s u [query s l p] := by
  have q := e.atHash
  have ask := hash_calls h q.op q.mode q.valid
  rw [q.input] at ask
  obtain ⟨u,div,out⟩ := e.divide (h (query s l p))
  obtain ⟨t,st,g,_⟩ := calls_branch e out
  obtain ⟨w,splitRun,d,_⟩ := g.split e.data bank ok
  have tail := ((e.loads (h (query s l p))).trans div).trans (st.trans splitRun)
  exact ⟨w,d,(steps_calls h e.steps).trans (ask.trans (steps_calls h tail))⟩

#print axioms Entry.decode_calls
end Alias29.U2752.Verifier.LayerDraw
