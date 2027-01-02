import VerifierPlainFrame

/-! The three local HALT paths consume one block apiece, regardless
of how far the accepted draw gets through the remaining checks. -/
namespace Alias29.U2752.Verifier.FirstPlain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open LayerDraw (rankInstructions rankCycles rankAllowance)
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1300000

structure Stopped (s u : MachineState) (h : Hash) (l : Fin 4) (pc : Word) (i c : ℕ) : Prop
    extends Frame s u l where
  here : u.pc = pc
  status : u.getReg .x10 = 1
  steps_le : i ≤ rankAllowance l + 145
  cost_le : c ≤ rankAllowance l + 184
  execute : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+i) s) = ⟨.failure,u,c,1⟩

variable {s t u : MachineState} {a : Accepted} {p : Pair} {h : Hash}
  {k l : Fin 4} {w : Wire.Sig2752 k} {v : Draw.Entry l.val} {pc : Word} {i c : ℕ}

private theorem gateCost (l : Fin 4) (x : BitVec 144) :
    LayerDraw.instructions l x + 3 ≤ rankAllowance l + 145 ∧
    LayerDraw.cycles l x + 3 ≤ rankAllowance l + 184 := by
  have prices := LayerDraw.charges l x
  have := (limits l).2
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at prices
  omega

private theorem decode (e : DrawEntry.Entry s a l p)
    (ok : Draw.decode l.val (bits h a l p) = some v) :
    let x := bits h a l p
    ∃ t, LayerDraw.Decoded s t l x v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + rankInstructions l x) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel t)).charge (rankCycles l x) 1 := by
  obtain ⟨t,d,_,run⟩ := e.draw.decode e.data.bank h (v := v) (by rw [e.query]; exact ok)
  rw [e.query] at d run
  exact ⟨t,d,run⟩

/-- Failure of the carry reconstruction precedes the coverage test.
The proof also preserves the record and input regions on each arm. -/
theorem reject (e : DrawEntry.Entry s a l p) (r : Unpack.Records s w)
    (bad : Reject w l (bits h a l p) pc i c) :
    ∃ u, Stopped s u h l pc i c := by
  cases bad with
  | cutoff bad =>
    obtain ⟨t,g,_,run⟩ := e.draw.gate h
    rw [e.query] at g run
    have pc := g.pc.trans (if_neg (Nat.not_lt.mpr ((Draw.decode_none l.isLt _).mp bad)))
    obtain ⟨u,there,status,mem,halt⟩ := LayerDraw.reject pc h
    have bounds := gateCost l (bits h a l p)
    refine ⟨u,of_gate g.toFrame mem,there,status,bounds.1,bounds.2,fun fuel => ?_⟩
    rw [Nat.add_comm (LayerDraw.instructions _ _) 3, ← Nat.add_assoc, bits, run, halt]
    rfl
  | @high v ok bad =>
    obtain ⟨t,d,run⟩ := decode e ok
    rw [← LayerFields.sibling r.fixed] at bad
    obtain ⟨u,there,status,mem,halt⟩ :=
      LayerCheck.rejectHigh d (LayerFields.quotient r.fixed l).2 bad h
    have price := d.bound
    refine ⟨u,of_check d (fun q _ _ => mem q),there,status,by omega,by omega,fun fuel => ?_⟩
    rw [Nat.add_comm (rankInstructions _ _) 21, ← Nat.add_assoc, run, halt]
    rfl
  | @coverage v ok small bad =>
    obtain ⟨t,d,run⟩ := decode e ok
    rw [← LayerFields.sibling r.fixed] at small
    obtain ⟨u,there,status,out,halt⟩ :=
      LayerCheck.rejectCoverage d (LayerFields.quotient r.fixed l).2 small bad h
    have price := d.bound
    refine ⟨u,of_check d out.mem,there,status,by omega,by omega,fun fuel => ?_⟩
    rw [Nat.add_comm (rankInstructions _ _) 145, ← Nat.add_assoc, run, halt]
    rfl

theorem Stopped.segment (stop : Stopped s u h l pc i c) (post : MachineState → Prop) :
    FixedSegment image h post s 1 (failBudget l) := by
  have out := stop.execute 0
  rw [Nat.zero_add] at out
  have done := FixedSegment.of_finished (image := image) (h := h) (s := s) i
    (by rw [out]; change Exit.failure ≠ Exit.unfinished; decide)
  rw [out] at done
  refine (done.bind (b' := 0) (o' := 0) (fun _ no => no.elim)).weaken le_rfl ?_
  change c-130*1+0 ≤ failBudget l
  have := stop.cost_le
  unfold failBudget
  omega

end Alias29.U2752.Verifier.FirstPlain
