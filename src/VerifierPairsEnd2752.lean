import VerifierPairsEndFrame

/-! The plain bank at PC 9212 supplies all pair and absorbing loops.
The final state at PC 10772 has the full bank of typed endpoints. -/
namespace Alias29.U2752.Verifier.PairsEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open PairWrite (Ends)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1100000

open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open FirstPlain (remaining)

variable {k l : Fin 4} {s u t z : MachineState} {h : Hash} {a : Accepted}
  {w : Wire.Sig2752 k} {p : Pair} {v : Draw.Entry l.val}

/-- A selector round costs 153 cycles including its 130-cycle HASH.
The ordinary charge includes both loop tests and the actual pair sites. -/
theorem cost (first : Steps image u (Pairs.cost l+1) (Pairs.cost l+1) t)
    (tail : Absorb.Trace h t z 546 (Absorb.total l v)) :
    Unary.Run h u z (Pairs.cost l + 1 + (546 + 21 * remaining l v))
      (Pairs.cost l + 1 + (546 + 23 * remaining l v)) (remaining l v) := by
  change ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel+(546+21*remaining l v)) t) =
    (evalWithAnswerFn h (Riscv.execute image fuel z)).charge
      (546+153*remaining l v) (remaining l v) at tail
  have run := (Unary.Run.steps h first).trans (LoadedPath.of_exact tail).2
  rw [Nat.zero_add,show 546+153*remaining l v - 130*remaining l v =
    546+23*remaining l v by omega] at run
  exact run

theorem run (d : FirstPlain.Done s u h a w l p v) (e : DrawEntry.Entry s a l p)
    (r : Unpack.Records s w) (tab : Pairs.Selectors s) :
    ∃ z, Done s u z h a w l v ∧
      Unary.Run h u z (Pairs.cost l + 1 + (546 + 21 * remaining l v))
        (Pairs.cost l + 1 + (546 + 23 * remaining l v)) (remaining l v) := by
  obtain ⟨t,o,dec,ready,bank⟩ := d.stages
  obtain ⟨b,first,pairs⟩ := Pairs.run ready bank
  have entry := Absorb.enter dec ready bank pairs e.draw.bound tab (fields r l)
  obtain ⟨z,live,mem,tail⟩ := Absorb.groups entry h
  rw [ends e.data r] at live
  exact ⟨z,finish d r live (frame pairs mem),cost first tail⟩

theorem advance (d : FirstPlain.Done s u h a w l p v) (e : DrawEntry.Entry s a l p)
    (r : Unpack.Records s w) (tab : Pairs.Selectors s) :
    ∃ z, Done s u z h a w l v ∧ FixedSegment image h (Eq z) u (remaining l v)
      (Pairs.cost l + 1 + (546 + 23 * remaining l v)) := by
  obtain ⟨z,out,exec⟩ := run d e r tab
  exact ⟨z,out,exec.segment⟩

end Alias29.U2752.Verifier.PairsEnd
