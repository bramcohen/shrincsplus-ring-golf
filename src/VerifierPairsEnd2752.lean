import VerifierPairsEndFields
import VerifierAbsorb2752
namespace Alias29.U2752.Verifier.PairsEnd
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.CountScreen hiding row
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open PairWrite (Ends)
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1100000

variable {k : Fin 4}

structure Done (s u z : MachineState) (h : Hash) (a : Accepted) (w : Wire.Sig2752 k)
    (l : Fin 4) (v : Draw.Entry l.val) : Prop where
  atLeaf : Absorb.AtLeaf s z l v (endpoints h a w l v)
  frame : Absorb.Preserved u z l
  records : Unpack.Records z w
  data : DrawEntry.Data z a
  low : ∀ q : Word, 32 ≤ q.toNat → q.toNat < 48 → z.getMem q = s.getMem q
  mid : ∀ q : Word, 4320 ≤ q.toNat → q.toNat < 4400 → z.getMem q = s.getMem q
  high : ∀ q : Word, base ≤ q.toNat → z.getMem q = s.getMem q

variable {s u t z : MachineState} {h : Hash} {a : Accepted} {l : Fin 4} {p : Pair}
  {w : Wire.Sig2752 k} {v : Draw.Entry l.val} {ys : Ends}

theorem Done.saved (d : Done s u z h a w l v) : z.getMem 4400 = s.getReg .x24 :=
  d.atLeaf.saved

theorem Done.tables (d : Done s u z h a w l v) : RankFront.Loaded z := d.atLeaf.tables

theorem Done.selectors (d : Done s u z h a w l v) : Pairs.Selectors z := d.atLeaf.selectors

theorem frame (b : Pairs.Ready s u t l v ys) (keep : Absorb.Preserved t z l) :
    Absorb.Preserved u z l := by
  intro q work bank outside
  exact (keep q work bank outside).trans (b.mem q (Pairs.outside q (by omega) l))

theorem finish (d : FirstPlain.Done s u h a w l p v) (r : Unpack.Records s w)
    (live : Absorb.Live s z l v .last 9 (endpoints h a w l v)) (f : Absorb.Preserved u z l) :
    Done s u z h a w l v := by
  have low (q : Word) (far : q.toNat < 4096 ∨ 4192 ≤ q.toNat) (hi : q.toNat < 5648) :
      z.getMem q = u.getMem q := f q far (by omega) (by omega)
  have after (q : Word) (lo : 8192 ≤ q.toNat) (slot : q.toNat < 13824 ∨ 14544 ≤ q.toNat) :
      z.getMem q = u.getMem q := by
    have := (Plain.size l).2
    exact f q (by omega) (by unfold Absorb.index; omega) slot
  have mid (q : Word) (lo : 4320 ≤ q.toNat) (hi : q.toNat < 4400) :
      z.getMem q = s.getMem q :=
    (low q (by omega) (by omega)).trans (d.low q (by omega))
  have high (q : Word) (lo : base ≤ q.toNat) : z.getMem q = s.getMem q := by
    unfold base at lo
    exact (after q (by omega) (by omega)).trans (d.high q (by omega))
  have data : DrawEntry.Data z a :=
    d.data.keep (fun q lo hi => low q (by omega) (by omega))
      (fun q lo => after q (by unfold rows base at lo; omega) (by unfold rows base at lo; omega))
  have same (q : Word) (lo : 8192 ≤ q.toNat) (hi : q.toNat < 13824) :
      z.getMem q = s.getMem q :=
    (after q lo (.inl hi)).trans (d.high q (by omega))
  refine ⟨⟨live,(low 4400 (by decide) (by decide)).trans d.saved,?_,?_,?_,data.bank,same⟩,
    f,d.records.keep_regions (fun q lo hi => after q lo (by omega))
      (fun q lo _ => after q (by omega) (by omega)),data,
    fun q _ hi => (low q (by omega) (by omega)).trans (d.low q (by omega)),mid,high⟩
  · rw [LayerFields.sibling r.fixed]
    exact (low 4416 (by decide) (by decide)).trans d.lo
  · rw [LayerFields.sibling r.fixed]
    exact (low 4424 (by decide) (by decide)).trans d.hi
  · rw [LayerFields.sibling r.fixed]
    exact d.pass.small
end
section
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
end
end Alias29.U2752.Verifier.PairsEnd
