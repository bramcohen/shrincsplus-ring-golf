import VerifierPlainWire
import VerifierLoadedWords

/-! A draw, its decode and checks, and the plain chains using
the records supplied by the loader. The decoded digits overwrite
part of the gap between the fixed and path records. -/
namespace Alias29.U2752.Verifier.LayerFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
open PairWrite (Ends)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t o u : MachineState} {k l : Fin 4} {w : Wire.Sig2752 k}
  {x : BitVec 144} {v : Draw.Entry l.val} {p : Pair} {ys : Ends}

/-- The 21 or 22 new digits at 0x4000 are disjoint from both tables.
The stored quotient and all later path moduli remain available. -/
theorem retain (a : Unpack.Records s w) (d : LayerDraw.Decoded s t l x v)
    (r : LayerCheck.Ready s t o l v) (b : Plain.Done s o u l ys) :
    Unpack.Records u w := by
  have size := (Plain.size l).2
  have keep (q : Word) (slot : (8192 ≤ q.toNat ∧ q.toNat < 12768) ∨
      (20480 ≤ q.toNat ∧ q.toNat < 21632)) : u.getMem q = s.getMem q := by
    have lo : 8192 ≤ q.toNat := by omega
    have ne (i : Word) (small : i.toNat < 8192) : q ≠ i := by
      intro eq
      rw [eq] at lo
      omega
    rw [b.mem q (.inr (by omega)) (.inr (by omega)),
      r.mem q (ne _ (by decide)) (ne _ (by decide)),
      d.outside q (by omega) (ne _ (by decide)) (by unfold RankFront.output; omega)]
  exact a.keep_regions (fun q lo hi => keep q (.inl ⟨lo,hi⟩))
    (fun q lo hi => keep q (.inr ⟨lo,hi⟩))

/-- Start at the common draw entry. Both the admissibility check and
the endpoint calculation refer to the typed signature. -/
theorem advance (a : Unpack.Records s w) (e : LayerDraw.Entry s l p)
    (bank : RankFront.Loaded s) (h : Hash)
    (ok : Draw.decode l.val (Draw.read (h (LayerDraw.query s l p))) = some v)
    (small : combined w l v < LayerCheck.radix l)
    (cover : (layer l.val).Covers v.word) :
    let x := Draw.read (h (LayerDraw.query s l p))
    let m := (layer l.val).plain
    let n := Plain.calls l v m
    ∃ t o u, LayerDraw.Decoded s t l x v ∧ LayerCheck.Ready s t o l v ∧
      Plain.Done s o u l (Plain.ends h s l v (marks w l)) ∧ Unpack.Records u w ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image
          (fuel + (LayerDraw.rankInstructions l x + 142 + Plain.instructions m n)) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel u)).charge
          (LayerDraw.rankCycles l x + 181 + Plain.cycles m n) (1+n) := by
  intro x m n
  obtain ⟨t,d,_,draw⟩ := e.decode bank h ok
  rw [← sibling a.fixed] at small
  obtain ⟨o,st,r⟩ := LayerCheck.advance d (quotient a.fixed l).2 small cover
  obtain ⟨u,b,exec⟩ := Plain.run (inputs a.fixed e.toInput d r) h
  refine ⟨t,o,u,d,r,b,retain a d r b,fun fuel => ?_⟩
  have pre := draw (fuel + Plain.instructions m n + 142)
  rw [st.execute,evalWithAnswerFn_map] at pre
  have post : evalWithAnswerFn h (Riscv.execute image (fuel + Plain.instructions m n) o) =
      (evalWithAnswerFn h (Riscv.execute image fuel u)).charge (Plain.cycles m n) n := exec fuel
  rw [post, charge_charge, charge_charge] at pre
  rw [show fuel + (LayerDraw.rankInstructions l x + 142 + Plain.instructions m n) =
    fuel + Plain.instructions m n + 142 + LayerDraw.rankInstructions l x by omega]
  exact pre

end Alias29.U2752.Verifier.LayerFields
