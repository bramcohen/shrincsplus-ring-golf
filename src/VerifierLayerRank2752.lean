import VerifierLayerDigits
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
set_option autoImplicit false
variable {s t : MachineState} {l : Fin 4} {p : Pair} {x : BitVec 144} {v : Draw.Entry l.val}
def rankInstructions (l : Fin 4) (x : BitVec 144) :=
 instructions l x + SplitDecoder.instructions l (RankFront.rank l x)
def rankCycles (l : Fin 4) (x : BitVec 144) :=
 cycles l x + SplitDecoder.cycles l (RankFront.rank l x)
def rankAllowance (l : Fin 4) := 196 + SplitDecoder.allowance l
theorem Decoded.bound (d : Decoded s t l x v) :
  rankInstructions l x ≤ rankCycles l x ∧ rankCycles l x ≤ rankAllowance l := by
 have draw : instructions l x ≤ cycles l x ∧ cycles l x ≤ 196 := by
  have prices := charges l x
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at prices
  rcases prices with ⟨i,c⟩|⟨i,c⟩|⟨i,c⟩|⟨i,c⟩ <;> rw [i,c] <;> decide
 refine ⟨Nat.add_le_add draw.1 ?_,Nat.add_le_add draw.2 d.price⟩
 apply Nat.add_le_add_right
 unfold RankFront.instructions RankFront.cycles RankProduct.instructions RankProduct.cycles
 split <;> omega
private theorem appendSplit {h : Hash} {rs : List Reg} {k c : Nat}
  (g : Gate s t l x) (d : Rows s) (bank : RankFront.Loaded s)
  (ok : Draw.decode l.val x = some v) (regs : RegsPreserved rs s t)
  (pre : ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + k) s) =
    (evalWithAnswerFn h (Riscv.execute image fuel t)).charge c 1) :
  ∃ u, Decoded s u l x v ∧ RegsPreserved (rs ++ SplitDecoder.clobber) s u ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image
      (fuel + (k + SplitDecoder.instructions l (RankFront.rank l x))) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel u)).charge
       (c + SplitDecoder.cycles l (RankFront.rank l x)) 1 := by
 obtain ⟨u,st,out,keep⟩ := g.split d bank ok
 refine ⟨u,out,regs.trans keep (fun _ hr => List.mem_append_left _ hr)
  (fun _ hr => List.mem_append_right _ hr),fun fuel => ?_⟩
 rw [Nat.add_comm k, ← Nat.add_assoc, pre, st.execute, evalWithAnswerFn_map, charge_charge]
theorem Entry.decode (e : Entry s l p) (bank : RankFront.Loaded s) (h : Hash)
  (ok : Draw.decode l.val (Draw.read (h (query s l p))) = some v) :
  let x := Draw.read (h (query s l p))
  ∃ u, Decoded s u l x v ∧ RegsPreserved (clobber ++ SplitDecoder.clobber) s u ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + rankInstructions l x) s) =
      (evalWithAnswerFn h (Riscv.execute image fuel u)).charge (rankCycles l x) 1 := by
 obtain ⟨t,g,regs,pre⟩ := e.gate h
 exact appendSplit g e.data bank ok regs pre
#print axioms Decoded.bound
#print axioms Entry.decode
end Alias29.U2752.Verifier.LayerDraw
