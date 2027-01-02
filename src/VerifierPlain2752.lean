import VerifierPlainGroup
import VerifierPlainFields

/-! One accepted layer from the draw entry through the plain chains.
Keep the intermediate states for the caller's frame arguments. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {s : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {p : Pair}

/-- Plain calls and the remaining nine chain lengths partition the
decoded sum. The initial draw is separate. -/
theorem total (valid : (layer l.val).Valid v.word) :
    let k := (layer l.val).plain
    calls l v k + ∑ j : Fin 9, v.word (Fin.natAdd k j) = newV l.val := by
  have sum := valid.2
  rw [Fin.sum_univ_add] at sum
  have eq (i : Fin (layer l.val).plain) : digit l v i.val = v.word (i.castAdd 9) := by
    rw [digit,dif_pos i.isLt]
  dsimp only [calls]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [eq]
  exact sum

theorem fromDraw (e : LayerDraw.Entry s l p) (bank : RankFront.Loaded s) (h : Hash)
    (ok : Draw.decode l.val (Draw.read (h (LayerDraw.query s l p))) = some v)
    (q : LayerCheck.quotient s l < LayerCheck.fieldRadix l)
    (small : LayerCheck.sibling s l v < LayerCheck.radix l)
    (cover : (layer l.val).Covers v.word) (bounds : Fields s l) :
    let x := Draw.read (h (LayerDraw.query s l p))
    let k := (layer l.val).plain
    let n := calls l v k
    ∃ t o u, LayerDraw.Decoded s t l x v ∧ LayerCheck.Ready s t o l v ∧
      Done s o u l (ends h s l v (marks s l)) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image
          (fuel + (LayerDraw.rankInstructions l x + 142 + instructions k n)) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel u)).charge
          (LayerDraw.rankCycles l x + 181 + cycles k n) (1+n) := by
  intro x k n
  obtain ⟨t,d,_,draw⟩ := e.decode bank h ok
  obtain ⟨o,st,r⟩ := LayerCheck.advance d q small cover
  obtain ⟨u,out,exec⟩ := run (fromFields e.toInput d r bounds) h
  refine ⟨t,o,u,d,r,out,fun fuel => ?_⟩
  rw [show fuel + (LayerDraw.rankInstructions l x + 142 + instructions k n) =
    fuel + instructions k n + 142 + LayerDraw.rankInstructions l x by omega]
  have eq := draw (fuel + instructions k n + 142)
  rw [st.execute,evalWithAnswerFn_map] at eq
  have plain : evalWithAnswerFn h (Riscv.execute image (fuel + instructions k n) o) =
      (evalWithAnswerFn h (Riscv.execute image fuel u)).charge (cycles k n) n := exec fuel
  rw [plain,charge_charge,charge_charge] at eq
  exact eq

end Alias29.U2752.Verifier.Plain
