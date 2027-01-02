import VerifierPairEntry
import VerifierPairLater

/-! From a successful draw through the first group of pair writes.
The initial writer and both subsequent extensions use ordinary
instructions. No pair write adds a HASH or a compression. -/
namespace Alias29.U2752.Verifier.Pairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Keygen.RootPackets (Pair)
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem costs : cost 0 = 97 ∧ cost 1 = 110 ∧ cost 2 = 97 ∧ cost 3 = 110 ∧
    Later.afterFour.fee = 32 ∧ Later.afterSix.fee = 17 := by decide +kernel

variable {s : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {p : Pair}

theorem fromDraw (e : LayerDraw.Entry s l p) (bank : RankFront.Loaded s) (h : Hash)
    (ok : Draw.decode l.val (Draw.read (h (LayerDraw.query s l p))) = some v)
    (q : LayerCheck.quotient s l < LayerCheck.fieldRadix l)
    (small : LayerCheck.sibling s l v < LayerCheck.radix l)
    (cover : (layer l.val).Covers v.word) (bounds : Plain.Fields s l) :
    let x := Draw.read (h (LayerDraw.query s l p))
    let k := (layer l.val).plain
    let n := Plain.calls l v k
    let ys := Plain.ends h s l v (Plain.marks s l)
    ∃ t o u z, LayerDraw.Decoded s t l x v ∧ LayerCheck.Ready s t o l v ∧
      Plain.Done s o u l ys ∧ Ready s u z l v ys ∧ (Selectors s → Selectors z) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image
          (fuel + (LayerDraw.rankInstructions l x + 142 + Plain.instructions k n + (cost l + 1))) s) =
        (evalWithAnswerFn h (Riscv.execute image fuel z)).charge
          (LayerDraw.rankCycles l x + 181 + Plain.cycles k n + (cost l + 1)) (1+n) := by
  intro x k n ys
  obtain ⟨t,o,u,d,r,a,exec⟩ := Plain.fromDraw e bank h ok q small cover bounds
  obtain ⟨z,st,b⟩ := run r a
  refine ⟨t,o,u,z,d,r,a,b,fun tab => b.selectors (throughPlain d r a tab), fun fuel => ?_⟩
  rw [show fuel + (LayerDraw.rankInstructions l x + 142 + Plain.instructions k n + (cost l + 1)) =
    fuel + (cost l + 1) + (LayerDraw.rankInstructions l x + 142 + Plain.instructions k n) by omega]
  have eq := exec (fuel + (cost l + 1))
  rw [st.execute,evalWithAnswerFn_map,charge_charge] at eq
  exact eq

end Alias29.U2752.Verifier.Pairs
