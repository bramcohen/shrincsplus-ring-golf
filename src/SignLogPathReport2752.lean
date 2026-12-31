import SignLogPath2752
import SignMenuRoutePath

/-! See docs/reduction/SignLogPath2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Layer Handoff stepBound)
open Attached.Route (row cursor Request Report Following index_word)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

variable {l : Layer} {s t old decoded : MachineState} {n b : ℕ} {p : Place}

theorem following {pairs : Lower.Pairs}
    (prev : Attached.Route.Saved retryExtra old decoded p n b s)
    (out : Handoff l (row p l) (cursor p l) pairs s t) (fr : LowerFrame s t) :
    Following retryExtra old decoded p n b l t := by
  have f := fr.full
  have next := prev.move f out.base
  cases l with
  | ht2 | ht1 =>
    obtain ⟨pc,link,index,pad⟩ := out.next
    refine ⟨next,pc,link,?_,pad,out.cursor⟩
    rw [index_word f]
    exact index
  | ht0 => exact ⟨next,out.next,out.cursor⟩

theorem report (req : Request retryExtra old decoded p n b l s)
    (back : Report retryExtra p l s t) (hit : t.getReg .x10 = 1) :
    ∃ u j c pairs, Steps image t j c u ∧ j ≤ stepBound l (row p l) ∧
      c ≤ Attached.cycleBound l (row p l) ∧ Handoff l (row p l) (cursor p l) pairs t u ∧
      Following retryExtra old decoded p n b l u ∧ LowerFrame s u := by
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  obtain ⟨u,j,c,w,lim,cost,out,fr⟩ :=
    handoff (pick.inputs prev (cur.trans req.cursor)) back.back hit
  exact ⟨u,j,c,pairs,w,lim,cost,out,following prev out fr,(LowerFrame.of_full back.frame).trans fr⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
