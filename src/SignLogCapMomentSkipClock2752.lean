import SignLogCapMomentSkipRoute2752
import SignLogCapMomentTail2752

/-! SkipFirstReturn2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan (TFixed atHash reply)

variable {D : Finset Query} (sk : SecretKey) (tree : Sample D → MachineState)
    (mark : Sample D → Mark)

theorem ready_clock {r i j : ℕ} {x : Sample D}
    (op : runOpen sub sk x r)
    (ready : readyOf sub sk tree mark x i j (runState sub sk x r)) :
    runBlocks sub sk x (r+12) = runBlocks sub sk x r ∧
    runBlocks sub sk x (r+13) = runBlocks sub sk x r + 1 := by
  obtain ⟨_,d⟩ := ready
  have scan := LogCap.call d
  let h := hashOf x
  let t := runState sub sk x r
  have splitB (k : ℕ) :
      runBlocks sub sk x (r+k) = runBlocks sub sk x r +
        (evalWithAnswerFn h (execute (sub.image .sign) k t)).compressions := by
    have splitE : runAt sub sk x (r+k) =
        (evalWithAnswerFn h (execute (sub.image .sign) k t)).charge
          (runAt sub sk x r).cycles (runAt sub sk x r).compressions := by
      change evalWithAnswerFn h (execute (sub.image .sign) (r+k) (entryOf sub sk x)) = _
      rw [evaluated_execute_split]
      exact if_pos op
    unfold runBlocks
    rw [splitE] <;> rfl
  have zero : (evalWithAnswerFn h (execute (sub.image .sign) 12 t)).compressions = 0 := by
    rw [show 12 = 0+12 by decide,scan.prep.execute 0,evalWithAnswerFn_map] <;> rfl
  have one : (evalWithAnswerFn h (execute (sub.image .sign) 13 t)).compressions = 1 := by
    rw [show 13 = 0+1+12 by decide,scan.execute h 0] <;> rfl
  rw [splitB 12,splitB 13,zero,one]
  exact ⟨rfl,rfl⟩

theorem no_mid_scan {x : Sample D} {n u i j : ℕ}
    (op : runOpen sub sk x n)
    (start : readyOf sub sk tree mark x i j (runState sub sk x n))
    (cost : runBlocks sub sk x u ≤ runBlocks sub sk x n + 1)
    (last : (runOpen sub sk x u ∧ readyOf sub sk tree mark x (i+1) j (runState sub sk x u)) ∨
        ¬ runOpen sub sk x u)
    {r k : ℕ} (nr : n < r) (ru : r < u) (hr : runOpen sub sk x r)
    (middle : readyOf sub sk tree mark x (i+1) k (runState sub sk x r)) : False := by
  have first := (ready_clock sk tree mark op start).2
  obtain ⟨before,after⟩ := ready_clock sk tree mark hr middle
  have pad : runBlocks sub sk x (u+12) = runBlocks sub sk x u := by
    rcases last with ⟨hu,ready⟩ | halt
    · exact (ready_clock sk tree mark hu ready).1
    · exact runBlocks_stable sk halt (Nat.le_add_right _ _)
  have left := runBlocks_mono sub sk x (show n+13 ≤ r+12 by omega)
  have right := runBlocks_mono sub sk x (show r+13 ≤ u+12 by omega)
  rw [first,before] at left
  rw [after,pad] at right
  omega

#print axioms ready_clock
#print axioms no_mid_scan

end
end Alias29.U2752.LogCap.Price
