import SignLogHeadPartner2752

/-! The saved CUR addresses the remaining chain in the post-store memory. -/
namespace Alias29.U2752.LogHeads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {q d p a : Word} {xs : List Word}

namespace Append

theorem Chain.write (h : Chain s q xs d) (valid : accessValid a 4 = true)
    (first : a ≠ q) (apart : ∀ x ∈ xs, a ≠ x+28) (v : BitVec 32) :
    Chain (s.setWord32 a v) q xs d := by
  induction h with
  | nil ok zero => exact .nil ok ((other_link valid ok first v).trans zero)
  | cons ok read node _ ih =>
    exact .cons ok ((other_link valid ok first v).trans read) node
      (ih (apart _ (List.mem_cons_self ..)) (fun x hx => apart x (List.mem_cons_of_mem _ hx)))

end Append

namespace Scan
open Alias29.U2752.LogHeads.Append

theorem tail (h : Ready s) (chain : Chain s (selected s) (p::xs) d) (out : Result s t)
    (apart : ∀ x ∈ p::xs, cur s ≠ x+28) (fits : ((p+28).truncate 32).zeroExtend 64 = p+28)
    (nz : p+28 ≠ 0) :
    saved t = p+28 ∧ selected t = p+28 ∧ Chain t (selected t) xs d := by
  obtain ⟨_,_,mem,rest⟩ := found chain out
  have pos : cur t = cur s := congrArg (· + 28) (out.regs .x4 (by decide))
  have link : saved t = p+28 := by
    unfold saved pointer
    rw [pos]
    have get : t.getWord32 (cur s) =
        (s.setWord32 (cur s) ((p+28).truncate 32)).getWord32 (cur s) := by
      simp only [WordMem.getWord32_eq,MachineState.getMem,mem]
    rw [get,WordMem.getWord32_setWord32_same]
    exact fits
  have next : selected t = p+28 := by rw [selected,link,if_neg nz]
  refine ⟨link,next,?_⟩
  rw [next]
  exact (rest.write h.cursor (apart p (List.mem_cons_self ..))
    (fun x hx => apart x (List.mem_cons_of_mem _ hx)) ((p+28).truncate 32)).keep mem

end Scan
end Alias29.U2752.LogHeads
