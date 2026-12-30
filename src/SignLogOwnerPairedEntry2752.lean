import SignLogHeadEntry2752
import SignLogOwnerPairedAppend2752

/-! Include the seven indexed dispatch instructions and follow the
common chain after a successful append. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.LogHeads.Append (Chain Accept Pending parent bucket loaded indexed entrySite)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q : Word} {xs : List Word}

structure Indexed (s : MachineState) (xs : List Word) (q : Word) : Prop where
  pc : s.pc = 0x3c54
  valid : accessValid (s.getReg .x4 + 20) 4 = true
  limit : accessValid (s.getReg .x4 + 8) 4 = true
  near : parent s = s.getReg .x6
  chain : Chain s (bucket s) xs q

theorem paired_entry (a : Candidates s t xs) (l : Indexed s xs q) (r : Indexed t xs q) :
    ∃ u v i j, Steps SignerLog.image s i i u ∧ Steps SignerLog.image t j j v ∧
      i ≤ 2567 ∧ j ≤ 2567 ∧ Appended (Alias29.U2752.LogHeads.Append.loaded s) (Alias29.U2752.LogHeads.Append.loaded t) u v q xs := by
  obtain ⟨u,i,left,hi,lu⟩ := indexed entrySite LogHeads.appendSite l.pc l.valid l.limit l.near l.chain
  obtain ⟨v,j,right,hj,rv⟩ := indexed entrySite LogHeads.appendSite r.pc r.valid r.limit r.near r.chain
  have next : Candidates (Alias29.U2752.LogHeads.Append.loaded s) (Alias29.U2752.LogHeads.Append.loaded t) xs := ⟨a.link,a.address,a.low,a.high,a.labels⟩
  exact ⟨u,v,i,j,left,right,hi,hj,next.matched lu rv⟩

theorem Appended.extend (out : Appended s t u v q xs) (a : Candidates s t xs)
    (l : Chain s p xs q) (r : Chain t p xs q)
    (lp : Pending s q (s.getReg .x8)) (rp : Pending t q (t.getReg .x8))
    (ok : Accept s xs 256) :
    Chain u p (xs ++ [s.getReg .x8]) (s.getReg .x8+28) ∧
    Chain v p (xs ++ [s.getReg .x8]) (s.getReg .x8+28) := by
  have right := out.right.extended r rp (a.accept.mpr ok)
  rw [a.address] at right
  exact ⟨out.left.extended l lp ok,right⟩

theorem Appended.unchanged (out : Appended s t u v q xs) (a : Candidates s t xs)
    (l : Chain s p xs q) (r : Chain t p xs q) (bad : ¬ Accept s xs 256) :
    Chain u p xs q ∧ Chain v p xs q :=
  ⟨out.left.unchanged l bad,out.right.unchanged r (fun e => bad (a.accept.mp e))⟩

#print axioms paired_entry
#print axioms Appended.extend
#print axioms Appended.unchanged
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
