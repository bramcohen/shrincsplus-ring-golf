import SignLogCapChildFilter2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket (Record)
open Alias29.U2752.LogHeads.Bucket.Site (Pool ChildReady ControlMemory)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (loc word)
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {l : OwnerOffer.Tree} {entry s t u : MachineState} {j n k m i : Nat}
  {x y : RowLabel} {ys rest : List RowLabel} {P : Word → Prop} {hdr pos : Word}

theorem AtRow.filteredMiss (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k)
    (h : Hash) (deep : 1 < j) (tags : Tagged s j n k m x ys)
    (empty : ys.filter (sameTag m x) = []) (room : openAt s j) :
    ∃ u, Prefix SignerLog.image h ownerStop t u (4*(count n-k)+36) ∧ u.pc = l.seek ∧
      u.getReg .x4 = framePtr (source j (n+1)) ∧
      word u (framePtr j) 24 = atByte (n+1) ∧ word u (framePtr j) 28 = 0 ∧
      (∀ z, z ≠ framePtr j+24 → u.getMem z = s.getMem z) ∧
      RegsPreserved (.x1 :: TopSeek.scratch) s u := by
  obtain ⟨v,run,pc,row,step,cur⟩ := a.logMiss b h deep (tags.exhausted empty)
  have keep (z : Word) (hz : z ≠ framePtr j+24) : v.getMem z = s.getMem z :=
    (row.keep z (by rw [TopSeek.stateAddr,a.ptr]; exact hz)).trans (congrFun a.mem z)
  have early (off : Nat) (lt : off = 4 ∨ off = 8 ∨ off = 16) :
      word v (framePtr j) off = word s (framePtr j) off := by
    unfold word
    rw [keep _ (by
      intro eq
      have bad := add_left_cancel eq
      rcases lt with rfl|rfl|rfl <;> exact absurd bad (by decide))]
  have size := b.small
  have regs : RegsPreserved (.x1 :: TopSeek.scratch) s v := by
    intro z hz
    exact (row.regs z hz).trans (a.regs z (fun bad => hz (List.mem_cons_of_mem _ bad)))
  have av : Parent v j (n+1) :=
    ⟨b.low,b.high,(regs _ (by decide)).trans b.root,(regs _ (by decide)).trans b.pass,
      (early 16 (by decide)).trans b.left,by
        rw [step,atByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]⟩
  have openV : openAt v j := by
    right
    rw [early 4 (by decide),early 8 (by decide)]
    exact room.resolve_left (by omega)
  obtain ⟨u,path,next,node,same⟩ :=
    av.descendLog h deep pc (row.frame.trans a.ptr) openV cur
  rw [show 4*(count n-k)+36 = 4*(count n-k)+18+18 by omega]
  refine ⟨u,run.trans path,next,node,?_,?_,fun z hz => (congrFun same.mem z).trans (keep z hz),?_⟩
  · rw [word,MachineState.getMem,same.mem]; exact step
  · rw [word,MachineState.getMem,same.mem]; exact cur
  · intro z hz
    exact (same.regs z (fun bad => hz (List.mem_cons_of_mem _ bad))).trans (regs z hz)

end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
