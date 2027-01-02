import SignLogCapChildRowIndex2752
import SignLogCapWalkPartnersSteps2752
import SignLogCapWalkPartner2752

/-! One partner scan from a nonroot scan cut as installed `Steps`: the
least hit, or exhaustion of the partner row. Cuts 3 and 4 of
docs/reduction/Carbon3OwnerWalkLive.md, section 2.4.

Hypotheses: none. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Stores.OwnerOffer (Tree)
open SignerLog (image)
open SignerLog.Scan.PathWindow.OwnerPair (paidFound paidExhausted_range)
open TopSeek (loc Span current limit label stateAddr incWord)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : Tree} {s : MachineState} {n : Nat}

theorem RowStart.hitSteps (r : RowStart l s) (no : Bypassed s n) (p : Available s n)
    (eq : label s (current s) = label s (TopSeek.slot s n)) :
    ∃ t, Steps image s (4*n+22) (4*n+22) t ∧ t.pc = loc l.seek 90 ∧
      RowWrite s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((TopSeek.slot s n+32).truncate 32)) ∧
      t.getReg .x17 = (if s.getReg .x14 != 0 then TopSeek.slot s n else current s) ∧
      t.getReg .x18 = (if s.getReg .x14 != 0 then current s else TopSeek.slot s n) := by
  obtain ⟨u,pre,pc,a⟩ := toPartnersSteps r.pc r.mode r.deep r.partner r.drawn r.active
  obtain ⟨t,path,next,out,left,right⟩ := paidFound pc (by rw [a.frame]; exact r.frame)
    (a.skipped no) (a.present p) (by rw [a.tag,a.atLabel]; exact eq)
  have write := a.write out
  rw [stateAddr,a.frame,MachineState.getMem,a.mem,a.same] at write
  rw [a.side,a.same,a.draw] at left right
  rw [show 4*n+22 = 13+(4*n+9) by omega]
  exact ⟨t,pre.trans path,next,write,left,right⟩

theorem RowStart.missSteps (r : RowStart l s) (no : Bypassed s n)
    (stop : (TopSeek.slot s n).ult (limit s) = false) :
    ∃ t, Steps image s (4*n+18) (4*n+18) t ∧ t.pc = l.seek ∧ RowWrite s t (incWord s) ∧
      t.getReg .x13 = s.getReg .x13 + 1 := by
  obtain ⟨u,pre,pc,a⟩ := toPartnersSteps r.pc r.mode r.deep r.partner r.drawn r.active
  obtain ⟨t,path,next,out,inc⟩ := paidExhausted_range pc (by rw [a.frame]; exact r.frame)
    (a.skipped no) (by rw [a.same,a.stop]; exact stop)
  have write := a.write out
  rw [incWord,stateAddr,a.frame,a.step,MachineState.getMem,a.mem] at write
  rw [a.step] at inc
  rw [show 4*n+18 = 13+(4*n+5) by omega]
  exact ⟨t,pre.trans path,next,write,inc⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc current limit label stateAddr incWord)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (RowStart RowWrite)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {l : OwnerOffer.Tree} {s t : MachineState} {j n k : Nat}

/-- The two sides of a hit: the supplier's draw and the partner. -/
def Sides (t : MachineState) (x y : Word) : Prop :=
  (t.getReg .x17 = x ∧ t.getReg .x18 = y) ∨ (t.getReg .x17 = y ∧ t.getReg .x18 = x)

theorem AtRow.scanPaid (a : AtRow (siteHeight l) s t j n k) (b : Row s j n k) (deep : 1 < j)
    (le : k ≤ count n) :
    (∃ i u, k+i < count n ∧ missed s j n k i ∧ equal s j n (k+i) ∧
      Steps SignerLog.image t (4*i+22) (4*i+22) u ∧ u.pc = loc l.seek 90 ∧
      RowWrite t u (replaceWord32 (t.getMem (stateAddr t)) 1
        ((partner s j n (k+i)+32).truncate 32)) ∧
      Sides u (drawn s j n) (partner s j n (k+i))) ∨
    (∃ u, missed s j n k (count n - k) ∧
      Steps SignerLog.image t (4*(count n-k)+18) (4*(count n-k)+18) u ∧ u.pc = l.seek ∧
      RowWrite t u (incWord t) ∧ u.getReg .x13 = t.getReg .x13 + 1) := by
  classical
  have start := a.logStart b deep
  by_cases ex : ∃ i, k+i < count n ∧ equal s j n (k+i)
  · left
    have spec := Nat.find_spec ex
    have least : missed s j n k (Nat.find ex) :=
      fun m hm e => Nat.find_min ex hm ⟨by have := spec.1; omega, e⟩
    obtain ⟨u,run,pc,w,x17,x18⟩ := start.hitSteps (a.logSkip b (by have := spec.1; omega) least)
      (a.logAvailable b spec.1) ((a.logTest b _).mpr spec.2)
    refine ⟨Nat.find ex,u,spec.1,least,spec.2,run,pc,?_,?_⟩
    · rw [a.logSlot] at w; exact w
    · rw [a.logSlot,a.logDraw b] at x17 x18
      by_cases c : t.getReg .x14 != 0
      · rw [if_pos c] at x17 x18; exact .inr ⟨x17,x18⟩
      · rw [if_neg c] at x17 x18; exact .inl ⟨x17,x18⟩
  · right
    have none : missed s j n k (count n - k) := fun m hm e => ex ⟨m, by omega, e⟩
    have stop : (TopSeek.slot t (count n - k)).ult (limit t) = false := by
      rw [a.logSlot,a.logStop b,show k + (count n - k) = count n by omega]
      simp [BitVec.ult]
    obtain ⟨u,run,pc,w,inc⟩ := start.missSteps (a.logSkip b (by omega) none) stop
    exact ⟨u,none,run,pc,w,inc⟩

#print axioms AtRow.scanPaid
end Alias29.U2752.Signer.Scan.Stores.Owner.Lazy
