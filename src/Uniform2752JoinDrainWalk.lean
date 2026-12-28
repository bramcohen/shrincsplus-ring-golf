import Uniform2752JoinDrainBegin
import Uniform2752JoinDrainCell

/-! Exhaust the two physical lists in row order. A resumed callback advances exactly one additional fresh pair. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

theorem row_scan (g : Grid p l d) (v : Book l a d)
    (r : Inner l d s) (L : Rows d a (s.getReg .x29) (x::xs))
    (R : Cols d a (s.getReg .x31) ys) (env : Environment l s) (positive : 0 < slots s)
    (n : Nat) (rest : ∀ t, Left l d t → Rows d a (t.getReg .x29) xs →
      Environment l t → 0 < slots t → Finish h p l t n) :
    Finish h p l s ((ys.filter (takes a l d x)).length+n) := by
  induction ys generalizing s with
  | nil =>
    have last : rightMore s = false := by
      rw [rightMore,r.kids,r.heap.read_eq (by decide)]
      change (s.getReg .x31).ult (rightEnd d) = false
      have ends := R.1.1
      simp [BitVec.ult,ends]
    obtain ⟨t,e,w,next,inc⟩ := next_left g r last
    have finish := rest t next (L.next inc) (w.env env) (by rw [w.slots_eq];exact positive)
    simpa using finish.free e w env positive
  | cons y ys ih =>
    have more : rightMore s = true := by
      rw [rightMore,r.kids,r.heap.read_eq (by decide)]
      change (s.getReg .x31).ult (rightEnd d) = true
      rw [BitVec.ult,decide_eq_true_eq,R.1.1,List.length_cons]
      omega
    have sum : ((y::ys).filter (takes a l d x)).length+n =
        (takes a l d x y).toNat+((ys.filter (takes a l d x)).length+n) := by
      cases eq : takes a l d x y <;> simp [eq]
      omega
    rw [sum]
    rcases advance_one (h := h) g v r more L R env positive
      ((ys.filter (takes a l d x)).length+n) with done | ⟨t,pre,next,inc,same⟩
    · exact done
    exact (ih next (by rw [same];exact L) (R.next inc) pre.env pre.positive).pre pre

theorem all_rows (g : Grid p l d) (v : Book l a d)
    (r : Left l d s) (L : Rows d a (s.getReg .x29) xs)
    (env : Environment l s) (positive : 0 < slots s) :
    Finish h p l s (charges a l d xs (vector (a.child 3))) := by
  induction xs generalizing s with
  | nil =>
    have last : leftMore s = false := by
      rw [leftMore,r.limit]
      have ends := L.1.1
      simp [BitVec.ult,ends]
    exact finish_empty r last env positive
  | cons x xs ih =>
    have more : leftMore s = true := by
      rw [leftMore,r.limit,BitVec.ult,decide_eq_true_eq,L.1.1,List.length_cons]
      omega
    obtain ⟨t,e,w,next,stay,first⟩ := row_at g r more
    rw [charges_cons]
    apply Finish.free _ e w env positive
    exact row_scan g v next (by rw [stay];exact L) (by rw [first];exact v.cols)
      (w.env env) (by rw [w.slots_eq];exact positive) _ (fun _ => ih)

theorem scan_all (g : Grid p l d) (v : Book l a d)
    (r : Started l d s) (env : Environment l s) (positive : 0 < slots s) :
    Finish h p l s (remainingPairs a l (stepAt d 1)).length := by
  obtain ⟨t,e,w,next,first⟩ := opened_at g r
  rw [← charges_eq]
  exact (all_rows g v next (by rw [first];exact v.rows) (w.env env)
    (by rw [w.slots_eq];exact positive)).free e w env positive

#print axioms scan_all

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
