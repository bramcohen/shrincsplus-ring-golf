import SignLogCapSeekScan2752
import SignLogCapSeekCommit2752

/-! A scan hit at a nonroot frame, once committed, leaves the frame parked
(docs/reduction/SignLogSeekInvariant2752.md, "Suspension on finite arrays"): scanning
from r, m unequal labels, an equal label at r+m, then the commit of the linked pair as
the frame's next record with STEP kept and CUR at the next opposite slot. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {l : Tree} {s v : M} {n n' : Counts} {i t r m : ℕ}

theorem hit_parked (top : i < 2^height l) (sc : scanning l s n i t r)
    (key : s.getReg .x21 = tag l s (2*i+t%2) (t/2))
    (no : TopSeek.Skipped s m) (fit : r + m < widthAt t) (capOpp : widthAt t ≤ cap l (opp i t))
    (eq : s.getReg .x21 = TopSeek.label s (slot l (opp i t) (r+m)))
    (hl : ∀ a < (t+2)/2, tag l v (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < (t+1)/2, tag l v (2*i+1) b = tag l s (2*i+1) b)
    (old : ∀ j < n i, ∀ ab, linked l s i j ab → linked l v i j ab)
    (new : linked l v i (n i) (orient t (r+m)))
    (count : n' i = n i + 1) (left : n' (2*i) = n (2*i)) (right : n' (2*i+1) = n (2*i+1))
    (step : rd v (fr i+24) = w t) (cur : rd v (fr i+28) = slot l (opp i t) (r+m+1)) :
    parked l v n' i := by
  obtain ⟨⟨sl,sr⟩,mt,_,_,x16,_,_⟩ := sc
  have same := skipped_emitted top x16 key (m := m) (by omega) no
  have mt' : matchesAt l s n i t (r+m) := by
    obtain ⟨len,links⟩ := mt
    refine ⟨?_,fun j ab hj => ?_⟩
    · show (emitted l s i t (r+m)).length = n i
      rw [same]; exact len
    · change (emitted l s i t (r+m))[j]? = some ab at hj
      rw [same] at hj
      exact links j ab hj
  have hit := hit_agrees top (show r+m ≤ cap l (opp i t) by omega) key eq
  refine .inr ⟨t,r+m,⟨left.trans sl,right.trans sr⟩,fit,?_,step,cur,?_⟩
  · rw [agrees_tags hl hr fit]; exact hit
  · exact commit_matches mt' fit hit hl hr old new count

/-- An empty park is waiting at t = 0. -/
theorem empty_waiting (z : n i = 0) (sz : sizes n i 0) (st : rd s (fr i+24) = 0)
    (cu : rd s (fr i+28) = 0) : waiting l s n i 0 := by
  refine ⟨sz,⟨?_,fun j ab hj => ?_⟩,st,cu⟩
  · show (emitted l s i 0 0).length = n i
    rw [emitted_zero_zero,z]; rfl
  · change (emitted l s i 0 0)[j]? = some ab at hj
    rw [emitted_zero_zero] at hj
    simp at hj

/-- A parked frame resumed from its saved cursor is scanning at r+1. -/
theorem parked_scanning {T R : ℕ} (sz : sizes n i (T+1)) (rlt : R < widthAt T)
    (mt : matchesAt l s n i T (R+1)) (st : rd s (fr i+24) = w T)
    (x16 : s.getReg .x16 = slot l (opp i T) (R+1))
    (x20 : s.getReg .x20 = slot l (2*i+T%2) (T/2))
    (x22 : s.getReg .x22 = slot l (opp i T) (widthAt T)) :
    scanning l s n i T (R+1) :=
  ⟨sz,mt,rlt,st,x16,x20,x22⟩

#print axioms hit_parked
#print axioms empty_waiting
end Alias29.U2752.LogHeads.Bucket.Site.S11
