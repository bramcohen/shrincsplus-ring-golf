import SignOwnerRootRows

/-! Total second-pass owner root search. Nonmatching and previously
offered pairs need no query. The first fresh pair stops at the callback
entry, with the continuation determined by the actual register snapshot. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open TopCombine (Kept)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1500000

variable {s : MachineState} {h : Tree} {l r k : Nat}

theorem scan_right (pc : s.pc = atPC h 324) (w : Cursor s l r k) :
    ∃ t d, Steps image s d d t ∧ d ≤ 23*k+4 ∧ Kept s t ∧
      (Candidate h t ∨ (t.pc = atPC h 322 ∧ Rows t l r)) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨t,e,keep,out⟩ := next_row pc w
    exact ⟨t,_,e,by decide,keep,.inr out⟩
  | succ k ih =>
    obtain ⟨u,d,e,cap,keep,pick|⟨next,cur⟩⟩ := compare pc w
    · exact ⟨u,d,e,by omega,keep,.inl pick⟩
    obtain ⟨t,f,a,lim,m,out⟩ := ih next cur
    exact ⟨t,_,e.trans a,by omega,keep.trans m,out⟩

theorem scan_left (pc : s.pc = atPC h 322) (w : Rows s l r) :
    ∃ t d, Steps image s d d t ∧ d ≤ (23*r+6)*l+2 ∧ Kept s t ∧
      (Candidate h t ∨ t.pc = h.pc 55) := by
  induction l generalizing s with
  | zero =>
    obtain ⟨t,e,keep,out⟩ := exhausted_rows pc w
    exact ⟨t,_,e,by simp,keep,.inr out⟩
  | succ l ih =>
    rw [Nat.mul_succ]
    obtain ⟨u,e,keep,start,cur⟩ := begin_row pc w
    obtain ⟨v,d,b,cap,m,pick|⟨next,row⟩⟩ := scan_right start cur
    · exact ⟨v,_,e.trans b,by omega,keep.trans m,.inl pick⟩
    obtain ⟨t,f,a,lim,z,out⟩ := ih next row
    exact ⟨t,_,(e.trans b).trans a,by omega,(keep.trans m).trans z,out⟩

theorem start_scan (w : Start h s l r) :
    ∃ t d, Steps image s d d t ∧ d ≤ (23*r+6)*l+6 ∧ Kept s t ∧
      (Candidate h t ∨ t.pc = h.pc 55) := by
  obtain ⟨u,e,keep,pc,row⟩ := enter w
  obtain ⟨t,d,a,cap,m,out⟩ := scan_left pc row
  exact ⟨t,_,e.trans a,by omega,keep.trans m,out⟩

theorem resume_scan (pc : s.pc = atPC h 324) (w : Cursor s l r k) :
    ∃ t d, Steps image s d d t ∧ d ≤ 23*k+(23*r+6)*l+6 ∧ Kept s t ∧
      (Candidate h t ∨ t.pc = h.pc 55) := by
  obtain ⟨u,d,e,cap,keep,pick|⟨next,row⟩⟩ := scan_right pc w
  · exact ⟨u,_,e,by omega,keep,.inl pick⟩
  obtain ⟨t,f,a,lim,m,out⟩ := scan_left next row
  exact ⟨t,_,e.trans a,by omega,keep.trans m,out⟩

/-- Search from combine or a resumed right cursor. All intervening
instructions preserve the caller, offer count and memory. -/
theorem search (ready : Ready h s) (hash : Hash) :
    ∃ t, Run hash s t 0 ∧ Kept s t ∧ (Candidate h t ∨ t.pc = h.pc 55) := by
  cases ready with
  | start w =>
    obtain ⟨t,_,e,_,keep,out⟩ := start_scan w
    exact ⟨t,.steps e,keep,out⟩
  | resume pc w =>
    obtain ⟨t,_,e,_,keep,out⟩ := resume_scan pc w
    exact ⟨t,.steps e,keep,out⟩

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
