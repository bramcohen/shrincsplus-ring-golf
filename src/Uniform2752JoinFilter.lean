import OwnerBatch2752
import OwnerBatchSkip2752
import Uniform2752JoinOffers

/-! The lower-tree filter is inert on clean records, including the
packed pointer words and USED. At the root, the actual skip branch
tests the same normalized pointer rectangle as JoinOffers. -/

namespace Alias29.U2752.JoinFilter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopBatch
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {s t : MachineState} {b : Word} {d f a n j : Nat} {xs : List Nat}

def cleanItems (xs : List Nat) : Items := xs.map fun x => (x,0)

theorem intact (xs : List Nat) : survivors (cleanItems xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem listed (out : TopBatch.Output s j xs)
    (ok : ∀ x ∈ xs, Valid (x+28) ∧ x+32 ≤ d ∧ read s (x+28) = 0) :
    Listed s d j (cleanItems xs) := by
  induction xs generalizing j with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨v,h,e⟩ := ok x (by simp)
    exact ⟨out.1,v,h,e,ih out.2 (fun y hy => ok y (List.mem_cons_of_mem _ hy))⟩

theorem lookup (out : TopBatch.Output s d xs) (i : Nat) (hi : i < xs.length) :
    read s (d+4*i) = xs[i] := by
  induction xs generalizing d i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact out.1
    | succ i =>
      rw [show d+4*(i+1) = d+4+4*i by omega]
      exact ih out.2 i (Nat.lt_of_succ_lt_succ hi)

theorem preserved {pair next : Word} (out : TopBatch.Output s d xs)
    (used : read s (f+52) = d+4*xs.length) (al : d%4 = 0)
    (e : FilteredAt pair next s t f d (cleanItems xs)) :
    ∀ q, Valid q → read t q = read s q := by
  intro q valid
  by_cases eq : q = f+52
  · rw [eq,e.used,intact,used]
  by_cases edge : q < d ∨ d+4*xs.length ≤ q
  · exact e.words q valid eq (by rw [intact]; exact edge)
  have data := e.data
  rw [intact] at data
  have := valid.1
  have hi : (q-d)/4 < xs.length := by omega
  exact (show read t q = xs[(q-d)/4] by
    simpa only [show d+4*((q-d)/4) = q by omega] using lookup data _ hi).trans
    (by simpa only [show d+4*((q-d)/4) = q by omega] using (lookup out _ hi).symm)

theorem filter_run (site : LowerSeek.Site b) (pc : s.pc = loc b (matchedIndex b+127))
    (root : s.getReg .x4 ≠ s.getReg .x6) (base : s.getReg .x4 = w f)
    (lo : 64 ≤ f) (hal : f%4 = 0) (away : f+56 ≤ d)
    (ptr : read s (f+48) = d) (al : d%4 = 0)
    (out : TopBatch.Output s d xs) (used : read s (f+52) = d+4*xs.length)
    (bound : d+4*xs.length ≤ 2^24)
    (ok : ∀ x ∈ xs, Valid (x+28) ∧ x+32 ≤ d ∧ read s (x+28) = 0) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ 10+8*xs.length ∧
      FilteredAt (loc b (matchedIndex b+79)) b s t f d (cleanItems xs) ∧
      TopBatch.Output t d xs ∧ ∀ q, Valid q → read t q = read s q := by
  have len : (cleanItems xs).length = xs.length := by simp [cleanItems]
  obtain ⟨t,path,e⟩ := OwnerBatch.filter_run (.lower site) pc root base lo hal away ptr al
    (listed out ok) (by rw [len]; exact used) (by rw [len]; exact bound)
  refine ⟨t,_,path,?_,e,by simpa only [intact] using e.data,preserved out used al e⟩
  unfold price endCost
  rw [len,intact]
  split <;> omega

theorem finish_tip (site : LowerSeek.Site b) (pc : s.pc = loc b (matchedIndex b+60))
    (mode : s.getReg .x7 ≠ 0) (tip : Tip s f a n d)
    (clear : ∀ x ∈ tips a n, read s (x+28) = 0) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ 21+13*n ∧
      FinishedAt (loc b (matchedIndex b+79)) b s t f a n d ∧
      read t (f+52) = d+4*n ∧ TopBatch.Output t d (tips a n) := by
  have clean : tipItems s a n = cleanItems (tips a n) := by
    apply List.map_congr_left
    intro x hx
    exact congrArg (fun v => (x,v)) (clear x hx)
  obtain ⟨t,path,e⟩ := OwnerBatch.finish_tip (.lower site) pc mode tip
  refine ⟨t,_,path,OwnerBatch.tip_bound _ _ _ _,e,?_,?_⟩
  · rw [e.used,clean,intact,tips_length]
  · simpa only [clean,intact] using e.data

open OwnerBatch (rounds childStart skipCost skipClob)

theorem root (site : LowerSeek.Site b) (pc : s.pc = loc b (matchedIndex b+93))
    (atRoot : s.getReg .x4 = s.getReg .x6)
    (frame : Span (s.getReg .x6) 64) (kids : Span (s.getReg .x28) 128)
    {p : Uniform2752.JoinReuse.Pair}
    (left : (s.getReg .x17).toNat = (childStart s 0).toNat + 32*p.1)
    (right : (s.getReg .x18).toNat = (childStart s 64).toNat + 32*p.2) :
    ∃ t, Steps Signer.image s (skipCost s) (skipCost s) t ∧
      t.pc = (if Uniform2752.JoinOffers.fresh (rounds s).toNat p then
        loc b (matchedIndex b+144) else loc b (matchedIndex b+85)) ∧
      RegsPreserved skipClob s t ∧ t.mem = s.mem := by
  obtain ⟨t,path,next,regs,mem⟩ := OwnerBatch.root_pair (.lower site) pc atRoot frame kids
  refine ⟨t,path,?_,regs,mem⟩
  have fresh : Uniform2752.JoinOffers.fresh (rounds s).toNat p = true ↔
      ¬ OwnerBatch.skipped s = true := by
    rw [OwnerBatch.skipped_iff left right]
    simp [Uniform2752.JoinOffers.fresh]
    omega
  rw [next,if_congr fresh rfl rfl,ite_not]

#print axioms filter_run
#print axioms finish_tip
#print axioms root
end Alias29.U2752.JoinFilter
