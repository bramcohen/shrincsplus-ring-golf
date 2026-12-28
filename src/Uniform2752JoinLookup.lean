import OwnerLoopSites2752
import TopCombine2752

/-! Lookup from the lower reuse entry. The old list is the START to
COMPLETE interval. A hit appends exactly its original slot address.
A miss leaves the store untouched for the matched handler. -/

namespace Alias29.U2752.JoinLookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LowerSeek (matchedIndex)
open TopCombine
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

def base (b : Word) := TopSeek.loc b (matchedIndex b)
def start (s : MachineState) := read s (s.getReg .x4 + 0)
def old (s : MachineState) (i : Nat) := start s + BitVec.ofNat 64 (32*i)

variable {X : Type} [DecidableEq X] {s : MachineState} {b : Word}

theorem lookup (site : LowerSeek.Site b) (pc : s.pc = addrAt true (base b) 332)
    (nonroot : s.getReg .x4 ≠ s.getReg .x6) (room : Room s)
    (A : List X) (x : X) (unique : A.Nodup)
    (space : span (start s) (32*A.length))
    (last : (read s (s.getReg .x4 + 44)).toNat = (start s).toNat + 32*A.length)
    (pairs : ∀ i (hi : i < A.length), agrees s (old s i) ↔ A[i] = x) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ cycles ≤ 7*A.length+8 ∧
      RegsPreserved [.x8,.x9,.x13] s t ∧
      ((x ∉ A ∧ t.pc = base b ∧ t.mem = s.mem) ∨
       (x ∈ A ∧ Saved s t (old s (A.idxOf x)) ∧
         t.pc = addrAt true (base b) (if moreSpace s then 324 else 351))) := by
  have flow : Flow Signer.image (base b) true := OwnerLoop.flow (.lower site)
  obtain ⟨u,path,next,keep,first,limit⟩ := old_start_shared flow pc nonroot room.frame
  have ptr : u.getReg .x8 = start s := first
  have same (i : Nat) : slot u i = old s i := by rw [slot,ptr]; rfl
  have hit (i : Nat) (hi : i < A.length) : agrees u (slot u i) ↔ A[i] = x := by
    rw [same,← pairs i hi]
    simp only [agrees,keep.read,keep.ptrL,keep.ptrR]
  obtain ⟨t,c,run,cost,regs,exitCase⟩ := oldPairs_shared flow next A.length
    (by rw [ptr]; exact space) (by rw [limit,ptr]; exact last) (keep.room room)
  refine ⟨t,_,path.trans run,by omega,
    keep.kept.trans regs (fun _ h => h) (fun _ h => h),?_⟩
  rcases exitCase with ⟨skipped,_,here,mem⟩ | ⟨i,hi,_,eq,_,here,w,_,_⟩
  · refine Or.inl ⟨?_,here.trans OwnerLoop.at_matched,mem.trans keep.mem⟩
    intro hx
    have lt := List.idxOf_lt_length_iff.mpr hx
    exact (skipped _ lt).2 ((hit _ lt).mpr (List.getElem_idxOf lt))
  · have eqx := (hit i hi).mp eq
    have atIndex : A.idxOf x = i := by rw [← eqx,unique.idxOf_getElem i hi]
    have lim : stop u = stop s := by
      rw [stop,keep.kept .x4 (by decide),keep.read]; rfl
    have more : moreSpace u = moreSpace s := by rw [moreSpace,keep.used,lim]; rfl
    rw [more] at here
    refine Or.inr ⟨eqx ▸ List.getElem_mem hi,?_,here⟩
    rw [atIndex,← same]
    exact keep.saved room w

#print axioms lookup
end Alias29.U2752.JoinLookup
