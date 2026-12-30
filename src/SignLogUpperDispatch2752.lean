import SignLogUpperRootStep2752

/-! See SignLogUpperBoard2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

variable {x : Index} {L : Ledger} {k : ℕ}

theorem internal_case (hc : seekCase l H = .descend ∨ seekCase l H = .row) :
    H.active < count l / 2 := by
  have four := count_four l
  by_cases root : H.active = 1
  · omega
  by_contra bad
  have tip : count l / 2 ≤ H.active := by omega
  unfold seekCase at hc
  rw [if_neg root,if_pos tip] at hc
  split at hc <;> rcases hc with e|e <;> cases e

theorem Walk.seek (size : Sizes l M) (live : Live l I ⟨H,.seek,L⟩ s)
    (w : Walk l M ⟨H,.seek,L⟩ (x::xs)) :
    Walk l M (seekNext l H L) (x::xs) := by
  have seek : AtSeek l I H s := live.1.1
  have ⟨lo,hi⟩ := seek.active
  have sh : Shape l H none := live.1.2.2
  obtain ⟨n,b,need,d⟩ := w
  unfold seekNext
  cases e : seekCase l H with
  | full =>
    have ne := full_ne e
    have two : 2 ≤ H.active := by omega
    have room : H.top.recs.length < capacity l H.active :=
      Nat.lt_of_lt_of_le (need _ (UpPath.self _) two) (size.cap _ two hi)
    unfold seekCase at e
    rw [if_neg ne,if_neg (Nat.not_le_of_lt room)] at e
    split_ifs at e <;> cases e
  | tip => exact ⟨n,b,need,d⟩
  | row => exact ⟨n,b,need,d⟩
  | descend =>
    have join := internal_case (.inl e)
    have more := size.demand d need lo join
    exact ⟨n,b.shift H.supplier,b.descend sh need lo join (descend_facts e).1 more,d⟩

theorem Walk.row (size : Sizes l M) (live : Live l I ⟨H,.row,L⟩ s)
    (w : Walk l M ⟨H,.row,L⟩ (x::xs)) (h : Hash) :
    Walk l M (succ l I h ⟨H,.row,L⟩) (x::xs) := by
  obtain ⟨here,_,hc,_⟩ := live.1.1
  have sh : Shape l H none := live.1.2.2
  have lo := here.active.1
  have hi := internal_case (.inr hc)
  obtain ⟨n,b,need,d⟩ := w
  rw [succ_row]
  split
  next two =>
    exact b.row size need d two hi (sh.partner _ lo hi) (b.row_front two hi (row_cur hc)) L
  next small =>
    have one : H.active = 1 := by omega
    have top : H.top = H.frame 1 := by rw [Heap.top,one]
    have nz : (H.frame 1).cur ≠ 0 := top ▸ row_cur hc
    exact b.root_step size need d one (b.root_front size nz) L

theorem Walk.resume (size : Sizes l M) (live : Live l I ⟨H,.resume k,L⟩ s)
    (w : Walk l M ⟨H,.resume k,L⟩ (x::xs)) (h : Hash) :
    Walk l M (succ l I h ⟨H,.resume k,L⟩) (x::xs) := by
  have ret : AtResume l I H s k := live.1.1
  have ⟨two,lt⟩ := ret.active
  have sh : Shape l H (some k) := live.1.2.2
  have lo : 1 ≤ H.active/2 := by omega
  have even : count l % 2 = 0 := by cases l <;> decide
  have hi : H.active/2 < count l / 2 := by omega
  have z := sh.resume_facts.2.2.1
  have made : H.made (some k) (H.active/2) := .inr ⟨rfl,rfl⟩
  obtain ⟨n,b,need,d⟩ := w
  have front := b.charge sh lo hi z made (size.demand d need lo hi)
  have pop : Board l M H.popped n 0 := b.shift _
  have up : Need M H.popped H.popped.active := need.shift _
  rw [succ_resume]
  split
  next deep =>
    have ge : 2 ≤ H.active/2 := by omega
    have cnt : counter H n 0 (H.active/2) = (H.frame (H.active/2)).recs.length := by
      unfold counter
      rw [if_neg (show H.active/2 ≠ 1 by omega),if_neg (show H.active/2 ≠ 0 by omega)]
    rw [cnt] at front
    exact pop.row size up d ge hi (sh.partner _ lo hi) front L
  next shallow =>
    have one : H.active/2 = 1 := by omega
    rw [one] at z front
    exact pop.root_step size up d one (root_start (H := H) z front) L

#print axioms internal_case
#print axioms Walk.seek
#print axioms Walk.row
#print axioms Walk.resume
end Alias29.U2752.LogHeap.Logical.Upper
