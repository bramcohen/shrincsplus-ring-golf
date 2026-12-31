import SignLogUpperInsert2752
import SignLogUpperFirst2752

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

def line (l : Layer) (M : ℕ → List Label) (j : ℕ) : Line Label :=
  ⟨agrees (LogHeap.modulus l j),M (2*j),M (2*j+1)⟩

def indices (t : ℕ) (d r : List Rec) :=
  picks (fun i => (slot r i).tag == (slot d (t/2)).tag) 0 r.length

def Track (l : Layer) (q : Line Label) (j n t : ℕ) (cu : BitVec 32)
    (d r : List Rec) : Prop :=
  let p := 2*j + (1 - t%2)
  if cu = 0 then Front q n t []
  else if j = 1 then
    ∃ pre i tail, indices t d r = pre ++ i :: tail ∧
      cu = (recAddr l p i + 28).truncate 32 ∧
      Front q n (t+1) (tail.map (candidate t d r))
  else Front q n (t+1) (partners t d r ((cu.toNat - (lists l p).toNat)/32))

def counter (H : Heap) (n u j : ℕ) :=
  if j = 1 then n else (H.frame j).recs.length + (if j = u then 1 else 0)

def OnTrack (l : Layer) (M : ℕ → List Label) (H : Heap) (n u j : ℕ) :=
  Track l (line l M j) j (counter H n u j) (H.frame j).step (H.frame j).cur
    (H.frame (H.dr j)).recs (H.frame (H.pa j)).recs

def DataAt (l : Layer) (M : ℕ → List Label) (j : ℕ) (rs : List Rec) : Prop :=
  rs.length ≤ (M j).length ∧
    Shows (LogHeap.modulus l (j/2)) rs ((M j).take rs.length)

structure Board (l : Layer) (M : ℕ → List Label) (H : Heap) (n u : ℕ) : Prop where
  clear : H.veto = false
  data : ∀ j, 2 ≤ j → j < count l → DataAt l M j (H.frame j).recs
  track : ∀ j, 1 ≤ j → j < count l / 2 → OnTrack l M H n u j

def Need (M : ℕ → List Label) (H : Heap) (a : ℕ) : Prop :=
  ∀ j, UpPath a j → 2 ≤ j → (H.frame j).recs.length < (M j).length

theorem board_initial (l : Layer) (M : ℕ → List Label) : Board l M (initial l).H 0 0 := by
  refine ⟨rfl,?_,?_⟩
  · intro j _ _
    exact ⟨Nat.zero_le _,rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro j lo _
    have z : counter (initial l).H 0 0 j = 0 := by
      unfold counter
      rw [if_neg (show j ≠ 0 by omega)]
      split <;> rfl
    rw [OnTrack,z]
    exact Front.zero _

theorem need_initial (l : Layer) (pos : ∀ j, 2 ≤ j → j < count l → 0 < (M j).length) :
    Need M (initial l).H (cut l) := by
  intro j up lo
  exact pos j lo (Nat.lt_of_le_of_lt up.le (by cases l <;> decide))

theorem Board.shift (b : Board l M H n u) (a : ℕ) :
    Board l M { H with active := a } n u :=
  ⟨b.clear,b.data,b.track⟩

theorem Need.shift (d : Need M H a) (k : ℕ) : Need M { H with active := k } a := d

theorem Need.restate (d : Need M H a) (t : ℕ) (cu : BitVec 32) :
    Need M (H.restate t cu) a := by
  intro j up lo
  rw [restate_recs]
  exact d j up lo

theorem OnTrack.zero (tr : OnTrack l M H n u j) (z : (H.frame j).cur = 0) :
    Front (line l M j) (counter H n u j) (H.frame j).step [] := by
  unfold OnTrack Track at tr
  simpa only [z,if_true] using tr

theorem OnTrack.move (tr : OnTrack l M H n u j) {n' u' : ℕ}
    (cnt : counter G n' u' j = counter H n u j)
    (st : (G.frame j).step = (H.frame j).step)
    (cu : (G.frame j).cur = (H.frame j).cur)
    (children : (H.frame j).cur ≠ 0 →
      (G.frame (H.dr j)).recs = (H.frame (H.dr j)).recs ∧
      (G.frame (H.pa j)).recs = (H.frame (H.pa j)).recs) : OnTrack l M G n' u' j := by
  have dr : G.dr j = H.dr j := by rw [Heap.dr,Heap.dr,st]
  have pa : G.pa j = H.pa j := by rw [Heap.pa,Heap.pa,st]
  rw [OnTrack,cnt,st,cu,dr,pa]
  by_cases z : (H.frame j).cur = 0
  · simpa only [Track,z,if_true] using tr.zero z
  · rw [(children z).1,(children z).2]
    exact tr

#print axioms board_initial
#print axioms need_initial
#print axioms Board.shift
#print axioms Need.shift
#print axioms Need.restate
#print axioms OnTrack.zero
#print axioms OnTrack.move
end Alias29.U2752.LogHeap.Logical.Upper
