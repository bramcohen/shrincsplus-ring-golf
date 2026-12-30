import SignLogHT3BatchWords2752

/-! See SignLogHT3BatchOccupied2752.md. As in HT3LoopPointerHistory2752,
replay ordinary turns before using their frame equations. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
open Uniform2752.JoinLabel
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1650000

variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256}


open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)

def payloadOffset (d : Word) := d = 0 ∨ d = 8 ∨ d = 16

theorem payloadOffset.le {d : Word} (hd : payloadOffset d) : d.toNat ≤ 16 := by
  rcases hd with rfl|rfl|rfl <;> decide

theorem wordBounds (h : Bounds g p m) (lt : k < g.r+g.cap)
    {d : Word} (hd : payloadOffset d) :
    g.a ≤ (w (g.a+32*k)+d).toNat ∧ (w (g.a+32*k)+d).toNat%8 = 0 ∧
      (w (g.a+32*k)+d).toNat+8 ≤ g.d := by
  have := h.space
  have := h.aligned.2
  have := g.array.2
  have pos : (w (g.a+32*k)).toNat = g.a+32*k := small (by omega)
  have width := hd.le
  have al : d.toNat%8 = 0 := by rcases hd with rfl|rfl|rfl <;> decide
  rw [BitVec.toNat_add_of_lt (by omega),pos]
  omega

structure Payloads (g : HT3.Loop.Layout) (src s : MachineState) (n : Nat) : Prop where
  count : g.r ≤ n ∧ n ≤ g.r+g.cap
  old : ∀ k < g.r, ∀ d, payloadOffset d →
    s.getMem (w (g.a+32*k)+d) = src.getMem (w (g.a+32*k)+d)
  fresh : ∀ k, g.r ≤ k → k < n → bounded s (w (g.a+32*k))

variable {src : MachineState}

theorem Payloads.move (a : Payloads g src s n)
    (same : ∀ k < n, ∀ d, payloadOffset d →
      t.getMem (w (g.a+32*k)+d) = s.getMem (w (g.a+32*k)+d)) : Payloads g src t n := by
  refine ⟨a.count,fun k lt d hd => (same k (lt_of_lt_of_le lt a.count.1) d hd).trans
    (a.old k lt d hd),?_⟩
  intro k lo lt
  have first := same k lt 0 (.inl rfl)
  rw [add_zero] at first
  rw [bounded,first,same k lt 8 (.inr (.inl rfl))]
  exact a.fresh k lo lt

theorem Payloads.append (r : Payloads g src s n) (h : Bounds g p m)
    (live : Live g p m n s xs i j) (out : Matched.Appended b s u a n m) :
    Payloads g src u (n+1) := by
  obtain ⟨prior,added⟩ := appendedWords live h out
  have prev : Payloads g src u n := r.move (fun k lt d hd => prior k lt d hd.le)
  have := live.cur.room
  have := live.limit
  have := r.count.1
  refine ⟨⟨by omega,by omega⟩,prev.old,?_⟩
  intro k lo lt
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with old | rfl
  · exact prev.fresh k lo old
  · exact added

theorem payloadHistory (tr : History im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (r : Payloads g src s n) :
    Payloads g src t (n+c.blocks) := by
  have := g.frame.2.2
  have := g.children.2
  have := g.array.2
  induction tr with
  | finish _ _ _ _ done =>
    apply r.move
    intro k lt d hd
    obtain ⟨pos,_,hi⟩ := wordBounds h (lt_of_lt_of_le lt r.count.2) hd
    exact done.mem _ (by omega) (.inl hi)
  | turn pc live run act rest ih =>
    obtain ⟨_,_,turn⟩ := turn_replay code pc live run act rest
    simp only [ExecCost.add,Nat.zero_add]
    apply ih
    apply r.move
    intro k lt d hd
    obtain ⟨pos,al,hi⟩ := wordBounds h (lt_of_lt_of_le lt r.count.2) hd
    refine mem_of_halves ⟨al,by omega⟩ ?_ ?_
    all_goals exact turn.frame _ ⟨by omega,by omega⟩ (by omega) (by omega)
  | insert _ live _ _ _ _ saved _ _ ih =>
    simp only [ExecCost.add,Nat.zero_add,← Nat.add_assoc]
    exact ih (r.append h live saved)

#print axioms payloadHistory
end Alias29.U2752.SignerLog.HT3Walk
