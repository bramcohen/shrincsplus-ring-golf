import SignLogA5RootPair2752
import SignLogA5ReachFull2752

/-! Two budgets on the physical diagonal. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height Lazy)
open Attached.Route (height)
open Cache (Slot)
open Reserve (rank heapBlocks suffix)
open Alias29.U2752.LogCap.OwnerPass (slots pad LocalOffer Checkpoints)
open RowWindow (Charge)
open Signer.TopTokens (mark)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

abbrev frame (x : Paid) := LogCap.OwnerFrame x.entry x.tree x.h (mark x.roots) x.fs x.i x.j x.p
abbrev exitAt (x : Paid) := LogCap.CallerExit x.entry x.tree x.h (mark x.roots) x.fs x.i x.j x.p

def ordinary (b m : ℕ) (s : MachineState) : ℕ := m + 40 * slots s + 39 * b

structure Suspended (x : Paid) (h : Height) (s : MachineState) (b m : ℕ) : Prop where
  pending : ∃ (A c : ℕ → ℕ) (L : Finset (Slot h)) (u : MachineState) (n : ℕ),
    Charge x.h s u 0 19 ∧ StableWords s u ∧ u.getReg .x2 = 0x18d0 ∧
    RootBucket x h A c L u u n ∧ n+1 < 2^21 ∧ Stores.Owner.Heap.Drawn c 1 n ∧
    b = heapBlocks h u c ∧ m = rank A c L u 1 + 37

inductive State (x : Paid) (h : Height) (s : MachineState) : ℕ → ℕ → Prop where
  | resume {b m : ℕ} (r : Suspended x h s b m) : State x h s b m
  | seek {A c : ℕ → ℕ} {L : Finset (Slot h)} {j : ℕ} (node : Seeking x A c L s s j) :
      State x h s (heapBlocks h s c) (rank A c L s j)
  | fresh {A c : ℕ → ℕ} {L : Finset (Slot h)} {j n : ℕ} (row : NewRow x A c L s s j n) :
      State x h s (heapBlocks h s c) (rank A c L s j + suffix n 0)

def checkpoints (x : Paid) (h : Height) (a : MachineState) : Checkpoints :=
  fun B O s => Held a a s s ∧ ∃ b m, State x h s b m ∧ b ≤ B ∧ ordinary b m s ≤ O

def Turn (x : Paid) (h : Height) (a s : MachineState) (b o : ℕ) : Prop :=
  ∃ v c d, Charge x.h s v c d ∧
    ((exitAt x v ∧ c ≤ b ∧ d ≤ o) ∨
      (frame x v ∧ slots v = slots s ∧ pad v = pad s ∧
        ∃ b' o', c+b' ≤ b ∧ d+o' ≤ o ∧
          ((checkpoints x h a b' o' v ∧ b'+o' < b+o) ∨
            LocalOffer x.h (checkpoints x h a) b' o' v)))

variable {h : Height} {x : Paid} {a s : MachineState} {b o B O : ℕ}

theorem Turn.raise (r : Turn x h a s b o) (hb : b ≤ B) (ho : o ≤ O) :
    Turn x h a s B O := by
  obtain ⟨v,c,d,run,stop|next⟩ := r
  · exact ⟨v,c,d,run,.inl ⟨stop.1,by omega,by omega⟩⟩
  obtain ⟨fr,num,small,i,j,le,cap,out⟩ := next
  refine ⟨v,c,d,run,.inr ⟨fr,num,small,i,j,by omega,by omega,?_⟩⟩
  rcases out with ⟨atV,lt⟩|offer
  · exact .inl ⟨atV,by omega⟩
  · exact .inr offer

theorem start (init : LogCap.FirstSeek x.p s a)
    {old d : MachineState} {n k : ℕ} (ring : Attached.Route.Ring LogCap.extra old d x.p n k s)
    (fr : frame x a) : checkpoints x (height x.p) a 788936 461930429 a := by
  obtain ⟨_,_,_,_,_,carry⟩ := fr
  have small : pad a < 14 := by rw [init.fresh.amount.2.1]; decide
  have held : Held a a a a :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,
      carry.counts,carry.counts,rfl,rfl,small,rfl,rfl⟩
  obtain ⟨blocks,cycles⟩ := init.balances
  exact ⟨held,_,_,.seek (diagonalSeek (x := x) init ring),blocks,by unfold ordinary; omega⟩

#print axioms Turn.raise
#print axioms start
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live.Physical
