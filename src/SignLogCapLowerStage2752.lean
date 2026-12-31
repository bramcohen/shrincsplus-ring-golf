import SignLogCapLowerArena2752
import SignLogCapLowerKeepTag2752
import SignLogCapLowerAppend2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t : MachineState} {j k n m : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)

open OwnerMatched.Meter (pending)
variable {a : Account}

structure Staged (l : Layer) (a : Account) (j : Nat) (s : MachineState) : Prop where
  forest : Forest l (a.bump j) s
  row : j = 2 ∨ j = 3
  indexed : ∀ k, k = 2 ∨ k = 3 → ∃ ps ends, Resident l k (a.len k) s ps ends

theorem Arena.stage (base : Arena l a s) (row : j = 2 ∨ j = 3)
    (free : a.len j < capacity l j) (space : TopHash.Space s)
    (slot : TopHash.slot s = record l j (a.len j))
    (pair : Both l a j (s.getReg .x17,s.getReg .x18)) : Staged l a j (pending l s) := by
  have hi := (wide l row).1
  refine ⟨base.toForest.store (by omega) hi free space slot (fun _ => pair),row,?_⟩
  intro k hk
  obtain ⟨ps,ends,bank⟩ := base.indexed k hk
  exact ⟨_,_,bank.pending hi free slot space⟩

theorem Staged.append (b : Staged l a j s)
    (i : Fin 128) (pc : s.pc = appendPC l)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true)
    (near : parent s = s.getReg .x6) (slot : bucket s = head l j i)
    (lt : a.len j < capacity l j) (atNext : s.getReg .x8 = record l j (a.len j))
    (zero : pointer s (s.getReg .x8+28) = 0)
    (mode : s.getReg .x7 = 0) (frame : TopTwins.Frame s) (low : (s.getReg .x4).toNat < 0xc0000) :
    ∃ u t cost last xs, Steps SignerLog.image s cost cost t ∧ cost ≤ 2571 ∧
      Outcome (LogHeads.Append.loaded (appending l s)) u last xs 256 ∧
      ((t = u ∧ t.pc = missPC l ∧ t.mem = s.mem) ∨
       (t.pc = TopSeek.loc (seekPC l) 18 ∧
        u.mem = (s.setWord32 last ((s.getReg .x8).truncate 32)).mem ∧
        OwnerMatched.Written (seekPC l) (matched l) u t ∧
        Inside l j last ∧
        pointer t (record l j (a.len j)+24) = pointer s (record l j (a.len j)+24) ∧
        Arena l (a.bump j) t)) := by
  let k := 5-j
  have row := b.row
  have hk : k = 2 ∨ k = 3 := by unfold k; omega
  have ne : j ≠ k := by unfold k; omega
  obtain ⟨ps,ends,ours⟩ := b.indexed j row
  obtain ⟨qs,rest,theirs⟩ := b.indexed k hk
  obtain ⟨u,t,c,run,cost,out,peer,miss|saved⟩ := ours.append_finish theirs ne i pc valid
    limit near slot lt atNext zero mode frame low
  · exact ⟨_,_,_,_,_,run,cost,out,.inl miss⟩
  obtain ⟨pos,write,done,next⟩ := saved
  have node : u.getReg .x4 = s.getReg .x4 := out.regs .x4 (by decide)
  have f := b.forest.after_append ours i _ write done (by rw [node]; exact low)
  have tag := ours.tag_saved i lt _ write done (by rw [node]; exact low)
  refine ⟨_,_,_,_,_,run,cost,out,.inr ⟨pos,write,done,ours.last i,tag,f,?_⟩⟩
  intro r hr
  rcases show r = j ∨ r = k by omega with rfl|eq
  · simp only [Account.bump]
    exact ⟨_,_,next⟩
  · rw [eq]
    simp only [Account.bump,if_neg ne.symm]
    exact ⟨_,_,peer⟩

#print axioms Arena.stage
#print axioms Staged.append
end Alias29.U2752.LogHeap.Meter
