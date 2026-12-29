import SignLogCapBucket2752
import SignLogOwnerOtherChains2752

/-! See docs/reduction/SignLogCapDirectory2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (untouched)
open Append (Accept Chain Cursor Outcome Pending)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def group (tag : RowLabel → Fin 128) (k : Fin 128) (xs : List RowLabel) :=
  xs.filter (fun x => decide (tag x = k))

structure Directory (s : MachineState) (head : Fin 128 → Word) (tag : RowLabel → Fin 128)
    (ps : Fin 128 → List Word) (ends : Fin 128 → Word) (xs : List RowLabel) : Prop where
  contents : ∀ k, Contents s (head k) (ps k) (ends k) (group tag k xs)
  apart : ∀ i j, i ≠ j → ends i ≠ ends j

variable {s t : MachineState} {head ends : Fin 128 → Word} {ps : Fin 128 → List Word}
    {tag : RowLabel → Fin 128} {xs : List RowLabel} {x : RowLabel} {k : Fin 128}

theorem empty (slots : ∀ i, accessValid (head i) 4 = true)
    (zero : ∀ i, Append.pointer s (head i) = 0) (distinct : Function.Injective head)
    (tag : RowLabel → Fin 128) : Directory s head tag (fun _ => []) head [] :=
  ⟨fun i => ⟨.nil (slots i) (zero i),.nil⟩,fun _ _ ne eq => ne (distinct eq)⟩

theorem group_snoc (tag : RowLabel → Fin 128) (i : Fin 128) (xs : List RowLabel) (x : RowLabel) :
    group tag i (xs ++ [x]) = if i = tag x then group tag i xs ++ [x] else group tag i xs := by
  by_cases e : i = tag x
  · subst i
    simp [group]
  · simp [group,e,Ne.symm e]

theorem Directory.accept (a : Directory s head tag ps ends xs)
    (key : k = tag x) (fresh : x ∉ xs)
    (cap : (group tag k (xs ++ [x])).length ≤ 256)
    (reg : Encodes x (s.getReg .x13) (s.getReg .x15)) : Accept s (ps k) 256 := by
  rw [group_snoc,if_pos key,List.length_append,List.length_singleton] at cap
  exact (a.contents k).accept cap (fun h => fresh (List.mem_filter.mp h).1) reg

theorem Directory.insert (a : Directory s head tag ps ends xs)
    (key : k = tag x) (fresh : x ∉ xs)
    (cap : (group tag k (xs ++ [x])).length ≤ 256)
    (reg : Encodes x (s.getReg .x13) (s.getReg .x15))
    (pend : Pending s (ends k) (s.getReg .x8)) (record : Record s (s.getReg .x8) x)
    (space : ∀ i, ends i ≠ s.getReg .x8+28)
    (apart : ∀ i, ∀ w ∈ ps i ++ [s.getReg .x8], Separate (ends k) w)
    (out : Outcome s t (ends k) (ps k) 256) :
    Directory t head tag (fun i => if i = k then ps k ++ [s.getReg .x8] else ps i)
      (fun i => if i = k then s.getReg .x8+28 else ends i) (xs ++ [x]) := by
  have ok := a.accept key fresh cap reg
  have mem := (out.saved ok).2
  constructor
  · intro i
    rw [group_snoc,← key]
    by_cases e : i = k
    · subst i
      simp only [if_pos (rfl : k = k)]
      rw [group_snoc,if_pos key,List.length_append,List.length_singleton] at cap
      exact (a.contents k).extended cap (fun h => fresh (List.mem_filter.mp h).1)
        reg pend record (apart k) out
    simp only [if_neg e]
    have last := (a.contents k).chain.terminal
    have kept := untouched (a.contents i).chain last.1 last.2 (a.apart k i (Ne.symm e))
      ((s.getReg .x8).truncate 32)
    exact ⟨kept.keep mem,transport (a.contents i).labels
      (fun w hw => apart i w (List.mem_append_left _ hw)) mem⟩
  · intro i j ne
    by_cases left : i = k
    · have right : j ≠ k := fun e => ne (left.trans e.symm)
      rw [if_pos left,if_neg right]
      exact Ne.symm (space j)
    rw [if_neg left]
    by_cases right : j = k
    · rw [if_pos right]
      exact space i
    rw [if_neg right]
    exact a.apart i j ne

end Alias29.U2752.LogHeads.Bucket
