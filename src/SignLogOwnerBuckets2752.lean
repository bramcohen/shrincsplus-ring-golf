import SignLogOtherChains2752
import SignLogOwnerPairedEntry2752
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Append (Chain Accept pointer other_link)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q d : Word} {xs ys : List Word}

theorem Appended.other (out : Appended s t u v q xs)
    {b : Word} (l : Chain s b xs q) (r : Chain t b xs q)
    (first : Chain s p ys d) (second : Chain t p ys d) (apart : q ≠ d) :
    Chain u p ys d ∧ Chain v p ys d := by
  by_cases ok : Accept s xs 256
  · obtain ⟨w,lu,rv⟩ := out.saved ok
    exact ⟨(untouched first l.terminal.1 l.terminal.2 apart w).keep lu,
      (untouched second r.terminal.1 r.terminal.2 apart w).keep rv⟩
  obtain ⟨lu,rv⟩ := out.miss ok
  exact ⟨first.keep lu,second.keep rv⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Append (Chain Pending Accept)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure Buckets (s t : MachineState) (base : Fin 128 → Word)
    (items : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  left : ∀ k, Chain s (base k) (items k) (ends k)
  right : ∀ k, Chain t (base k) (items k) (ends k)
  apart : ∀ i j, i ≠ j → ends i ≠ ends j

variable {s t u v : MachineState} {base ends : Fin 128 → Word}
  {items : Fin 128 → List Word} {k : Fin 128}

theorem Buckets.miss (b : Buckets s t base items ends)
    (out : Appended s t u v (ends k) (items k)) (bad : ¬ Accept s (items k) 256) :
    Buckets u v base items ends := by
  obtain ⟨lu,rv⟩ := out.miss bad
  exact ⟨fun i => (b.left i).keep lu,fun i => (b.right i).keep rv,b.apart⟩

theorem Buckets.insert (b : Buckets s t base items ends)
    (out : Appended s t u v (ends k) (items k)) (a : Candidates s t (items k))
    (lp : Pending s (ends k) (s.getReg .x8)) (rp : Pending t (ends k) (t.getReg .x8))
    (ok : Accept s (items k) 256) (fresh : ∀ i, ends i ≠ s.getReg .x8+28) :
    Buckets u v base (fun i => if i = k then items k ++ [s.getReg .x8] else items i)
      (fun i => if i = k then s.getReg .x8+28 else ends i) := by
  have chains (i : Fin 128) :
      Chain u (base i) (if i = k then items k ++ [s.getReg .x8] else items i)
        (if i = k then s.getReg .x8+28 else ends i) ∧
      Chain v (base i) (if i = k then items k ++ [s.getReg .x8] else items i)
        (if i = k then s.getReg .x8+28 else ends i) := by
    by_cases e : i = k
    · subst i
      simp only [if_pos (rfl : k = k)]
      exact out.extend a (b.left k) (b.right k) lp rp ok
    simp only [if_neg e]
    exact out.other (b.left k) (b.right k) (b.left i) (b.right i) (b.apart k i (Ne.symm e))
  refine ⟨fun i => (chains i).1,fun i => (chains i).2,?_⟩
  intro i j ne
  by_cases hi : i = k
  · have hj : j ≠ k := fun h => ne (hi.trans h.symm)
    rw [if_pos hi,if_neg hj]
    exact Ne.symm (fresh j)
  rw [if_neg hi]
  by_cases hj : j = k
  · rw [if_pos hj]
    exact fresh i
  rw [if_neg hj]
  exact b.apart i j ne
end
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
