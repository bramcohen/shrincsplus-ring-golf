import SignLogCapLowerBank2752

/-! Physical directory invariant for the owner walk. A rejected write
leaves the directory unchanged. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogHeads.Append (Bank Pending pointer)
open Signer.Scan.Stores.Owner.LogRows (untouched)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure Heads (s : MachineState) (head : Fin 128 → Word) (live : Word → Prop)
    (ps : Fin 128 → List Word) (ends : Fin 128 → Word) : Prop where
  bank : Bank s head live ps ends
  bound : ∀ i, (ps i).length ≤ 256

variable {s t : MachineState} {head ends : Fin 128 → Word} {ps : Fin 128 → List Word}
    {live next : Word → Prop} {x d : Word} {k : Fin 128}

theorem Heads.clear (slots : ∀ i, accessValid (head i) 4 = true)
    (zero : ∀ i, pointer s (head i) = 0) (distinct : Function.Injective head) :
    Heads s head live (fun _ => []) head :=
  ⟨Bank.clear slots zero distinct,fun _ => Nat.zero_le _⟩

theorem Heads.move (a : Heads s head live ps ends)
    (first : ∀ i, pointer t (head i) = pointer s (head i))
    (links : ∀ p, live p → pointer t (p+28) = pointer s (p+28)) :
    Heads t head live ps ends :=
  ⟨a.bank.frame first links,a.bound⟩

theorem Heads.peer (a : Heads s head live ps ends)
    (valid : accessValid d 4 = true) (zero : pointer s d = 0)
    (apart : ∀ i, d ≠ ends i) (mem : t.mem = (s.setWord32 d (x.truncate 32)).mem) :
    Heads t head live ps ends :=
  ⟨⟨fun i => (untouched (a.bank.chain i) valid zero (apart i) _).keep mem,
    a.bank.distinct,a.bank.used⟩,a.bound⟩

theorem Heads.publish (a : Heads s head live ps ends)
    (fresh : Pending s (ends k) x) (space : ∀ i, ends i ≠ x+28)
    (old : ∀ p, live p → next p) (new : next x)
    (size : (ps k ++ [x]).length ≤ 256)
    (mem : t.mem = (s.setWord32 (ends k) (x.truncate 32)).mem) :
    Heads t head next (fun i => if i = k then ps k ++ [x] else ps i)
      (fun i => if i = k then x+28 else ends i) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    by_cases h : i = k
    · subst i
      rw [if_pos rfl,if_pos rfl]
      exact ((a.bank.chain k).extend fresh).keep mem
    rw [if_neg h,if_neg h]
    obtain ⟨v,z⟩ := (a.bank.chain k).terminal
    exact (untouched (a.bank.chain i) v z (fun e => h (a.bank.distinct e.symm)) _).keep mem
  · intro i j eq
    dsimp only at eq
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact hi.trans hj.symm
    · rw [if_pos hi,if_neg hj] at eq
      exact (space j eq.symm).elim
    · rw [if_neg hi,if_pos hj] at eq
      exact (space i eq).elim
    · rw [if_neg hi,if_neg hj] at eq
      exact a.bank.distinct eq
  · intro i p hp
    by_cases h : i = k
    · rw [if_pos h,List.mem_append,List.mem_singleton] at hp
      rcases hp with prior|rfl
      · exact old p (a.bank.used k p prior)
      · exact new
    rw [if_neg h] at hp
    exact old p (a.bank.used i p hp)
  · intro i
    split
    · exact size
    · exact a.bound i

#print axioms Heads.clear
#print axioms Heads.move
#print axioms Heads.peer
#print axioms Heads.publish
end Alias29.U2752.LogCap.OwnerWalk
