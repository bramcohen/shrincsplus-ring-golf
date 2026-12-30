import SignLogCapLowerForest2752
import SignLogCapLowerBump2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {l : Layer} {s t : MachineState} {a b : Account}
    {i j : Nat} {x : Word} {q : Word × Word}

def KeepsLinks (l : Layer) (a : Account) (s t : MachineState) :=
  ∀ j, 2 ≤ j → j < count l / 2 → ∀ x, Occupied l a j x →
    t.getMem (x+16) = s.getMem (x+16)

theorem Forest.empty (l : Layer) (s : MachineState) : Forest l Account.empty s := by
  refine ⟨(Account.zero l).1,?_⟩
  rintro j lo hi x ⟨n,hn,_⟩
  exact (Nat.not_lt_zero n hn).elim

theorem Forest.move (f : Forest l a s) (k : KeepsLinks l a s t)
    (valid : Account.Valid l b) (same : b.len = a.len) : Forest l b t := by
  refine ⟨valid,?_⟩
  intro j lo hi x hx
  have old : Occupied l a j x := by unfold Occupied at hx ⊢; rw [same] at hx; exact hx
  have link := f.links j lo hi x old
  unfold Both Occupied Lower.children at link ⊢
  rw [k j lo hi x old,same]
  exact link

theorem Occupied.bump (h : Occupied l a j x) (i : Nat) :
    Occupied l (a.bump i) j x := by
  unfold Occupied
  simp only [Account.bump]
  split
  · exact grow h
  · exact h

theorem Both.bump (h : Both l a j q) (i : Nat) :
    Both l (a.bump i) j q := ⟨Occupied.bump h.1 i,Occupied.bump h.2 i⟩

theorem Forest.extend (f : Forest l a s) (k : KeepsLinks l a s t)
    (free : a.len i < capacity l i)
    (new : i < count l / 2 → Both l a i (Lower.children t (record l i (a.len i)))) :
    Forest l (a.bump i) t := by
  refine ⟨f.valid.bump_one free,?_⟩
  intro j lo hi x hx
  have prior (old : Occupied l a j x) : Both l (a.bump i) j (Lower.children t x) := by
    have eq : Lower.children t x = Lower.children s x := by
      unfold Lower.children; rw [k j lo hi x old]
    rw [eq]
    exact (f.links j lo hi x old).bump i
  by_cases e : j = i
  · subst j
    obtain ⟨n,hn,rfl⟩ := hx
    have lim : n < a.len i + 1 := by simpa [Account.bump] using hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lim) with old|rfl
    · exact prior ⟨n,old,rfl⟩
    · exact (new hi).bump i
  · apply prior
    simpa [Occupied,Account.bump,e] using hx

#print axioms Forest.empty
#print axioms Forest.move
#print axioms Forest.extend
end Alias29.U2752.LogHeap.Meter
