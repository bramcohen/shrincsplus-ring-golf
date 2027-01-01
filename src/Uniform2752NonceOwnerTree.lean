import Uniform2752NonceOwnerTurns
import ReaderPhysicalPaired2752

/-! See ReaderOwnerTree2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Stores.Owner (Height)
open Cache (Slot)
open Live (OwnerView At)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def edge (p : Word × Word) (b : Bool) := if b then p.2 else p.1

def ptr (s : MachineState) : List Bool → Word
  | [] => 0
  | b::bs => bs.foldl (fun p => edge (Lower.children s p))
      (edge (s.getReg .x17,s.getReg .x18) b)

def TreeEq (D : ℕ) (s t : MachineState) :=
  ∀ w : List Bool, 1 ≤ w.length → w.length ≤ D+1 →
    ptr s w = ptr t w ∧ s.getMem (ptr s w) = t.getMem (ptr t w) ∧
    s.getMem (ptr s w+8) = t.getMem (ptr t w+8) ∧
    Lower.children s (ptr s w) = Lower.children t (ptr t w)

variable {D : ℕ} {s t u : MachineState}

theorem TreeEq.symm (a : TreeEq D s t) : TreeEq D t s := by
  intro w lo hi
  obtain ⟨p,l,r,c⟩ := a w lo hi
  exact ⟨p.symm,l.symm,r.symm,c.symm⟩

theorem TreeEq.trans (a : TreeEq D s t) (b : TreeEq D t u) : TreeEq D s u := by
  intro w lo hi
  obtain ⟨p,l,r,c⟩ := a w lo hi
  obtain ⟨q,f,g,d⟩ := b w lo hi
  exact ⟨p.trans q,l.trans f,r.trans g,c.trans d⟩

theorem ptr_append (s : MachineState) {w : List Bool} (lo : 1 ≤ w.length) (b : Bool) :
    ptr s (w ++ [b]) = edge (Lower.children s (ptr s w)) b := by
  cases w with
  | nil => simp at lo
  | cons a as' => simp only [List.cons_append,ptr,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem pathAt {x : Paid} {h : Height} {A c : ℕ → ℕ} {L : Finset (Slot h)}
    (view : OwnerView x A c L s) (count : h.count = 2^(D+1))
    (w : List Bool) (lo : 1 ≤ w.length) (hi : w.length ≤ D+1) :
    ∃ n, 2^w.length ≤ n ∧ n < 2^(w.length+1) ∧ At A c n (ptr s w) := by
  induction w using List.reverseRecOn with
  | nil => simp at lo
  | append_singleton w b ih =>
    simp only [List.length_append,List.length_singleton] at lo hi ⊢
    by_cases e : w = []
    · subst w
      cases b
      · exact ⟨2,by decide,by decide,view.first⟩
      · exact ⟨3,by decide,by decide,view.second⟩
    have len : 1 ≤ w.length := List.length_pos_of_ne_nil e
    obtain ⟨n,l,r,a⟩ := ih len (by omega)
    have up : 2^(w.length+1) ≤ h.count := by
      rw [count]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have pos : 0 < 2^w.length := by positivity
    obtain ⟨left,right⟩ := a.pair view.lane (by omega) (by omega)
    rw [ptr_append s len, pow_succ 2 (w.length+1), pow_succ 2 w.length]
    rw [pow_succ] at r
    cases b
    · exact ⟨2*n,by omega,by omega,left⟩
    · exact ⟨2*n+1,by omega,by omega,right⟩

#print axioms TreeEq.symm
#print axioms TreeEq.trans
#print axioms ptr_append
#print axioms pathAt
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
