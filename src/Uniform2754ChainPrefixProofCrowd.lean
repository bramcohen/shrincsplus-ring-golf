import Uniform2754ChainPrefixProofMulti
import Uniform2754ChainPrefixProofBeginning
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix



variable {ι : Type} [DecidableEq ι]

variable (u n : ℕ) (b : Fin 11) (bits : ℕ) (A : ℕ → Deck) (C : Switches)

def batchedRun (pad : ℕ) (S : Sheet) : ℕ → Sheet
  | 0 => S
  | d+1 =>
    let a := b.val-(d+1)
    spare (nextSheet u a n bits (A a) C (boosted (batchedRun pad S d))) pad

theorem runLe (hu : Width u) (ok : ∀ a, a < b.val → Agrees (A a) n u a)
    (s : Finset ι) (F : ι → Sheet) (d : ℕ) (hd : d≤b.val) :
    Major s (fun i => runSheet u n b bits A C (F i) d)
      (batchedRun u n b bits A C s.card (combined s F) d) := by
  induction d with
  | zero => exact majorSelf s F
  | succ d ih =>
    simp only [batchedRun,runSheet]
    exact majorStep u _ n bits _ C hu (ok _ (by omega)) (majorBoost (ih (by omega)))

def first (S : Sheet) := Packed.beginning u n (lift (boosted S)).detailed

theorem firstLe {s : Finset ι} {F : ι → Sheet} {H : Sheet} (h : Major s F H) :
    (∑ j ∈ s, first u n (F j)) ≤ first u n H := by
  unfold first Packed.beginning
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [←mul_sum,←mul_sum]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact (majorBoost h).1 false _

def collected (s : Finset ι) (F : ι → Sheet) :=
  first u n (batchedRun u n b bits A C s.card (combined s F) b.val)

theorem sumEntry (hu : Width u) (ok : ∀ a, a < b.val → Agrees (A a) n u a)
    (s : Finset ι) (F : ι → Sheet) :
    (∑ j ∈ s, entry u n b bits A C (F j)) ≤ collected u n b bits A C s F :=
  firstLe u n (runLe u n b bits A C hu ok s F b.val le_rfl)

theorem align (S : Sheet) (r : Fin 11) (hr : r.val ≤ b.val) (d : ℕ) (hd : d≤r.val) :
    runSheet u n b bits A C S (b.val-r.val+d) =
      runSheet u n r bits A C (runSheet u n b bits A C S (b.val-r.val)) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc]
    simp only [runSheet,ih (by omega)]
    rw [show b.val - (b.val-r.val+d+1) = r.val-(d+1) by omega]

#print axioms sumEntry
#print axioms align

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
