import Uniform2754ChainFootprintFourthBill
import Uniform2754ChainOrderedProofNativeContractSheet
import Uniform2754ChainPrefixProofSparseFourth

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Fourth
open Sparse Ending Finset
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def cells (X : Library 28) : Cells :=
  fun k i d o e s => Memo.Contract.rates (X k i) d o e s

theorem matches_last {A : Deck} {N : ℕ} {X : Library 28} (hi : N ≤ 28)
    (hx : ∀ k e l, k+e+l ≤ N → ∀ i o (s : Fin 29),
      X k i e l o s = Sparse.lastRate A N k e l i o s.val) :
    Matches A N (cells X) := by
  intro k d i e s hk he hs
  have small : s<29 := by omega
  have valid : k+e+(d-e) ≤ N := by omega
  have inside : s ≤ k+e+(d-e) := by omega
  rw [Fintype.sum_bool]
  simp only [cells,Memo.Contract.rates,dif_pos small,hx k e (d-e) valid,Sparse.lastRate,
    if_pos inside,if_true,Bool.false_eq_true,if_false]
  exact Nat.add_comm _ _

theorem cost_price {A : Deck} {N : ℕ} {F : Rates} {X : Library 28}
    (ok : Direct A N F) (fit : Matches A N (cells X)) (u b n k r : ℕ)
    (i : Bool) (J : ℕ → ℕ → ℕ) (lo : n ≤ N) (hi : n ≤ 28) (hr : k+r ≤ n)
    (pos : 0<den u b) :
    price F u b n k r i J =
      Memo.Contract.cost u b n 3 k i (Packed.pool u b n k r) (fun _ => J) X := by
  have len : (Packed.pool u b n k r).length ≤ n := by
    rw [(Blend.pool_shape u b n k r hr).1]
    omega
  rw [Memo.Contract.cost,if_pos (And.intro (by decide : 1 < 3) ⟨len,pos⟩)]
  simp only [Memo.Contract.shell,Memo.Contract.feeEq]
  exact (unpacked_eq A N (cells X) F ok fit u b n k r i J lo hi hr).symm

theorem independent (F : Rates) (u u' b n k r : ℕ) (i : Bool) (J : ℕ → ℕ → ℕ)
    (late : 5 ≤ b) : price F u b n k r i J = price F u' b n k r i J := by
  have hd : den u b = den u' b := by simp [den,show ¬ b ≤ 2 by omega,
    show b ≠ 3 by omega,show b ≠ 4 by omega]
  have hn : num u b = num u' b := by simp [num,show b ≠ 0 by omega,
    show ¬ b ≤ 2 by omega,show b ≠ 3 by omega,show b ≠ 4 by omega]
  have ho : Packed.old u b = Packed.old u' b := funext fun _ => hn
  simp only [price,Blend.weight,Packed.pool,hd,ho]

theorem identified {A : Deck} {N : ℕ} {F : Rates} {X : Library 28}
    (ok : Direct A N F) (fit : Matches A N (cells X)) (u b n k r : ℕ)
    (i : Bool) (J : ℕ → ℕ → ℕ) (lo : n ≤ N) (hi : n ≤ 28) (hr : k+r ≤ n)
    (late : 5 ≤ b) :
    price F 16 b n k r i J =
      Memo.Contract.cost u b n 3 k i (Packed.pool u b n k r) (fun _ => J) X := by
  rw [independent F 16 u b n k r i J late]
  apply cost_price ok fit u b n k r i J lo hi hr
  simp [den,show ¬ b ≤ 2 by omega,show b ≠ 3 by omega,show b ≠ 4 by omega]

#print axioms matches_last
#print axioms identified
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Fourth
