import Uniform2754ChainPrefixProofSparseHigher
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


noncomputable section

namespace Higher
variable (u n N : ℕ) (b : Fin 11) (bits : ℕ) (A B : ℕ → Deck) (C : Switches)
def ticket (F : Cache) (P : PartialPage) (v j : ℕ) :=
  accept (pad (advance u j n N (A j) C (raisePage P)) v) (F j).1 (F j).2

def audit (F : Cache) (P : PartialPage) (v : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => audit F P v d &&
      ticket u n N A C F (if d=0 then P else loadStep F (b.val-d)) v (b.val-(d+1))

variable {P : PartialPage} {S : Sheet} {F : Cache}
  (hu : Width u) (hn : n ≤ N) (a : ∀ j, j < b.val → Agrees (A j) N u j)
  (z : ∀ j, j < b.val → Agrees (B j) n u j)
  (h : Checks P S)
include hu hn a z h

theorem checkRun (d : ℕ) (hd : d≤b.val)
    (ok : audit u n N b A C F P 0 d = true) :
    Checks (cached b F P d) (runSheet u n b bits B C S d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [audit,Bool.and_eq_true] at ok
    have next := advanceOK u (b.val-(d+1)) n N (A (b.val-(d+1))) C _ hu hn (a (b.val-(d+1)) (by omega)) (z _ (by omega)) (raiseOK (ih (by omega) ok.1)) bits
    have row := storeRows (padOK next 0) (F:=(F (b.val-(d+1))).1) (G:=(F (b.val-(d+1))).2) ok.2
    rw [runSheet]
    exact row

theorem checkBatched (v d : ℕ) (hd : d≤b.val)
    (ok : audit u n N b A C F P v d = true) :
    Checks (cached b F P d) (batchedRun u n b bits B C v S d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [audit,Bool.and_eq_true] at ok
    have next := advanceOK u (b.val-(d+1)) n N (A (b.val-(d+1))) C _ hu hn (a (b.val-(d+1)) (by omega)) (z _ (by omega)) (raiseOK (ih (by omega) ok.1)) bits
    rw [batchedRun]
    exact storeRows (padOK next v) (F:=(F (b.val-(d+1))).1) (G:=(F (b.val-(d+1))).2) ok.2

#print axioms checkRun
#print axioms checkBatched
end Higher
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse

