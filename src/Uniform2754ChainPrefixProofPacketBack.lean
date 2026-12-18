import Uniform2754ChainPrefixProofPacketStep
import Uniform2754ChainPrefixProofBeginning
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n u b : ℕ} {A : Deck}


variable (u n : ℕ) (b : Fin 11) (bits : ℕ) (A : ℕ → Deck) (C : Switches)
    (S : Sheet)
def runSheet : ℕ → Sheet
  | 0 => S
  | d+1 =>
    let a := b.val-(d+1)
    nextSheet u a n bits (A a) C (boosted (runSheet d))

def entry := Packed.beginning u n (lift (boosted (runSheet u n b bits A C S b.val))).detailed

theorem rewindEq (hu : Width u) (ok : ∀ a, a < b.val → Agrees (A a) n u a)
    (d : ℕ) (hd : d ≤ b.val) :
    Badges.back u n b (choices C) (lift S) d =
    lift (runSheet u n b bits A C S d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Badges.back,runSheet,ih (by omega)]
    exact packetStep (Packed.denPos hu _) (ok _ (by omega)) bits C
      (boosted (runSheet u n b bits A C S d))

theorem entryEq (hu : Width u) (ok : ∀ a, a < b.val → Agrees (A a) n u a) :
    Packed.beginning u n (Badges.book u n b (choices C) (lift S) 0).detailed =
      entry u n b bits A C S := by
  rw [Badges.book,Nat.sub_zero,rewindEq u n b bits A C S hu ok _ le_rfl]
  rfl

def lastSheet {N : ℕ} (c : ℕ) (J : Window → Ending.TailTable)
    (F : ℕ → ℕ → Ending.TailTable) (rates : Ending.Library N) : Sheet :=
  let T := Ending.page b n u rates J F
  ⟨fun i w => T.detailed i false w,fun i k r => T.pooled i false k r⟩

theorem terminalEq {N : ℕ} (c : ℕ) (J : Window → Ending.TailTable)
    (F : ℕ → ℕ → Ending.TailTable) (rates : Ending.Library N) :
    lift (lastSheet u n b c J F rates) = Ending.page b n u rates J F := rfl

#print axioms entryEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
