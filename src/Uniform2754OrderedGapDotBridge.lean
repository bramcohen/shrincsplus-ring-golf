import Uniform2754OrderedGapDotRows
import Uniform2754OrderedGapWithin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000

variable {s m n u : ℕ} {i : Bool} {w : Paired.Window}
    {b : Fin 11} {v : ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}

def stateDigit (v z : ℕ) := Oriented.digit v 104 z

theorem state_fit (hs : s ≤ 25) (lim : w.k+m ≤ 25)
    (ht : ∀ z < s, ∀ p < m, A z p ≤ 2^72) :
    Bounded s m (fun p j => stateDigit v j * A j p) := by
  apply bounded_of_factors (stateDigit v) A hs (by omega) _ ht
  intro z _
  rw [stateDigit,Replay.digit_limb]
  exact (Nat.mod_lt _ (by decide : 0 < 2^104)).le

theorem packed_invoice (u a s m v : ℕ) (i : Bool) (w : Paired.Window) (A : ℕ → ℕ → ℕ) :
    Replay.send s m (Replay.stateWord s v (fun z => Replay.headRow s m z (A z)))
      (fun p => Replay.pack 256 (Book.item u a w.k (fresh w) i m p) (Book.offset w.k m)) =
      invoice u a s m i w (stateDigit v) A := by
  simp only [Replay.send_eq,Replay.word_eq,Replay.rate_eq,invoice,stateDigit,Replay.digit_limb]

theorem packed_receipt (s m v c d : ℕ) (A : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℕ) :
    Oriented.digit (Replay.finish s m (Replay.stateWord s v (fun z => Replay.headRow s m z (A z)))
      (fun p => Replay.pairRow s m p H)) 256 (d+c*(s+m-1)) =
      receipt s m c (stateDigit v) A H d := by
  simp only [Replay.digit_limb,Replay.packed_eq,Replay.word_eq,receipt,stateDigit,_root_.Uniform2754.Small.Packed.Columns.base]

#print axioms packed_invoice
#print axioms packed_receipt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
