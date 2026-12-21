import Uniform2754OrderedPopulation
import Alias29ContactsKeys
import Uniform2754HighSourceJointFuture
import Uniform2754HighSourceExposure

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open PhysicalRanks
variable (u : Site) {n : ℕ} (z : Fin n → Site) (b : Bucket n)

def translationStep : ℕ → Site
  | 0 => u
  | t+1 => twice (translationStep t)

def offset36 (t : ℕ) := translationStep u (t-36)

theorem next_offset (t : ℕ) (ht : 36 ≤ t) :
    offset36 u (t+1) = twice (offset36 u t) := by
  unfold offset36
  rw [show t+1-36=t-36+1 by omega,translationStep]

theorem walk_move (x : Site) (a : Ticket) (t : ℕ) :
    Deck.walk (u+x) a 36 t = translationStep u t + Deck.walk x a 36 t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Deck.walk,Deck.walk,ih,stepAdd,translationStep]

def replay (i : Fin n) := readFrom cut36 (z i) (b i)

theorem replay_move (t : ℕ) (hi : t ≤ 46) (i : Fin n) :
    at36 (replay (fun i => u + z i) b) i t =
      offset36 u t + at36 (replay z b) i t := by
  change Deck.walk (u+z i) (b i) 36 (t%47-36) =
    offset36 u t + Deck.walk (z i) (b i) 36 (t%47-36)
  rw [Nat.mod_eq_of_lt (by omega),walk_move]
  rfl

theorem join_move (d t : ℕ) (x : Site) (lo : 36 ≤ t) (hi : t+d ≤ 46) :
    joined36 (replay (fun i => u + z i) b) d t (offset36 u t + x) ↔
      joined36 (replay z b) d t x := by
  induction d generalizing t x with
  | zero =>
    simp only [joined36,replay_move u z b t (by omega),add_right_inj]
  | succ d ih =>
    simp only [joined36]
    apply forall_congr'
    intro bit
    rw [stepAdd,← next_offset u t lo,ih _ _ (by omega) (by omega)]
    refine or_congr Iff.rfl ?_
    apply exists_congr
    intro i
    rw [replay_move u z b t (by omega),stepAdd,next_offset u t lo,add_right_inj]
    rfl

theorem guard_move (v : End) :
    Guard (end36 (replay (fun i => u + z i) b)) (liftBy (offset36 u 44) v) ↔
      Guard (end36 (replay z b)) v := by
  have he (i : Fin n) : end36 (replay (fun i => u + z i) b) i =
      liftBy (offset36 u 44) (end36 (replay z b) i) := by
    unfold end36 liftBy
    congr 1
    exact replay_move u z b 44 (by decide) i
  simp only [Guard,he,GuardS,GuardT,GuardR,GuardX,Pair,leafAdd,sibAdd,midAdd,oppAdd,
    stepAdd,add_right_inj]
  rfl

#print axioms join_move
#print axioms guard_move
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
