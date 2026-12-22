import Uniform2754ChainWarmProofTraceBulkWindow
import Uniform2754ChainWarmProofTraceBulkMat
namespace WarmCore.Intake.Light.Stream
open Token
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

def validSamples (V : Samples) : Samples := fun k i g F G m =>
  if G ≤ g then V k i g F G m else 0

theorem valid_entries (V : Samples) (l i g F G : Nat) (hg : G ≤ g) :
    entries (validSamples V) l i g F G = entries V l i g F G := by
  funext n t
  unfold entries
  have h (j : Nat) (hj : j ≤ min t 1+1) :
      accumulate (feed (validSamples V) l i g F G n t) j =
        accumulate (feed V l i g F G n t) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [accumulate,accumulate,ih (by omega)]
      simp only [feed,validSamples,if_pos (show G+j ≤ g+t by omega)]
  exact h _ (by omega)

def cheap (V : Samples) (r i F : Nat) :=
  Bulk.atIndex r fun r => Bulk.atIndex i fun i => Bulk.atIndex F fun F =>
    Bulk.small V r i F

def checkBound (A : Cube) (l g G : Nat) :=
  Bulk.atIndex l fun l => Bulk.atIndex g fun g => Bulk.atIndex G fun G =>
    Bulk.safe A l g G

def quick (s : Setup) (n : Nat) (w : Occupancy) (cached old : Bank) (l i g F G : Nat) :=
  if gone n i g || decide (9<l ∨ g<G) then cell s n w cached l i g F G else
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  let V := validSamples (together s n w old a b)
  (decide (0 < n ∧ s.q ≤ 28 ∧ a ≤ 2048 ∧ b ≤ 2048) ||
    decide (Sparse.fold w s.q a b 1 l i g F G < large)) &&
    cheap V (l+g) i F && checkBound (bounds (s.stage n)) l g G &&
      (Packet.fee l (Bulk.quote V (pairs (s.stage n)) l i g F G) == cached l i g F G)

theorem quick_ok {s : Setup} {n : Nat} {w : Occupancy} {cached old : Bank} {l i g F G : Nat}
    (hw : w = s.state n) (ho : n = 0 ∨ w = clip s.late old) (h : quick s n w cached old l i g F G = true) : cell s n w cached l i g F G = true := by
  unfold quick at h
  split at h
  · exact h
  next e =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at e
    simp only [Bool.and_eq_true,cheap,checkBound,Bulk.atIndex_eq] at h
    have hl : l ≤ 9 := by omega
    rw [together_eq _ _ _ _ _ _ ho,shortSample_eq s n _ _ w hw] at h
    have bound := Bulk.enough _ _ l i g F G hl h.1.1.2 h.1.2
    have hg : G ≤ g := by omega
    rw [Bulk.quote_eq _ _ l i g F G hl h.1.1.2,valid_entries _ _ _ _ _ _ hg] at h
    rw [valid_entries _ _ _ _ _ _ hg] at bound
    simp only [cell,if_neg e.1,h.1.1.1,Bool.true_and,Sparse.dot_eq,
      decide_eq_true bound,h.2,Bool.or_true]

/-- Check all rows with the same l+g together so the kernel shares the packed word. -/
def quickPart (s : Setup) (n : Nat) (w : Occupancy) (cached old : Bank) (r : Nat) :=
  (List.range (s.q-r+1)).all fun i =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (r+1)).all fun l =>
        (List.range (min (r-l) 1+1)).all fun G => quick s n w cached old l i (r-l) F G

theorem quick_advance {s : Setup} {n : Nat} {w : Occupancy} {debt : Nat → Nat} {cached old : Bank}
    (h : Saved s n w debt) (hq : 9 ≤ s.q)
    (ho : n = 0 ∨ w = clip s.late old)
    (ok : (List.range (s.q+1)).all (quickPart s n w cached old) = true) :
    let r := patch s.q (s.rank n w) cached
    Saved s (n+1) (clip s.late r) (nextLoss s n w r debt) := by
  apply advance h hq
  simp only [part,slot,quickPart,List.all_eq_true,List.mem_range] at ok ⊢
  intro l hl i hi g hg F hF G hG
  have z := ok (l+g) (by omega) i (by omega) F hF l (by omega) G (by omega)
  rw [Nat.add_sub_cancel_left] at z
  exact quick_ok h.seen ho z

#print axioms quick_advance
end WarmCore.Intake.Light.Stream
