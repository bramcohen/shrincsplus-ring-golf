import Uniform2754ChainWarmProofTraceBulkWindow
import Uniform2754ChainWarmProofTraceBulkMat
namespace WarmCore.Intake.Light.Stream
open Token
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

/-- Each dot product reads only samples from the verified part of the cache. -/
theorem valid_dot (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat)
    (h : Ready s n w r) (hw : w = s.state n) (l i g F G : Nat) (hg : G ≤ g) (hq : l+i+g ≤ s.q)
    (A : Sheet) :
    dot l (entries (together s n w r a b) l i g F G) A =
    dot l (entries (Sparse.sample w s.q a b) l i g F G) A := by
  rw [←shortSample_eq s n _ _ w hw]
  unfold dot
  apply Bulk.acc_congr; intro j hj
  apply Bulk.acc_congr; intro t ht
  apply congrArg (fun x => x * A j t)
  unfold entries
  apply Bulk.acc_congr; intro H hH
  unfold feed
  split
  · rfl
  rw [together_eq _ _ _ _ _ _ h _ _ _ _ _ _ (by omega) (by omega)]

theorem valid_sparse (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat)
    (hw : w = s.state n) : Bulk.SparseAt n (together s n w r a b) := by
  intro k i g F G m h
  unfold together
  split
  next he =>
    subst n
    have z := ageZero (support s 0 i g (by simp [gone]; omega)) s.q a b large k 0 F G
    simp only [Nat.add_zero] at z
    simp only [shortSample,hw,shortFold_eq s 0,Flow.memo_eq,z,Bits.part,
      Nat.zero_shiftRight,Nat.zero_mod,Nat.zero_add,divzero]
  next he =>
    have hz : (0 < n ∧ 9 < k+i) ∨ (1 < n ∧ 9 < g) := by omega
    simp only [windowSample,window,Flow.atNat_eq,if_pos hz,extract,Bulk.digitAt,Bits.part,
      Nat.zero_shiftRight,Nat.zero_mod]
    change (0+(a^(s.q-(k+i+g))-1))/a^(s.q-(k+i+g)) = 0
    rw [Nat.zero_add,divzero]

def cheap (n : Nat) (V : Samples) (r i F : Nat) :=
  Bulk.atIndex r fun r => Bulk.atIndex i fun i => Bulk.atIndex F fun F =>
    Bulk.small n V r i F

def checkBound (A : Cube) (l g G : Nat) :=
  Bulk.atIndex l fun l => Bulk.atIndex g fun g => Bulk.atIndex G fun G =>
    Bulk.safe A l g G

/-- The coefficient bound is uniform over the allowed loads and all stages
that use this cube. Each shared book checks the table once. -/
def matrixBounds (A : Cube) :=
  (List.range 10).all fun l => (List.range (29-l)).all fun g =>
    (List.range (min g 1+1)).all fun G => checkBound (bounds A) l g G

def quick (s : Setup) (n : Nat) (w : Occupancy) (cached old : Bank) (l i g F G : Nat) :=
  if gone n i g || decide (9<l ∨ g<G) then cell s n w cached l i g F G else
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  let V := together s n w old a b
  (decide (0 < n ∧ s.q ≤ 28 ∧ a ≤ 2048 ∧ b ≤ 2048) ||
    decide (Sparse.fold w s.q a b 1 l i g F G < large)) &&
    cheap n V (l+g) i F &&
      (Packet.fee l (Bulk.quote n V (pairs (s.stage n)) l i g F G) == cached l i g F G)

theorem quick_ok {s : Setup} {n : Nat} {w : Occupancy} {cached old : Bank} {l i g F G : Nat}
    (hw : w = s.state n) (ho : Ready s n w old) (hq : l+i+g ≤ s.q) (hG : G ≤ 1)
    (upper : s.q ≤ 28) (limit : matrixBounds (s.stage n) = true)
    (h : quick s n w cached old l i g F G = true) : cell s n w cached l i g F G = true := by
  unfold quick at h
  split at h
  · exact h
  next e =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at e
    simp only [Bool.and_eq_true,cheap,Bulk.atIndex_eq] at h
    have hl : l ≤ 9 := by omega
    have hv := valid_sparse s n w old (Setup.age s.u n).1 (Setup.age s.u n).2 hw
    simp only [matrixBounds,List.all_eq_true,List.mem_range,checkBound,Bulk.atIndex_eq] at limit
    have bound := Bulk.enough n _ _ l i g F G hl hv h.1.2
      (limit l (by omega) g (by omega) G (by omega))
    have hg : G ≤ g := by omega
    rw [Bulk.quote_eq n _ _ l i g F G hl hv h.1.2,valid_dot s n w old _ _ ho hw l i g F G hg hq] at h
    rw [valid_dot s n w old _ _ ho hw l i g F G hg hq] at bound
    simp only [cell,if_neg e.1,h.1.1,Bool.true_and,Sparse.dot_eq,
      decide_eq_true bound,h.2,Bool.or_true]

/-- Check all rows with the same l+g together so the kernel shares the packed word. -/
def quickPart (s : Setup) (n : Nat) (w : Occupancy) (cached old : Bank) (r : Nat) :=
  (List.range (s.q-r+1)).all fun i =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (r+1)).all fun l =>
        (List.range (min (r-l) 1+1)).all fun G => quick s n w cached old l i (r-l) F G

theorem quick_advance {s : Setup} {n : Nat} {w : Occupancy} {debt : Nat → Nat} {cached old : Bank}
    (h : Saved s n w debt) (hq : 9 ≤ s.q ∧ s.q ≤ 28) (limit : matrixBounds (s.stage n) = true)
    (ho : Ready s n w old)
    (ok : (List.range (s.q+1)).all (quickPart s n w cached old) = true) :
    let r := patch s.q (s.rank n w) cached
    Saved s (n+1) (clip s.late r) (nextLoss s n w r debt) := by
  apply advance h hq.1
  simp only [part,slot,quickPart,List.all_eq_true,List.mem_range] at ok ⊢
  intro l hl i hi g hg F hF G hG
  have z := ok (l+g) (by omega) i (by omega) F hF l (by omega) G (by omega)
  rw [Nat.add_sub_cancel_left] at z
  exact quick_ok h.seen ho (by omega) (by omega) hq.2 limit z

#print axioms quick_advance
end WarmCore.Intake.Light.Stream
