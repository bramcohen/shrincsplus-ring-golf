import Uniform2754ChainWarmProofTraceStreamSupport
namespace WarmCore.Intake.Light.Stream
open Token
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 65536

def cap (n d : Nat) := if n ≤ 1 then 0 else if 2 < n then min 9 d else d

theorem cap_le (n d : Nat) : cap n d ≤ d := by
  unfold cap
  split
  · omega
  split <;> omega

theorem cap_zero (s : Setup) (n k i g c F G C : Nat)
    (h : cap n (s.q-(k+i+g)) < c) (hc : c ≤ s.q-(k+i+g)) :
    s.state n k i g c F G C = 0 := by
  cases n with
  | zero =>
    simp [cap] at h
    simp [Setup.state,root,Flow.start,show c ≠ 0 by omega]
  | succ n =>
    have z : Blank (s.state n) g c := by
      apply support
      cases n with
      | zero => simp [gone]; simp [cap] at h; omega
      | succ n =>
        simp [gone]
        simp [cap] at h
        split at h <;> omega
    rw [Setup.state,clip]
    split
    · rfl
    next hl =>
      unfold Flow.trim read
      rw [valueZero z s n _ _ _ (by omega)]
      simp [Bits.part]

theorem acc_cut (f : Nat → Nat) (n m : Nat) (hm : m ≤ n)
    (h : ∀ j, m ≤ j → j < n → f j = 0) : accumulate f m = accumulate f n := by
  induction n with
  | zero => rw [show m = 0 by omega]
  | succ n ih =>
    by_cases e : m = n+1
    · rw [e]
    rw [accumulate,h n (by omega) (by omega),Nat.add_zero]
    exact ih (by omega) (fun j hj hj' => h j hj (by omega))

def shortFold (w : Occupancy) (n q a b k i g F G : Nat) :=
  if (0 < n ∧ 9 < k+i) ∨ (1 < n ∧ 9 < g) then 0 else
  accumulate (fun c => accumulate (fun C =>
    w k i g c F G C * (a^c * ((1+4*large)^C *
      ((1+2*large)^(c-C) * (a+b*large)^(q-(k+i+g+c))))))
    (min c 1+1)) (cap n (q-(k+i+g))+1)

theorem shortFold_eq (s : Setup) (n a b : Nat) :
    shortFold (s.state n) n s.q a b = foldAge (s.state n) s.q a b large := by
  funext k i g F G
  unfold shortFold
  split
  next e =>
    rcases e with hk | hg
    · obtain ⟨hn,hk⟩ := hk
      cases n with
      | zero => omega
      | succ n =>
        unfold foldAge
        apply Eq.symm
        apply accZero
        intro c
        apply accZero
        intro C
        simp only [Setup.state,clip,if_pos hk,Nat.zero_mul]
    have z := support s n i g (by simp [gone,show n ≠ 0 by omega,hg.1,hg.2])
    exact (ageZero z s.q a b large k 0 F G).symm
  unfold foldAge
  apply acc_cut _ _ _ (Nat.succ_le_succ (cap_le _ _))
  intro c hc hq
  apply accZero
  intro C
  rw [cap_zero s n k i g c F G C (by omega) (by omega),Nat.zero_mul]

def shortSample (w : Occupancy) (n q a b : Nat) : Samples := fun k i g F G m =>
  let d := a^(q-(k+i+g))
  let x := Flow.memo (shortFold w n q a b) k i g F G
  (Bits.part 1024 x m + (d-1))/d

theorem shortSample_eq (s : Setup) (n a b : Nat) (w : Occupancy)
    (hw : w = s.state n) :
    shortSample w n s.q a b = Sparse.sample w s.q a b := by
  rw [hw,Sparse.sample_eq]
  funext k i g F G m
  simp only [shortSample,shortFold_eq s n a b,Flow.sample,Flow.aged]

#print axioms shortSample_eq
end WarmCore.Intake.Light.Stream
