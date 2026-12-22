import Uniform2754ChainWarmProofTraceBulkAge
namespace WarmCore.Intake.Light.Stream
open Token
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 65536

inductive Age where
  | stop
  | item (x p : Nat) (tail : Age)

def factorAge (d a b c C : Nat) :=
  Flow.atNat d fun d => a^c * ((1+4*large)^C *
      ((1+2*large)^(c-C) * (a+b*large)^(d-c)))

def buildAge (r : Bank) (l g G d a b : Nat) : Nat → Age
  | 0 => .stop
  | c+1 =>
    let t := Age.item (r l g c G 0) (factorAge d a b c 0) (buildAge r l g G d a b c)
    if c = 0 then t else Age.item (r l g c G 1) (factorAge d a b c 1) t

def trimmed (late x j : Nat) :=
  let v := Nat.land (Nat.shiftRight x (1024*j)) (2^1024-1)
  if v < late then 0 else v

def runAge (late j : Nat) : Age → Nat
  | .stop => 0
  | .item x p t => Nat.add (runAge late j t) (Nat.mul (trimmed late x j) p)

def armIdx (l k F : Nat) := if F=1 then l+1+k else k

theorem trimmed_eq (r : Bank) (late k i g c F G C : Nat) :
    trimmed late (r (k+i) g c G C) (armIdx (k+i) k F) =
      Flow.trim late r k i g c F G C := by
  have e (x j : Nat) : Nat.land (Nat.shiftRight x (1024*j)) (2^1024-1) = Bits.part 1024 x j :=
    Nat.and_two_pow_sub_one_eq_mod _ _
  simp only [trimmed,e,Flow.trim,read,armIdx]
  rfl

theorem run_build (r : Bank) (late k i g F G q a b m : Nat) :
    runAge late (armIdx (k+i) k F) (buildAge r (k+i) g G (q-(k+i+g)) a b m) =
    accumulate (fun c => accumulate (fun C =>
      Flow.trim late r k i g c F G C * (a^c * ((1+4*large)^C *
      ((1+2*large)^(c-C) * (a+b*large)^(q-(k+i+g+c))))))
      (min c 1+1)) m := by
  induction m with
  | zero => rfl
  | succ c ih =>
    rw [buildAge,accumulate]
    by_cases hc : c=0
    · subst c
      simp only [if_true,runAge,ih,trimmed_eq,factorAge,Flow.atNat_eq,
        show min 0 1 = 0 by decide,accumulate,Nat.zero_add,Nat.sub_sub]
      exact Nat.zero_add _
    · simp only [if_neg hc,runAge,ih,trimmed_eq,factorAge,Flow.atNat_eq,
        show min c 1 = 1 by omega,accumulate,Nat.zero_add,Nat.sub_sub]
      exact Nat.add_assoc _ _ _

def window (r : Bank) (late n q a b l g G j : Nat) :=
  Flow.atNat l fun l => Flow.atNat g fun g => Flow.atNat G fun G => Flow.atNat j fun j =>
    if (0 < n ∧ 9 < l) ∨ (1 < n ∧ 9 < g) then 0 else
      let d := q-(l+g)
      runAge late j (buildAge r l g G d a b (cap n d + 1))

theorem window_eq (r : Bank) (late n q a b k i g F G : Nat) (hn : 0 < n) :
    window r late n q a b (k+i) g G (armIdx (k+i) k F) =
      shortFold (clip late r) n q a b k i g F G := by
  simp only [window,Flow.atNat_eq,shortFold]
  split
  · rfl
  next e =>
    rw [run_build]
    simp only [clip,if_neg (show ¬ 9 < k+i by omega)]

def windowSample (r : Bank) (late n q a b : Nat) : Samples := fun k i g F G m =>
  let l := k+i
  let d := a^(q-(l+g))
  let x := window r late n q a b l g G (armIdx l k F)
  Nat.div (Nat.add (Nat.land (Nat.shiftRight x (1024*m)) (2^1024-1)) (d-1)) d

def together (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat) : Samples :=
  if n = 0 then shortSample w n s.q a b else windowSample r s.late n s.q a b

theorem together_eq (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat)
    (h : n = 0 ∨ w = clip s.late r) : together s n w r a b = shortSample w n s.q a b := by
  unfold together
  split
  · rfl
  next he =>
    rw [h.resolve_left he]
    funext k i g F G m
    have p (x j : Nat) : Nat.land (Nat.shiftRight x (1024*j)) (2^1024-1) = Bits.part 1024 x j :=
      Nat.and_two_pow_sub_one_eq_mod _ _
    simp only [windowSample,shortSample,Flow.memo_eq,p,window_eq _ _ _ _ _ _ _ _ _ _ _ (by omega : 0 < n)]
    rfl

#print axioms together_eq
end WarmCore.Intake.Light.Stream
