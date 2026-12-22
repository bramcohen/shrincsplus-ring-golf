import Uniform2754ChainWarmProofTraceBulkGross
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

def runAge (j : Nat) : Age → Nat
  | .stop => 0
  | .item x p t => Nat.add (runAge j t) (Nat.mul (Nat.land (Nat.shiftRight x (1024*j)) (2^1024-1)) p)

def armIdx (l k F : Nat) := if F=1 then l+1+k else k

theorem extract (x j : Nat) :
    Nat.land (Nat.shiftRight x (1024*j)) (2^1024-1) = Bulk.digitAt x j :=
  Nat.and_two_pow_sub_one_eq_mod _ _

theorem run_build (r : Bank) (k i g F G q a b m : Nat) :
    runAge (armIdx (k+i) k F) (buildAge r (k+i) g G (q-(k+i+g)) a b m) =
    accumulate (fun c => accumulate (fun C =>
      Bulk.digitAt (r (k+i) g c G C) (armIdx (k+i) k F) * (a^c * ((1+4*large)^C *
      ((1+2*large)^(c-C) * (a+b*large)^(q-(k+i+g+c))))))
      (min c 1+1)) m := by
  induction m with
  | zero => rfl
  | succ c ih =>
    rw [buildAge,accumulate]
    by_cases hc : c=0
    · subst c
      simp only [if_true,runAge,ih,extract,factorAge,Flow.atNat_eq,
        show min 0 1 = 0 by decide,accumulate,Nat.zero_add,Nat.sub_sub]
      exact Nat.zero_add _
    · simp only [if_neg hc,runAge,ih,extract,factorAge,Flow.atNat_eq,
        show min c 1 = 1 by omega,accumulate,Nat.zero_add,Nat.sub_sub]
      exact Nat.add_assoc _ _ _

def window (r : Bank) (late n q a b l g G j : Nat) :=
  Flow.atNat l fun l => Flow.atNat g fun g => Flow.atNat G fun G => Flow.atNat j fun j =>
    if (0 < n ∧ 9 < l) ∨ (1 < n ∧ 9 < g) then 0 else
      let d := q-(l+g)
      runAge j (buildAge (fun l g c G C => Bulk.keep l late (r l g c G C)) l g G d a b (cap n d + 1))

theorem window_eq (r raw : Bank) (late n q a b k i g F G : Nat) (hn : 0 < n)
    (hq : k+i+g ≤ q) (hG : G ≤ min g 1)
    (ok : Bulk.good q late (patch q raw r) = true) :
    window r late n q a b (k+i) g G (armIdx (k+i) k F) =
      shortFold (clip late (patch q raw r)) n q a b k i g F G := by
  simp only [window,Flow.atNat_eq,shortFold]
  split
  · rfl
  next e =>
    have hl : k+i ≤ 9 := by omega
    simp only [Bulk.good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
      Bulk.validLayer] at ok
    rw [run_build]
    apply Bulk.acc_congr; intro c hc
    apply Bulk.acc_congr; intro C hC
    have hc' := cap_le n (q-(k+i+g))
    have valid := ok.2 (k+i) (by omega) g (by omega) c (by omega) G (by omega) C hC
    have hp : patch q raw r (k+i) g c G C = r (k+i) g c G C := by
      unfold patch
      rw [if_pos (by omega)]
    rw [hp] at valid
    rw [Bulk.keep_eq _ _ _ _ hl (by unfold armIdx; split <;> omega) ok.1.2 valid]
    simp only [clip,if_neg (show ¬9<k+i by omega),Flow.trim,read,hp]
    rfl

/-- After the root stage, the previous gross check certifies the packed
digit bounds and the common cutoff for every cache entry used by the fold. -/
def Ready (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) :=
  n = 0 ∨ ∃ raw, w = clip s.late (patch s.q raw r) ∧ Bulk.good s.q s.late (patch s.q raw r) = true

theorem ready_of_gross {s : Setup} {n : Nat} {r raw : Bank} {fine closed : List Nat}
    (h : Bulk.compareGross s.q s.late (patch s.q raw r) fine closed = true) :
    Ready s n (clip s.late (patch s.q raw r)) r :=
  by
    simp only [Bulk.compareGross,Bool.and_eq_true] at h
    exact Or.inr ⟨raw,rfl,h.1.1⟩

def windowSample (r : Bank) (late n q a b : Nat) : Samples := fun k i g F G m =>
  let l := k+i
  let d := a^(q-(l+g))
  let x := window r late n q a b l g G (armIdx l k F)
  Nat.div (Nat.add (Nat.land (Nat.shiftRight x (1024*m)) (2^1024-1)) (d-1)) d

def together (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat) : Samples :=
  if n = 0 then shortSample w n s.q a b else windowSample r s.late n s.q a b

theorem together_eq (s : Setup) (n : Nat) (w : Occupancy) (r : Bank) (a b : Nat)
    (h : Ready s n w r) (k i g F G m : Nat) (hq : k+i+g ≤ s.q) (hg : G ≤ min g 1) :
    together s n w r a b k i g F G m = shortSample w n s.q a b k i g F G m := by
  unfold together
  split
  · rfl
  next he =>
    obtain ⟨raw,rfl,ok⟩ := h.resolve_left he
    simp only [windowSample,shortSample,Flow.memo_eq,extract,window_eq r raw _ _ _ a b k i g F G
      (by omega : 0 < n) hq hg ok]
    rfl

#print axioms together_eq
end WarmCore.Intake.Light.Stream
