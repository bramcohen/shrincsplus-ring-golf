import Uniform2754RimArithmeticReducedCore
import Uniform2754RimArithmeticEarlyCore
import Uniform2754RimArithmeticThree
import Uniform2754RimArithmeticEndReducedFour
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
open Pool
set_option maxHeartbeats 500000

def chunk (B : Book) (L : List Job) (A : ℕ) (T : Moments) (c h : ℕ) :=
  batch L (productJob B A T c h)

theorem glue {B : Book} {L : List Job} {A : ℕ} {T : Moments} {c h : ℕ}
    (n m : ℕ) {a b : ℤ} (u : chunk B L A T c h 0 n = a)
    (v : chunk B L A T c h n m = b) : chunk B L A T c h 0 (n+m) = a+b := by
  unfold chunk at *
  rw [batch_add,Nat.zero_add,u,v]

theorem glue4 {B : Book} {L : List Job} {A : ℕ} {T : Moments} {c0 c1 c2 c3 h : ℕ}
    (n m : ℕ) {a0 a1 a2 a3 b0 b1 b2 b3 : ℤ}
    (u : chunk B L A T c0 h 0 n = a0 ∧ chunk B L A T c1 h 0 n = a1 ∧
         chunk B L A T c2 h 0 n = a2 ∧ chunk B L A T c3 h 0 n = a3)
    (v : chunk B L A T c0 h n m = b0 ∧ chunk B L A T c1 h n m = b1 ∧
         chunk B L A T c2 h n m = b2 ∧ chunk B L A T c3 h n m = b3) :
    chunk B L A T c0 h 0 (n+m) = a0+b0 ∧ chunk B L A T c1 h 0 (n+m) = a1+b1 ∧
    chunk B L A T c2 h 0 (n+m) = a2+b2 ∧ chunk B L A T c3 h 0 (n+m) = a3+b3 :=
  ⟨glue n m u.1 v.1, glue n m u.2.1 v.2.1, glue n m u.2.2.1 v.2.2.1, glue n m u.2.2.2 v.2.2.2⟩

theorem finish {H : ℕ} (P : Bank H) (S : Bank (H-2)) {B : Book}
    {L : List Job} {u : Cut} {A : ℕ} {T T' : Moments} {c h n : ℕ} {v : ℤ}
    (e : jobs P S u = L) (len : L.length = n) (et : T = T')
    (checked : chunk B L A T c h 0 n = v) :
    block [H,H-1,H-2,H-2-1] A T' u c h = v := by
  subst L T'
  rw [← all_batches P S A T u c h n (le_of_eq len)]
  unfold chunk at checked
  rw [productJob_eq] at checked
  exact checked

theorem lateDone {B : Book} {L : List Job} {u : Cut} {c h n : ℕ} {v : ℤ}
    (e : jobs bank5 bank3 u = L) (len : L.length = n)
    (checked : chunk B L 56 reducedFour.val c h 0 n = v) : later u c h = v :=
  finish bank5 bank3 e len reducedFour.property checked

theorem earlyDone {B : Book} {T : Moments} {c h : ℕ} {v : ℤ}
    (et : T = later) (checked : chunk B earlyJobs 179 T c h 0 456 = v) :
    numerator c h = v :=
  finish bank9 bank7 earlyJobs_eq earlyJobs_length et checked

def small : Moments := fun z i j =>
  if j = 0 ∧ i ≤ 78 then Linear.u i
  else if z = (0,0) ∧ j = 1 ∧ i ≤ 77 then Linear.v i
  else if z = (0,0) ∧ j = 2 ∧ i ≤ 76 then Linear.w i
  else if z = (0,1) ∧ j = 1 ∧ i ≤ 77 then Linear.side i
  else if z = (1,0) ∧ j = 1 ∧ i ≤ 77 then Linear.side i
  else earlierCache z i j

theorem small_eq : small = later := by
  funext z i j
  unfold small
  split
  · next h => rw [h.1,Linear.later_zero]; exact Linear.u_eq i h.2
  split
  · next h => rw [h.1,h.2.1]; exact Linear.v_later i h.2.2
  split
  · next h => rw [h.1,h.2.1]; exact Linear.w_eq i h.2.2
  split
  · next h => rw [h.1,h.2.1]; exact Linear.side_eq sideFront_left i h.2.2
  split
  · next h => rw [h.1,h.2.1]; exact Linear.side_eq sideFront_right i h.2.2
  · rw [earlierCache_eq]

def save (T : Moments) (u : Cut) (c h : ℕ) (x : ℤ) : Moments := fun z i j =>
  if z = u ∧ i = c ∧ j = h then x else T z i j

theorem save_eq {T : Moments} {u : Cut} {c h : ℕ} {x : ℤ}
    (ht : T = later) (hx : later u c h = x) : save T u c h x = later := by
  funext z i j
  unfold save
  split
  · next e => rw [e.1,e.2.1,e.2.2]; exact hx.symm
  · rw [ht]

#print axioms lateDone
#print axioms small_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
