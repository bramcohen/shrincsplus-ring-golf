import Uniform2754ChainRimStack
import Uniform2754SmallWide
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu

/-- The two trailing ticket indices are packed. The first stays available
    to the selected/unselected fee rule, including at count zero. -/
abbrev Stream := ℕ → ℕ → ℕ

def Rep (q : ℕ) (x : Tickets) (w : Stream) : Prop :=
  ∀ n ≤ q,
    (∀ s ≤ q,∀ j ≤ q,n<j → x n s j=0) ∧
    ∃ P : ℕ[X], (∀ R,P.eval R = w n R) ∧
      ∀ s ≤ q,∀ j ≤ q,P.coeff (s*(q+1)+j) = x n s j

variable {q : ℕ} {x y : Tickets} {w z : Stream}

theorem read (h : Rep q x w) (R n s j : ℕ)
    (hn : n ≤ q) (hs : s ≤ q) (hj : j ≤ q) (fit : w n 1 < R) :
    _root_.Uniform2754.Small.Packed.limb R (w n R) (s*(q+1)+j) = x n s j := by
  obtain ⟨P,e,c⟩ := (h n hn).2
  rw [←e] at fit ⊢
  rw [_root_.Uniform2754.Small.Packed.polynomial_limb _ _ fit,c _ hs _ hj]

def one : Stream := fun n _ => if n=0 then 1 else 0

theorem start (q : ℕ) : Rep q oneTicket one := by
  intro n hn
  constructor
  · intro s hs j hj hjn
    simp [oneTicket,show j ≠ 0 by omega]
  by_cases h : n=0
  · subst n
    refine ⟨1,by simp [one],?_⟩
    intro s hs j hj
    simp [oneTicket,coeff_one]
  exact ⟨0,by simp [one,h],by simp [oneTicket,h]⟩

theorem empty (q : ℕ) : Rep q 0 0 := by
  intro n hn
  exact ⟨by simp,0,by simp,by simp⟩

theorem add (hx : Rep q x w) (hy : Rep q y z) : Rep q (x+y) (w+z) := by
  intro n hn
  obtain ⟨h,P,e,c⟩ := hx n hn
  obtain ⟨g,Q,f,d⟩ := hy n hn
  refine ⟨?_,P+Q,?_,?_⟩
  · intro s hs j hj b
    simp only [Pi.add_apply,h s hs j hj b,g s hs j hj b,add_zero]
  · simp only [eval_add,e,f,Pi.add_apply,forall_const]
  intro s hs j hj
  simp only [coeff_add,c _ hs _ hj,d _ hs _ hj,Pi.add_apply]

def times (a : ℕ) (w : Stream) : Stream := fun n R => a * w n R

theorem scaleBy (a : ℕ) (hx : Rep q x w) : Rep q (chargeN a x) (times a w) := by
  intro n hn
  obtain ⟨h,P,e,c⟩ := hx n hn
  refine ⟨?_,C a * P,?_,?_⟩
  · intro s hs j hj b
    simp only [chargeN,h s hs j hj b,mul_zero]
  · intro R
    rw [eval_mul,eval_C,e];rfl
  intro s hs j hj
  rw [coeff_C_mul,c _ hs _ hj];rfl

theorem total {I : Type} [DecidableEq I] {X : I → Tickets} {W : I → Stream}
    (s : Finset I) (h : ∀ i ∈ s,Rep q (X i) (W i)) :
    Rep q (∑ i ∈ s,X i) (∑ i ∈ s,W i) := by
  induction s using Finset.induction_on with
  | empty => simpa using empty q
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact add (h a (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

def bump (P : ℕ[X]) (a b : ℕ) := C a * P + C b * (P*Polynomial.X)

theorem bumped {n : ℕ} (hn : n < q) {P : ℕ[X]}
    (h : ∀ s ≤ q,∀ j ≤ q,n<j → x n s j=0)
    (c : ∀ s ≤ q,∀ j ≤ q,P.coeff (s*(q+1)+j)=x n s j)
    (a b s j : ℕ) (hs : s ≤ q) (hj : j ≤ q) :
    (bump P a b).coeff (s*(q+1)+j) =
    a*x n s j + if j=0 then 0 else b*x n s (j-1) := by
  rw [bump,coeff_add,coeff_C_mul,coeff_C_mul,c _ hs _ hj]
  cases j with
  | succ j =>
    rw [if_neg (by omega),←Nat.add_assoc (s*(q+1)) j 1,coeff_mul_X,c _ hs j (by omega),Nat.succ_sub_one]
  | zero =>
    rw [if_pos rfl]
    cases s with
    | zero => simp
    | succ s =>
      rw [show (s+1)*(q+1)+0 = s*(q+1)+q+1 by ring,coeff_mul_X,c _ (by omega) q le_rfl,
        h _ (by omega) _ le_rfl hn,mul_zero]

def transfer (q : ℕ) (v : ℕ → Ticket) (w : Stream) : Stream
  | 0,_ => 0
  | n+1,R =>
    let t := v n
    (t.a+t.b*R+(t.c+t.d*R)*R^(q+1))*w n R

theorem advance (v : ℕ → Ticket) (hx : Rep q x w) :
    Rep q (push v x) (transfer q v w) := by
  intro n hn
  cases n with
  | zero => exact ⟨by simp [push],0,by simp [transfer],by simp [push]⟩
  | succ n =>
    obtain ⟨h,P,e,c⟩ := hx n (by omega)
    let t := v n
    refine ⟨?_,bump P t.a t.b + bump P t.c t.d * Polynomial.X^(q+1),?_,?_⟩
    · intro s hs j hj g
      simp only [push,if_neg (show j ≠ 0 by omega),h s hs j hj (by omega),
        h s hs (j-1) (by omega) (by omega),h (s-1) (by omega) j hj (by omega),
        h (s-1) (by omega) (j-1) (by omega) (by omega)]
      split <;> simp
    · intro R
      simp only [bump,eval_add,eval_mul,eval_X,eval_C,eval_pow,e,transfer,t]
      ring
    intro s hs j hj
    have b := bumped (show n < q by omega) h c
    rw [coeff_add,b _ _ _ _ hs hj,push]
    dsimp only [t]
    cases s with
    | zero =>
      simp only [coeff_mul_X_pow',Nat.zero_mul,zero_add,if_neg (show ¬ q+1 ≤ j by omega),if_true]
    | succ s =>
      rw [show (s+1)*(q+1)+j=s*(q+1)+j+(q+1) by ring,coeff_mul_X_pow,b _ _ _ _ (by omega) hj,
        if_neg (show s+1 ≠ 0 by omega),Nat.succ_sub_one]

#print axioms advance

abbrev Pass := Stream → Stream

def Correct (q : ℕ) (f : NOp) (g : Pass) := ∀ x w, Rep q x w → Rep q (f x) (g w)

def repeatPass (f : Pass) (w : Stream) : ℕ → Stream
  | 0 => w
  | n+1 => f (repeatPass f w n)

theorem repeatOk {f : NOp} {g : Pass} (h : Correct q f g) (hx : Rep q x w) (n : ℕ) :
    Rep q (many f x n) (repeatPass g w n) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact h _ _ ih

def programWord (R : Recipe) (V : ℕ → Pass) (w : Stream) : ℕ → ℕ → ℕ → Stream
  | 0,_,_ => w
  | n+1,h,k =>
    if k=0 then w else
    match R.quote h k with
    | .stop => w
    | .draw => ∑ v ∈ R.bands h,times (roundUp 1 (min v k) k)
        (V v (programWord R V w n h (k-v)))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),times (roundUp m 1 m.factorial)
          (repeatPass (V h) (if k ≤ m*h then w else programWord R V w n (R.down h) (k-m*h)) m)
      else w

theorem programOk (R : Recipe) {V : ℕ → NOp} {W : ℕ → Pass}
    (hv : ∀ i,Correct q (V i) (W i)) (hx : Rep q x w) (n h k : ℕ) :
    Rep q (cook R V x n h k) (programWord R W w n h k) := by
  induction n generalizing h k with
  | zero => exact hx
  | succ n ih =>
    rw [cook,programWord]
    by_cases z : k=0
    · simp only [if_pos z];exact hx
    simp only [if_neg z]
    cases R.quote h k with
    | stop => exact hx
    | draw =>
      apply total
      intro i _
      exact scaleBy _ (hv i _ _ (ih h (k-i)))
    | split c =>
      by_cases e : k ≤ c*h
      · simp only [if_pos e]
        apply total
        intro m _
        apply scaleBy
        apply repeatOk (hv h)
        split
        · exact hx
        exact ih _ _
      simp only [if_neg e]
      exact hx

def wordLayer (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → Pass) (w : Stream) :
    List (Fin 4) → Stream
  | [] => w
  | i::l =>
    let C := catalogue i (J i)
    programWord (basket (J i) C (rule i) M) (fun h => V (supportedAt (J i) C h))
      (wordLayer J due rule n M V w l) n (Draws.ceiling (J i) C) (due i)

theorem wordLayerOk (J due : Fin 4 → ℕ) (rule : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) {V : Finset Wide.Ticket → NOp} {W : Finset Wide.Ticket → Pass}
    (hv : ∀ i,Correct q (V i) (W i)) (hx : Rep q x w) (l : List (Fin 4)) :
    Rep q (iLayer J due rule n M V x l) (wordLayer J due rule n M W w l) := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    let C := catalogue i (J i)
    exact programOk (basket (J i) C (rule i) M)
      (V:=fun h => V (supportedAt (J i) C h)) (W:=fun h => W (supportedAt (J i) C h))
      (fun _ => hv _) ih n (Draws.ceiling (J i) C) (due i)

#print axioms wordLayerOk

def earlyPass (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Pass :=
  if A.Nonempty then transfer L (advanceCost q big (menu A earlyUnit)) else fun _ => 0

def latePass (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Pass :=
  if A.Nonempty then transfer L (fun n => cif (rateTicket q big A n)) else fun _ => 0

theorem earlyOk (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    Correct L (earlyI q big A) (earlyPass L q big A) := by
  intro x w h
  unfold earlyI earlyPass
  split
  · exact advance _ h
  exact empty L

theorem lateOk (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    Correct L (lateI q big A) (latePass L q big A) := by
  intro x w h
  unfold lateI latePass
  split
  · exact advance _ h
  exact empty L

def frontLayer (L q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :=
  wordLayer (fun _ => 8)
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    (program q d).early (program q d).fuel7 (earlyOp q big) (earlyPass L q big)
      one (earlySlots m d [0,1,2,3])

theorem layer (L q : ℕ) (d : Fin 4) (m : Mask) (big : Bool) :
    Rep L (stackFees q d m big) (frontLayer L q d m big) :=
  wordLayerOk _ _ _ _ _ (earlyOk L q big) (start L) _

def first (L q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :=
  let s := program q d
  let R := stamps s.first (stampOp q big d far)
  let V := fun i => transfer L (advanceCost q big (firstMenu d far i))
  let T := programWord R V (frontLayer L q d m big) s.depth 254 k
  if far then times precision (transfer L (advanceCost q big (anchor d)) T) else T

theorem firstOk (L q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :
    Rep L (initialFees q d m big far k) (first L q d m big far k) := by
  have a := programOk (stamps (program q d).first (stampOp q big d far))
    (V:=fun i => push (advanceCost q big (firstMenu d far i)))
    (W:=fun i => transfer L (advanceCost q big (firstMenu d far i)))
    (fun i _ _ => advance _) (layer L q d m big) (program q d).depth 254 k
  cases far
  · exact a
  exact scaleBy precision (advance _ a)

def front (L q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :=
  let z := Ordinary2754.cap q
  let h := count*(2^(d.val+1)-2)
  first L q d m big false (Ordinary2754.Second.need q z (28+d.val+1) 512 - h) +
  first L q d m big true (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-h)

theorem frontOk (L q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :
    Rep L (initialRows q d count m big) (front L q d count m big) :=
  add (firstOk L q d m big false _) (firstOk L q d m big true _)

def back (L q h : ℕ) (v : Mask) (big : Bool) :=
  let s := program q 0
  let z := Ordinary2754.cap q
  let tail := wordLayer ceilingDepth (fun i => floorDue q z i q) s.late s.fuel8
    (later q big) (latePass L q big) one (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then
      let C := catalogue i (ceilingDepth i)
      programWord (basket (ceilingDepth i) C (s.late i) (later q big))
        (fun n => latePass L q big (supportedAt (ceilingDepth i) C n))
        one s.fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q z i h)
    else tail
  | none => tail

theorem backOk (L q h : ℕ) (v : Mask) (big : Bool) :
    Rep L (finalRows q h v big) (back L q h v big) := by
  have T := wordLayerOk ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i q)
    (program q 0).late (program q 0).fuel8 (later q big) (lateOk L q big) (start L)
    (menuSlots (fun i => i ∈ v))
  unfold finalRows back
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | none => exact T
  | some i =>
    by_cases g : 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i)
    · simp only [if_pos g]
      let C := catalogue i (ceilingDepth i)
      exact programOk (basket (ceilingDepth i) C ((program q 0).late i) (later q big))
        (V:=fun n => lateI q big (supportedAt (ceilingDepth i) C n))
        (W:=fun n => latePass L q big (supportedAt (ceilingDepth i) C n))
        (fun _ => lateOk L q big _) (start L) (program q 0).fuel8 (Draws.ceiling (ceilingDepth i) C) (floorDue q (Ordinary2754.cap q) i h)
    simp only [if_neg g]
    exact T

#print axioms frontOk
#print axioms backOk

def radix (n : ℕ) := 2^(64*n+32)
def pull (w : Stream) (n s j : ℕ) :=
  _root_.Uniform2754.Small.Packed.limb (radix n) (w n (radix n)) (s*(n+1)+j)

theorem frontRead (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) (n j : ℕ)
    (hj : j ≤ n) (fit : front n q d count m big n 1 < radix n) :
    initialRows q d count m big n 0 j = pull (front n q d count m big) n 0 j :=
  (read (frontOk n q d count m big) _ n 0 j le_rfl (Nat.zero_le _) hj fit).symm

theorem backRead (q h : ℕ) (m : Mask) (big : Bool) (n s j : ℕ)
    (hs : s ≤ n) (hj : j ≤ n) (fit : back n q h m big n 1 < radix n) :
    finalRows q h m big n s j = pull (back n q h m big) n s j :=
  (read (backOk n q h m big) _ n s j le_rfl hs hj fit).symm

#print axioms frontRead
#print axioms backRead
