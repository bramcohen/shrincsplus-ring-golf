import Uniform2754ChainWarmProofTrace
import Uniform2754ChainWarmProofForward
import Uniform2754ChainBinsPolynomial
import Uniform2754ChainRimWarmShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (Current)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
section
section
namespace Forward

open Reentry.ChainBins.Spill (dot dotMul deg)
open _root_.Uniform2754.Small.Packed (polynomial_limb limb)

theorem prepend (a b : ℕ) (ha : 0 < a) (t n : ℕ) (P : ℕ[X]) (hp : P.natDegree ≤ n)
    (F : ℕ → ℚ) (j : ℕ) :
    dot ((C a+C b*Polynomial.X)^t * P) (t+n) F j =
      (a:ℚ)^t * lift t ((b:ℚ)/a) (fun i => dot P n F i) j := by
  induction t generalizing j with
  | zero => simp [liftZero]
  | succ t ih =>
    have h := natDegree_mul_le_of_le (deg a b t) hp
    rw [pow_succ' (_ + _ : ℕ[X]),mul_assoc,Nat.succ_add,dotMul _ _ _ _ h,ih,ih,liftSucc,pow_succ]
    have z : (a:ℚ) ≠ 0 := by positivity
    field_simp

set_option exponentiation.threshold 2048
def radixRow := 2^416
def packed (a b t c n : ℕ) :=
  (1 + 4*radixRow)^t * ((1 + 2*radixRow)^(c-t) * (a+b*radixRow)^n)

def coeff (a b t c n m : ℕ) := limb radixRow (packed a b t c n) m

def series (a b t c n : ℕ) : ℕ[X] :=
  (C 1+C 4*Polynomial.X)^t * ((C 1+C 2*Polynomial.X)^(c-t)*(C a+C b*Polynomial.X)^n)

theorem coeffEq (a b t c n m : ℕ) (hab : a+b ≤ 4096) (ht : t ≤ c)
    (hc : c ≤ 28) (hn : n ≤ 28) :
    coeff a b t c n m = (series a b t c n).coeff m := by
  have h : (series a b t c n).eval 1 < radixRow := by
    simp only [series,eval_mul,eval_pow,eval_add,eval_C,eval_X,mul_one]
    have g : (1+4)^t * ((1+2)^(c-t)*(a+b)^n) ≤ 5^28 * 4096^28 := by
      rw [←mul_assoc]
      refine Nat.mul_le_mul ?_ ((Nat.pow_le_pow_left hab _).trans
        (Nat.pow_le_pow_right (by decide) hn))
      refine le_trans (b:=5^t * 5^(c-t)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)) ?_
      rw [←pow_add,Nat.add_sub_of_le ht]
      exact Nat.pow_le_pow_right (by decide) hc
    exact g.trans_lt (by unfold radixRow;decide +kernel)
  have z := polynomial_limb _ _ h m
  simpa only [coeff,packed,series,eval_mul,eval_pow,eval_add,eval_C,eval_X] using z

def old (a b t c n : ℕ) (F : ℕ → ℚ) :=
  (∑ m ∈ range (c+n+1),(coeff a b t c n m:ℚ)*F m) / (a:ℚ)^n

theorem oldEq (a b t c n : ℕ) (ha : 0<a) (hab : a+b ≤ 4096)
    (ht : t ≤ c) (hc : c ≤ 28) (hn : n ≤ 28) (F : ℕ → ℚ) :
    old a b t c n F =
      dualScan c t (fun j _ => scan n (Cohorts.unit n ((b:ℚ)/a)) fun l => F (j+l)) := by
  let P : ℕ[X] := (C a+C b*Polynomial.X)^n
  have p : ∀ j, dot P n F j = (a:ℚ)^n * lift n ((b:ℚ)/a) F j := by
    intro j
    have z := prepend a b ha n 0 1 (by simp) F j
    simpa [P, dot] using z
  have w := prepend 1 2 (by decide) (c-t) n P (deg ..) F
  have v := prepend 1 4 (by decide) t (c-t+n)
    ((C 1+C 2*Polynomial.X)^(c-t)*P) (natDegree_mul_le_of_le (deg ..) (deg ..)) F 0
  have e : t+(c-t+n)=c+n := by omega
  rw [e] at v
  simp only [w,p,Nat.cast_one,Nat.cast_ofNat,one_pow,one_mul,div_one] at v
  have first : old a b t c n F = dot (series a b t c n) (c+n) F 0 / (a:ℚ)^n := by
    simp only [old,dot,zero_add,coeffEq _ _ _ _ _ _ hab ht hc hn]
  rw [first,div_eq_iff (by positivity)]
  unfold series
  rw [v]
  simp only [lift,dualScan,scan,zero_add,Finset.sum_mul,mul_assoc]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro y _
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

#print axioms oldEq

def denom (u : ℕ) (w : Fin 11) := Reentry.den u w.val / 4096
def numer (u : ℕ) (w : Fin 11) := max (denom u w) (Reentry.num u w.val)

theorem measured {u : ℕ} (hu : Width u) :
    ∀ w, 0 < denom u w ∧ denom u w + numer u w ≤ 4096 ∧
      (numer u w : ℚ) / (denom u w : ℚ) = current u w := by
  rcases hu with rfl|rfl|rfl <;> decide +kernel

def arrivalWord (u k q p : ℕ) (s : Marked) (g : Key → ℚ) :=
  dualScan s.base.two s.two fun i h =>
    old (denom u (index p)) (numer u (index p)) s.three s.base.three (q-s.base.size)
      (fun m => if i+m<k then g (compress s (i+m) i h) else 0)

theorem arrivalWordEq {u q : ℕ} (hu : Width u) (hq : q≤28) (k p : ℕ) {s : Marked}
    (hs : Sound s q) (g : Key → ℚ) :
    arrivalWord u k q p s g =
      planned s (q-s.base.size) (current u (index p))
        (fun n t h => if n<k then g (compress s n t h) else 0) := by
  obtain ⟨pos,limited,eq⟩ := measured hu (index p)
  simp only [Sound,Counts.size] at hs
  simp only [arrivalWord,oldEq _ _ _ _ _ pos limited (by omega : s.three ≤ s.base.three)
    (by omega) (by omega : q-s.base.size ≤ 28),eq,planned,Nat.add_assoc]
end Forward
end

section
section
namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

variable {ι : Type}

def vec (R n : ℕ) (v : ℕ → ℕ) := ∑ j ∈ range n,v j * R^j

def batch (R n : ℕ) (I : Finset ι) (weight : ι → ℕ) (v : ι → ℕ → ℕ) :=
  ∑ i ∈ I, weight i * vec R n (v i)

theorem unpack {R n : ℕ} (I : Finset ι) (weight : ι → ℕ) (v : ι → ℕ → ℕ)
    (h : batch 1 n I weight v < R) (j : ℕ) (hj : j<n) :
    limb R (batch R n I weight v) j = ∑ i ∈ I,weight i * v i j := by
  have E : batch R n I weight v = vec R n (fun j => ∑ i ∈ I,weight i * v i j) := by
    simp only [batch,vec,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [E,limb,←_root_.Alias29.Radix.field]
  refine _root_.Alias29.Radix.extract R (by omega) n _ ?_ j hj
  intro k hk
  refine lt_of_le_of_lt (sum_le_sum ?_) h
  intro i _
  apply Nat.mul_le_mul_left
  simpa only [vec,one_pow,mul_one] using
    (single_le_sum (f:=v i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk))

def readBatch (R n data d : ℕ) (f : ℕ → ℚ) :=
  (∑ j ∈ range n,(limb R data j:ℚ) * f j) / (d:ℚ)

theorem batchExact {R n : ℕ} (I : Finset ι) (w : ι → ℕ) (v : ι → ℕ → ℕ)
    (h : batch 1 n I w v < R) (d u : ℕ) (f : ℕ → ℚ) :
    readBatch R n (batch R n I w v) (d*u) f =
      ∑ i ∈ I, (w i:ℚ)/d * ∑ j ∈ range n,(v i j:ℚ)/u*f j := by
  unfold readBatch
  rw [Nat.cast_mul,Finset.sum_div]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [unpack I w v h j (mem_range.mp hj),Nat.cast_sum,sum_mul,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def price (P : Shelf) (unit u p : ℕ) (x : Key) (z : Bool) (j : ℕ) :=
  if z ∧ j=x.live+x.arrivals then 0 else
    splitPrice (P u (index p) 0) (P u (index p) 2) (decide (x.late=0))
      (index p).val unit (x.live+x.arrivals) (x.arrivals-x.late) x.late j (maskSlot ∅) z

theorem priceEq (P : Shelf) (unit u p : ℕ) (x : Key) (z : Bool) (j : ℕ) :
    (price P unit u p x z j:ℚ)/unit =
    lanes P unit u (index p) ∅ x.live x.arrivals x.late j z := by
  unfold price lanes
  split <;> simp

def keyMass (I : Finset Key) (w : Key → ℕ) (d : ℕ) : SumAt Slot :=
  fun f => ∑ x ∈ I, (w x:ℚ)/d * f (.inl x)

def keyPrice (P : Shelf) (unit u p : ℕ) (z : Bool) (x : Key) := price P unit u p x z

def bucket (x : Key) : Key := { x with live := x.live+x.arrivals, arrivals := 0, late := 0 }

theorem bucketNext (x : Key) (j z : ℕ) : (bucket x).next j z = x.next j z := by
  simp [Key.next,bucket]

theorem rankBatch {R : ℕ} (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow) (I : Finset Key)
    (w : Key → ℕ) (d : ℕ) (b : Key) (same : ∀ x ∈ I,bucket x = b)
    (fit : ∀ z,batch 1 (b.live+1) I w (keyPrice P unit u p z) < R) (f : Row → ℚ) :
    rank k q (lanes P unit u) K p (keyMass I w d) f =
    readBatch R (b.live+1) (batch R (b.live+1) I w (keyPrice P unit u p false)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 0))) +
    readBatch R (b.live+1) (batch R (b.live+1) I w (keyPrice P unit u p true)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 1))) := by
  rw [batchExact _ _ _ (fit false),batchExact _ _ _ (fit true),←sum_add_distrib]
  unfold rank keyMass
  apply sum_congr rfl
  intro x hx
  rw [←same x hx]
  simp only [bucketNext,keyPrice,priceEq,←mul_add,←sum_add_distrib]
  rfl
end Forward
end

namespace Forward

/-- The computation below is plain Nat arithmetic. Catalogue and weight inputs may
    use any encoding, subject to the independently checked lookup equalities. -/
def loop (w v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => loop w v i + w i * v i

theorem loopSum (w v : ℕ → ℕ) (n : ℕ) :
    loop w v n = ∑ i ∈ range n, w i * v i := by
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop,ih,sum_range_succ]

theorem loopBatch {ι : Type} {R n m : ℕ} {I : Finset ι} {w : ι → ℕ} {v : ι → ℕ → ℕ}
    {x : ℕ → ι} (h : Set.BijOn x (↑(range m)) (↑I))
    {W V : ℕ → ℕ} (hw : ∀ i < m,W i = w (x i)) (hv : ∀ i < m,V i = vec R n (v (x i))) :
    loop W V m = batch R n I w v := by
  rw [loopSum]
  unfold batch
  apply sum_bij (fun i _ => x i)
  · exact fun _ hi => h.mapsTo hi
  · exact fun _ hi _ hj e => h.injOn hi hj e
  · intro y hy
    obtain ⟨a,ha,ea⟩ := h.surjOn hy
    exact ⟨a,ha,ea⟩
  intro i hi
  rw [hw i (mem_range.mp hi),hv i (mem_range.mp hi)]

theorem rankLoop {R m M N : ℕ} (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow) (I : Finset Key)
    (w : Key → ℕ) (d : ℕ) (b : Key) (same : ∀ x ∈ I,bucket x = b)
    {x : ℕ → Key} (h : Set.BijOn x (↑(range m)) (↑I))
    {W : ℕ → ℕ} {V : Bool → ℕ → ℕ}
    (hw : ∀ i < m,W i = w (x i))
    (hv : ∀ z i,i < m → V z i = vec R (b.live+1) (keyPrice P unit u p z (x i)))
    (boundW : ∀ i < m,W i ≤ M)
    (boundV : ∀ z i,i < m → vec 1 (b.live+1) (keyPrice P unit u p z (x i)) ≤ N)
    (fit : m*(M*N)<R) (f : Row → ℚ) :
    rank k q (lanes P unit u) K p (keyMass I w d) f =
    readBatch R (b.live+1) (loop W (V false) m) (d*unit)
      (fun j => f (chooseRow K p (b.next j 0))) +
    readBatch R (b.live+1) (loop W (V true) m) (d*unit)
      (fun j => f (chooseRow K p (b.next j 1))) := by
  rw [loopBatch h hw (hv false),loopBatch h hw (hv true)]
  refine rankBatch P unit u p k q K I w d b same ?_ f
  intro z
  let S := fun i => vec 1 (b.live+1) (keyPrice P unit u p z (x i))
  rw [←loopBatch h hw (show ∀ i < m,S i = vec 1 (b.live+1) (keyPrice P unit u p z (x i))
    from fun _ _ => rfl),loopSum]
  refine lt_of_le_of_lt ?_ fit
  simpa only [sum_const,card_range,smul_eq_mul] using
    (sum_le_sum (s:=range m) (f:=fun i => W i * S i) (g:=fun _ => M*N)
      (fun i hi => Nat.mul_le_mul (boundW i (mem_range.mp hi)) (boundV z i (mem_range.mp hi))))
end Forward
end

namespace Forward
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)

def young (s : Marked) : Marked := { s with base := {s.base with three := 0}, three := 0 }

def ageWord (R a b q : ℕ) (s : Marked) :=
  a^s.base.three * ((1+4*R)^s.three *
    ((1+2*R)^(s.base.three-s.three) * (a+b*R)^(q-s.base.size)))

def ageTotal (R a b q : ℕ) (I : Finset Marked) (w : Marked → ℕ) :=
  ∑ s ∈ I,w s * ageWord R a b q s

theorem ageDigit {R a b q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (fit : ageTotal 1 a b q I w < R)
    (hab : a+b ≤ 4096) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q) (j : ℕ) :
    limb R (ageTotal R a b q I w) j = ∑ s ∈ I, w s * (a^s.base.three *
       coeff a b s.three s.base.three (q-s.base.size) j) := by
  let P : ℕ[X] := ∑ s ∈ I,C (w s)* (C (a^s.base.three) *
    series a b s.three s.base.three (q-s.base.size))
  have E : ∀ x,P.eval x = ageTotal x a b q I w := by
    intro x
    simp only [P,ageTotal,ageWord,eval_finsetSum,eval_mul,eval_C,series,
      eval_pow,eval_add,eval_X]
  rw [←E] at fit ⊢
  rw [polynomial_limb _ _ fit]
  unfold P
  rw [finsetSum_coeff]
  apply sum_congr rfl
  intro s h
  have t := hs s h
  simp only [Sound,Counts.size] at t
  rw [coeff_C_mul,coeff_C_mul,coeffEq _ _ _ _ _ _ hab (by omega) (by omega) (by omega)]

theorem ageSum {R a b q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (fit : ageTotal 1 a b q I w < R)
    (ha : 0 < a) (hab : a+b ≤ 4096) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q)
    (r d : ℕ) (eq : ∀ s ∈ I,s.base.three+(q-s.base.size)=r) (F : ℕ → ℚ) :
    readBatch R (r+1) (ageTotal R a b q I w) (d*a^r) F =
    ∑ s ∈ I,(w s:ℚ)/d * old a b s.three s.base.three (q-s.base.size) F := by
  unfold readBatch
  simp only [ageDigit fit hab hq hs,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,sum_mul,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro s h
  rw [←eq s h]
  simp only [old,Finset.sum_div,mul_sum,pow_add]
  apply sum_congr rfl
  intro j _
  have ne : (a:ℚ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

#print axioms ageSum

theorem dualSwitch (I : Finset Marked) (w : Marked → ℚ) (n p : ℕ)
    (g : Marked → ℕ → ℕ → ℚ) :
    dualScan n p (fun i h => ∑ s ∈ I,w s*g s i h) =
    ∑ s ∈ I,w s * dualScan n p (g s) := by
  simp only [dualScan,scan,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro s _
  ring

def rowMass (I : Finset Marked) (w : Marked → ℕ) (d : ℕ) : SumAt Row :=
  fun f => ∑ x ∈ I, (w x:ℚ)/d * f (.inl x)

def sendAge (R a d data q k : ℕ) (y : Marked) : SumAt Slot := fun g =>
  let r := q - y.base.size
  dualScan y.base.two y.two fun i h =>
    readBatch R (r+1) data (d*a^r) fun m =>
      if i+m<k then g (.inl (compress y (i+m) i h)) else 0

theorem arriveGrouped {R u q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (p k d : ℕ) (y : Marked)
    (fit : ageTotal 1 (denom u (index p)) (numer u (index p)) q I w < R)
    (hu : Width u) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q)
    (eq : ∀ s ∈ I,young s = y) :
    arrive u k q p (rowMass I w d) =
    sendAge R (denom u (index p)) d
      (ageTotal R (denom u (index p)) (numer u (index p)) q I w) q k y := by
  obtain ⟨ha,hab,_⟩ := measured hu (index p)
  have e : ∀ s ∈ I,s.base.three+(q-s.base.size)=q-y.base.size := by
    intro s h
    have t := (hs s h).1
    rw [←eq s h]
    simp only [Counts.size,young] at t ⊢
    omega
  funext g
  simp only [sendAge,ageSum fit ha hab hq hs _ _ e,dualSwitch]
  unfold arrive rowMass
  apply sum_congr rfl
  intro s h
  rw [←eq s h]
  exact congrArg (fun z : ℚ => (w s:ℚ)/d*z) (arrivalWordEq hu hq k p (hs s h) (fun x => g (.inl x))).symm
end Forward
end

namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

def up (x d u : ℕ) := (x*u+(d-1))/d

theorem upTight (x : ℕ) {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    (x:ℚ)/d ≤ (up x d u:ℚ)/u ∧ (up x d u:ℚ)/u < (x:ℚ)/d + 1/u := by
  have a := Nat.div_add_mod (x*u+(d-1)) d
  have h := Nat.mod_lt (x*u+(d-1)) hd
  have hd' : (0:ℚ) < d := by positivity
  have hu' : (0:ℚ) < u := by positivity
  constructor
  · rw [div_le_div_iff₀ hd' hu',mul_comm _ (d:ℚ)]
    exact_mod_cast (show x*u ≤ d*up x d u by unfold up; omega)
  · rw [← sub_lt_iff_lt_add, ← sub_div,div_lt_div_iff₀ hu' hd']
    have g : d * up x d u < x * u + d := by unfold up;omega
    have t : (d:ℚ)*up x d u < (x:ℚ)*u+d := by exact_mod_cast g
    linarith

def rounded (R n data d u : ℕ) (f : ℕ → ℚ) :=
  ∑ j ∈ range n,(up (limb R data j) d u:ℚ) / u * f j

theorem priceRound (R n data : ℕ) {d u : ℕ} (hd : 0 < d) (hu : 0 < u)
    (f : ℕ → ℚ) (nn : ∀ j < n,0 ≤ f j) :
    readBatch R n data d f ≤ rounded R n data d u f ∧
    rounded R n data d u f ≤ readBatch R n data d f + (∑ j ∈ range n,f j) / u := by
  simp only [rounded,readBatch,Finset.sum_div,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro j hj
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (upTight _ hd hu).1 (nn j (mem_range.mp hj))
  apply sum_le_sum
  intro j hj
  have g := mul_le_mul_of_nonneg_right (upTight (limb R data j) hd hu).2.le (nn j (mem_range.mp hj))
  simpa only [add_mul,div_mul_eq_mul_div,one_mul] using g

#print axioms priceRound

theorem ageRounded {R u q : ℕ} {I : Finset Marked} {w : Marked → ℕ}
    (p k d unit : ℕ) (y : Marked) (hd : 0 < d) (hi : 0 < unit)
    (fit : ageTotal 1 (denom u (index p)) (numer u (index p)) q I w < R)
    (hu : Width u) (hq : q ≤ 28) (hs : ∀ s ∈ I,Sound s q)
    (eq : ∀ s ∈ I,young s = y) (f : Slot → ℚ) (pos : ∀ x,0 ≤ f (.inl x)) :
    arrive u k q p (rowMass I w d) f ≤
    let r := q-y.base.size
    let a := denom u (index p)
    let data := ageTotal R a (numer u (index p)) q I w
    dualScan y.base.two y.two fun i h =>
      rounded R (r+1) data (d*a^r) unit fun m =>
        if i+m<k then f (.inl (compress y (i+m) i h)) else 0 := by
  rw [arriveGrouped p k d y fit hu hq hs eq]
  have ha := (measured hu (index p)).1
  simp only [sendAge,dualScan,scan]
  iterate 2
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  refine (priceRound _ _ _ (by positivity) hi _ ?_).1
  intro j _
  split
  · exact pos _
  exact le_rfl
end Forward
end

section
namespace Forward

def wild (q scale : ℕ) (w : ℕ → ℕ) : SumAt Row := fun f =>
  ∑ l ∈ range (q+1),(w l:ℚ)/scale * f (.inr l)

def bandWeight (n h y : ℕ) :=
  (min n 2).choose h * 4^h * ((n-min n 2).choose y * 2^y)

def projected (q k : ℕ) (M : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  ∑ l ∈ range (q+1), ∑ h ∈ range (min (q-l) 2+1), ∑ y ∈ range ((q-l)-min (q-l) 2+1),
    if h+y < k ∧ j ≤ l+(h+y) then w l * bandWeight (q-l) h y * M l (h+y) j else 0

theorem wildStep {scale den : ℕ} (hd : 0 < den) (hs : 0 < scale)
    (u k q p : ℕ) (A : PairCharges) (K : PolicyRow)
    (M : ℕ → ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (hM : ∀ l ≤ q, ∀ n ≤ q-l, n < k → ∀ j ≤ l+n,
      majorant A p l n j ≤ (M l n j:ℚ)/den) :
    Below q (push u k q A K p (wild q scale w))
      (wild q scale (fun j => up (projected q k M w j) den 1)) := by
  intro f nn
  simp only [wild,push,rank,arrive,fallback,banded,lift,scan,Nat.zero_add]
  refine le_trans (b:=∑ j ∈ range (q+1),
    ((projected q k M w j:ℚ)/den)/scale * f (.inr j)) ?_ ?_
  · simp only [projected,Nat.cast_sum,sum_div,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro l hl
    rw [mem_range] at hl
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro h hh
    rw [mem_range] at hh
    conv_rhs => rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [mem_range] at hy
    have fit : h+y ≤ q-l := by omega
    by_cases small : h+y < k
    · rw [if_pos small]
      simp only [mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show l+(h+y)+1 ≤ q+1 by omega)) ?_)
      · apply sum_le_sum
        intro j hj
        rw [mem_range] at hj
        rw [if_pos ⟨small,by omega⟩]
        refine le_trans (b:=(w l:ℚ)/scale * (Cohorts.unit (min (q-l) 2) 4 h *
            (Cohorts.unit (q-l-min (q-l) 2) 2 y * ((M l (h+y) j:ℚ)/den * f (.inr j))))) ?_ ?_
        · unfold Cohorts.unit
          iterate 3 apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (hM l (by omega) _ fit small _ (by omega)) (nn (.inr j) trivial)
        unfold Cohorts.unit bandWeight
        push_cast
        exact le_of_eq (by ring)
      intro j hj out
      rw [mem_range] at out
      simp [show ¬ j ≤ l+(h+y) by omega]
    simp [small]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (nn (.inr j) trivial)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_one,div_one] using (upTight (projected q k M w j) hd (show 0 < 1 by decide)).1

#print axioms wildStep

def both (P : Shelf) (den u p l n t j : ℕ) :=
  let x : Key := ⟨l,n,t,0,0,0,0⟩
  price P den u p x false j + price P den u p x true j

theorem majorBound (P : Shelf) (den u p l n j z : ℕ)
    (all : ∀ t ≤ n, both P den u p l n t j ≤ z) :
    majorant (lanes P den u) p l n j ≤ (z:ℚ)/den := by
  unfold majorant peak
  apply max_le (by positivity)
  apply Finset.sup'_le
  intro t ht
  have a := all t (Nat.lt_succ_iff.mp (mem_range.mp ht))
  let x : Key := ⟨l,n,t,0,0,0,0⟩
  change lanes P den u (index p) ∅ x.live x.arrivals x.late j false +
      lanes P den u (index p) ∅ x.live x.arrivals x.late j true ≤ _
  rw [←priceEq,←priceEq,←add_div]
  change price P den u p x false j + price P den u p x true j ≤ z at a
  exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by positivity)
end Forward
end

section
namespace Forward

def initialMark (l : ℕ) : Marked := ⟨⟨l,0,0,0⟩,0,0,0⟩

def seedMass (u q l : ℕ) := q.choose l * (u-1)^(q-l)

def seedTable (u q scale : ℕ) (K : PolicyRow) : SumAt Row := fun c =>
  ∑ l ∈ range (q+1), if l = 0 then 0 else
    if K 7 (initialMark l) then (seedMass u q l:ℚ) / u^q * c (.inl (initialMark l))
    else (up (seedMass u q l) (u^q) scale:ℚ) / scale * c (.inr l)

theorem seedRound {u q scale : ℕ} (K : PolicyRow) (hu : 0 < u) (hs : 0 < scale) :
    Below q (seed u q K) (seedTable u q scale K) := by
  intro c nn
  unfold seed rootMix seedTable
  rw [Finset.sum_div]
  apply sum_le_sum
  intro l hl
  by_cases z : l = 0
  · simp [z]
  simp only [if_neg z]
  change (q.choose l : ℚ) * (((u-1 : ℕ):ℚ)^(q-l) * c (chooseRow K 7 (initialMark l))) / (u:ℚ)^q ≤ _
  rw [←mul_assoc,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_pow]
  change ((seedMass u q l:ℚ) * c (chooseRow K 7 (initialMark l))) / ((u^q:ℕ):ℚ) ≤ _
  rw [mul_div_right_comm]
  unfold chooseRow
  split
  · simp only [Nat.cast_pow,le_refl]
  exact mul_le_mul_of_nonneg_right (upTight _ (by positivity) hs).1 (nn (.inr l) trivial)

#print axioms seedRound

theorem Below.plus {q : ℕ} {a b c d : SumAt Row} (x : Below q a b) (y : Below q c d) :
    Below q (a+c) (b+d) :=
  fun g nn => add_le_add (x g nn) (y g nn)

theorem Below.trans {q : ℕ} {a b c : SumAt Row} (x : Below q a b) (y : Below q b c) :
    Below q a c :=
  fun g nn => (x g nn).trans (y g nn)

theorem parallel {u k q p : ℕ} {A : PairCharges} {K : PolicyRow}
    {a b c d : SumAt Row}
    (x : Below q (push u k q A K p a) b)
    (y : Below q (push u k q A K p c) d) :
    Below q (push u k q A K p (a+c)) (b+d) := x.plus y
end Forward
end

namespace Forward

def Dominates {α : Type} (a b : SumAt α) :=
  ∀ f : α → ℚ, (∀ x, 0 ≤ f x) → a f ≤ b f

def Guarded (q : ℕ) (a : SumAt Row) :=
  ∀ f : Row → ℚ, (∀ x, Safe q x → 0 ≤ f x) → a (fun x => max 0 (f x)) = a f

theorem guardMixed {q scale : ℕ} {I : Finset Marked} (w : Marked → ℕ)
    (a : ℕ → ℕ) (d : ℕ) (hs : ∀ s ∈ I, Sound s q) :
    Guarded q (rowMass I w d + wild q scale a) := by
  intro f nn
  simp only [Pi.add_apply,rowMass,wild]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [max_eq_right (nn (.inl i) (hs _ hi))]
  apply sum_congr rfl
  intro l _
  rw [max_eq_right (nn (.inr l) trivial)]

theorem chargedNN (P : Shelf) (unit u : ℕ) (b : Fin 11) (l n t j : ℕ) (z : Bool) :
    0 ≤ lanes P unit u b ∅ l n t j z := by
  unfold lanes
  split <;> positivity

def rankAt (P : Shelf) (unit u p : ℕ) (K : PolicyRow) (g : Row → ℚ) : Slot → ℚ
  | .inr _ => 0
  | .inl x => ∑ j ∈ range (x.live+x.arrivals+1),
      let a := lanes P unit u (index p) ∅ x.live x.arrivals x.late j
      a false * g (chooseRow K p (x.next j 0)) + a true * g (chooseRow K p (x.next j 1))

theorem rankAtNN (P : Shelf) (unit u p : ℕ) (K : PolicyRow) (g : Row → ℚ)
    (nn : ∀ r, 0 ≤ g r) (x : Slot) : 0 ≤ rankAt P unit u p K g x := by
  cases x with
  | inr _ => exact le_rfl
  | inl _ =>
    rw [rankAt]
    exact sum_nonneg fun j _ => add_nonneg
      (mul_nonneg (chargedNN ..) (nn _)) (mul_nonneg (chargedNN ..) (nn _))

theorem completed (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow)
    (I : Finset Marked) (w : Marked → ℕ) (d : ℕ) (J : Finset Key) (v : Key → ℕ) (e : ℕ)
    (T : SumAt Row) (guard : Guarded q T)
    (age : Dominates (arrive u k q p (rowMass I w d)) (keyMass J v e))
    (price : Dominates (rank k q (lanes P unit u) K p (keyMass J v e)) T) :
    Below q (push u k q (lanes P unit u) K p (rowMass I w d)) T := by
  intro f nn
  let g := fun x => max 0 (f x)
  have ng : ∀ r, 0 ≤ g r := fun r => le_max_left ..
  have ag := age _ (rankAtNN P unit u p K g ng)
  have a : push u k q (lanes P unit u) K p (rowMass I w d) g ≤
      rank k q (lanes P unit u) K p (keyMass J v e) g := ag
  have h := a.trans (price g ng)
  rw [show T g = T f from guard f nn] at h
  refine le_trans ?_ h
  simp only [push,rank,arrive,rowMass,planned,dualScan,scan]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := currentPos u (index p)
  iterate 5
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  split
  · apply sum_le_sum
    intro j _
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
  exact le_rfl
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
