import Uniform2754HighSourceOrbitAverage
import Uniform2754HighSourceOrbitPhysical
import Uniform2754HighSourceCanonical
import Alias29ContactsPairAverage
import Uniform2754HighSourceSign
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
section
open Finset Contacts Batch
abbrev Bands := Fin 3 → Fin 4

def countBand (B : Bands) (j : Fin 4) : ℕ :=
  (if B 0=j then 1 else 0)+(if B 1=j then 1 else 0)+(if B 2=j then 1 else 0)

def layout (B : Bands) : Weights := (countBand B 0,countBand B 1,countBand B 2)
def sortedBy (B : Bands) (g : Fin 6) := ∀ i : Fin 3, (B (order g i)).val = band (layout B) i

theorem arrangeThree : ∀ a b c : Fin 4,
    layout ![a,b,c] ∈ Joint.terms ∧ ∃ g : Fin 6,∀ i : Fin 3,
      (![a,b,c] (order g i)).val=band (layout ![a,b,c]) i := by
  decide +kernel

theorem arrange (B : Bands) : layout B ∈ Joint.terms ∧ ∃ g,sortedBy B g := by
  have h : ![B 0,B 1,B 2]=B := by funext i;fin_cases i <;> rfl
  simpa only [h,sortedBy] using arrangeThree (B 0) (B 1) (B 2)

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} (P : Prefix s f k t)
def scheduled (lag : ℕ) (b : Fin 4) : Stop → Prop
  | none => b.val=3
  | some (d,r) => b.val < 3 ∧ lag+4*(b.val+1) ≤ d ∧ Role P d r

theorem calendar {e : Weights} {i : Fin 3} {b : Fin 4} {x : Stop}
    (m : b.val=band e i) (ok : scheduled P lag b x) :
    suitable P lag e.1 e.2.1 e.2.2 i.val x := by
  unfold band at m
  cases x with
  | none => rw [scheduled] at ok;rw [suitable];split_ifs at m <;> omega
  | some y =>
    obtain ⟨d,r⟩ := y
    rw [scheduled] at ok
    obtain ⟨ht,hd,role⟩ := ok
    rw [suitable]
    refine ⟨?_,?_,role⟩
    · split_ifs at m <;> omega
    split_ifs at m ⊢ <;> omega
#print axioms arrange
#print axioms calendar
end

section
open Finset Contacts Batch
section
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def funded (x : Bucket 3) (r : ℚ) :=
  r ≤ 0 ∨ ∃ g : Fin 6, ∀ h ∈ orbit e g,∃ a : Fin c.count,
    r ≤ c.w a ∧ booked c.P (c.L a) (c.A a) h x

theorem supports (he : e ∈ Joint.terms) (x : Bucket 3) (r : ℚ)
    (p : funded c x r) :
    (copies e:ℚ)*r ≤ ∑ g,∑ a,offer c a g x := by
  rcases p with h|⟨g,u⟩
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
      (sum_nonneg fun g _ => sum_nonneg fun a _ => offerNN c a g x)
  rw [←orbitSize e he g,←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit e g))
    (fun i _ _ => sum_nonneg fun a _ => offerNN c a i x))
  apply sum_le_sum
  intro i hi
  obtain ⟨a,h,b⟩ := u i hi
  apply le_trans _ (single_le_sum (f:=fun z => offer c z i x)
    (fun z _ => offerNN c z i x) (mem_univ a))
  simpa only [offer,Masks.ind,if_pos b,mul_one] using h

theorem coveredActual (he : e ∈ Joint.terms) (w : Bucket 3 → ℚ)
    (h : ∀ x, funded c x (w x)) : avg w ≤ c.actual := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<copies e by exact_mod_cast copiesPos e)
  rw [←avgMultiple,←fullAverage c he]
  exact avgMono fun x => supports c he x _ (h x)
#print axioms coveredActual
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}

def convertOrder (g h : Fin 6) := (shuffle h).trans (shuffle g).symm

theorem slotEq (g h : Fin 6) (i : Fin 3) :
    order g (convertOrder g h i)=order h i :=
  (shuffle g).apply_symm_apply (shuffle h i)

theorem bandEq (g h : Fin 6) (m : h ∈ orbit e g) (i : Fin 3) :
    band e (convertOrder g h i)=band e i := by
  have z := (mem_filter.mp m).2 (order h i)
  change band e (convertOrder g h i)=band e ((shuffle h).symm (shuffle h i)) at z
  simpa only [Equiv.symm_apply_apply] using z

variable (c : Choices s f k t lag e)

def symmetric :=
  ∀ (a : Fin c.count) (q : Equiv.Perm (Fin 3)), (∀ i,band e (q i)=band e i) →
    ∃ b, c.w a ≤ c.w b ∧ c.L b=c.L a ∘ q ∧
      ∀ y, c.A a y → c.A b (y ∘ q)

theorem orderedWitness (sym : symmetric c) (x : Bucket 3) (r : ℚ)
    (a : Fin c.count) (g : Fin 6) (pay : r ≤ c.w a)
    (ok : booked c.P (c.L a) (c.A a) g x) : funded c x r := by
  right
  refine ⟨g,?_⟩
  intro h u
  obtain ⟨b,w,l,z⟩ := sym a (convertOrder g h) (bandEq g h u)
  refine ⟨b,pay.trans w,?_⟩
  rw [l]
  constructor
  · intro i
    simpa only [Function.comp_apply,slotEq] using ok.1 (convertOrder g h i)
  · simpa only [Function.comp_def,slotEq] using z _ ok.2
#print axioms orderedWitness
end

section
open Finset Contacts Batch
section
section
theorem avgFinite {X I : Type} [Fintype X] (S : Finset I) (a : I → X → ℚ) :
    avg (fun x => ∑ i ∈ S,a i x) = ∑ i ∈ S,avg (a i) := by
  unfold avg
  rw [sum_comm,sum_div]

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def payout (x : Bucket 3) := (∑ g,∑ a,offer c a g x) / copies e

theorem payoutNN (x : Bucket 3) : 0 ≤ payout c x :=
  div_nonneg (sum_nonneg fun g _ => sum_nonneg fun a _ => offerNN c a g x) (by positivity)

theorem payoutAvg (he : e ∈ Joint.terms) : avg (payout c)=c.actual := by
  apply mul_left_cancel₀ (show (copies e:ℚ)≠0 by exact_mod_cast (copiesPos e).ne')
  rw [←fullAverage c he,←avgMultiple]
  congr 1
  funext x
  exact mul_div_cancel₀ _ (show (copies e:ℚ)≠0 by exact_mod_cast (copiesPos e).ne')

theorem earns (he : e ∈ Joint.terms) (sym : symmetric c) (x : Bucket 3)
    (a : Fin c.count) (g : Fin 6)
    (ok : booked c.P (c.L a) (c.A a) g x) : c.w a ≤ payout c x := by
  apply (le_div_iff₀ (by exact_mod_cast copiesPos e : (0:ℚ)<copies e)).mpr
  rw [mul_comm]
  exact supports c he x _ (orderedWitness c sym x _ a g le_rfl ok)

variable (r : ℕ) (b : ∀ s, Choices s f k t lag e)

def fee (x : Bucket 3) := collect r fun s => payout (b s) x

theorem feeNN (x : Bucket 3) : 0 ≤ fee r b x := by
  unfold fee collect
  split
  · exact add_nonneg (payoutNN _ _) (add_nonneg (payoutNN _ _) (payoutNN _ _))
  exact add_nonneg (payoutNN _ _) le_rfl

theorem feeBound (x : Bucket 3) (m : s=.full ∨ r=0) : payout (b s) x ≤ fee r b x := by
  have a := payoutNN (b .full) x
  have l := payoutNN (b .left) x
  have z := payoutNN (b .right) x
  unfold fee collect
  split
  · cases s <;> linarith
  rw [m.resolve_right (by assumption)]
  exact le_add_of_nonneg_right le_rfl

theorem feeAvg (he : e ∈ Joint.terms) : avg (fee r b)=collect r (fun s => (b s).actual) := by
  have add (x y : Bucket 3 → ℚ) : avg (fun a => x a + y a) = avg x + avg y := by
    unfold avg
    rw [sum_add_distrib,add_div]
  unfold fee
  by_cases m : r=0
  · simp only [collect,m,if_true]
    rw [add,add]
    simp only [payoutAvg _ he]
  simp only [collect,if_neg m,add_zero]
  exact payoutAvg (b .full) he
#print axioms feeAvg
end

variable {f : FrameOf} {k : Fin 3} {t : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
    (C : Programs f k t u)
def dated (a d : ℕ) := ((u.total-a).descFactorial d : ℚ) / 2048^d

def disburse (x : Bucket 3) :=
  ∑ a ∈ range (u.total+1), p (a+u.extra) *
    ∑ d ∈ range (u.total-a+1),
      dated u a d *
        ∑ e ∈ Joint.terms.toFinset, fee u.floorAge (fun s => C a d s e) x

theorem balance : avg (disburse u p C) = incoming u p C := by
  unfold disburse incoming
  rw [avgFinite]
  apply sum_congr rfl
  intro a _
  rw [avgMultiple,avgFinite]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro d _
  rw [avgMultiple,avgFinite]
  apply congrArg (dated u a d * ·)
  exact sum_congr rfl fun e he => feeAvg _ _ (List.mem_toFinset.mp he)

theorem datedNN (a d : ℕ) : 0 ≤ dated u a d := by unfold dated;positivity

theorem floorPay (pp : ∀ i,0≤p i) (x : Bucket 3) :
    0 ≤ disburse u p C x := by
  exact sum_nonneg fun a _ => mul_nonneg (pp _) (sum_nonneg fun d _ =>
    mul_nonneg (datedNN u a d) (sum_nonneg fun e _ => feeNN _ _ _))

theorem rowPay (pp : ∀ i,0≤p i) (x : Bucket 3) (a d : ℕ) (m : a+d ≤ u.total)
    (e : Weights) (he : e ∈ Joint.terms) (s : Shape) (hs : s=.full ∨ u.floorAge=0) :
    p (a+u.extra) * (dated u a d * payout (C a d s e) x) ≤ disburse u p C x := by
  unfold disburse
  refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (pp _) (sum_nonneg fun i _ =>
    mul_nonneg (datedNN u j i) (sum_nonneg fun z _ => feeNN _ _ _))) (mem_range.mpr (by omega : a < u.total+1)))
  apply mul_le_mul_of_nonneg_left _ (pp _)
  refine le_trans ?_ (single_le_sum (fun i _ => mul_nonneg (datedNN u a i)
    (sum_nonneg fun z _ => feeNN _ _ _)) (mem_range.mpr (by omega : d < u.total-a+1)))
  apply mul_le_mul_of_nonneg_left _ (datedNN u a d)
  exact (feeBound u.floorAge (fun shape => C a d shape e) x hs).trans
    (single_le_sum (fun z _ => feeNN u.floorAge (fun shape => C a d shape z) x)
      (List.mem_toFinset.mpr he))
#print axioms balance
#print axioms rowPay
end

section
variable {f : FrameOf} {k : Fin 3} {t : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
    (C : Programs f k t u)

def witnessed (x : Bucket 3) (w : ℚ) :=
  w ≤ 0 ∨ ∃ (a d : ℕ) (e : Weights) (s : Shape) (i : Fin (C a d s e).count) (g : Fin 6),
    a+d ≤ u.total ∧ e ∈ Joint.terms ∧ (s=.full ∨ u.floorAge=0) ∧
    symmetric (C a d s e) ∧ w ≤ p (a+u.extra) * (dated u a d * (C a d s e).w i) ∧
    booked (C a d s e).P ((C a d s e).L i) ((C a d s e).A i) g x

theorem witnessPay (pp : ∀ i,0≤p i) (w : Bucket 3 → ℚ)
    (cover : ∀ x,witnessed u p C x (w x)) : avg w ≤ incoming u p C := by
  rw [←balance]
  apply avgMono
  intro x
  rcases cover x with n|⟨a,d,e,s,i,g,m,he,hs,sym,h,b⟩
  · exact n.trans (floorPay u p C pp x)
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (earns (C a d s e) he sym x i g b) (datedNN u a d))
    (pp _)).trans (rowPay u p C pp x a d m e he s hs))

theorem witnessScore (pp : ∀ i,0≤p i) (w : Bucket 3 → ℚ)
    (cover : ∀ x,witnessed u p C x (w x)) (P : Joint.Grid)
    (next : controlled u C P) : avg w ≤ score u p P :=
  (witnessPay u p C pp w cover).trans (calculation u p C P pp next)
#print axioms witnessScore
end

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag : ℕ}
structure Owners (P : Prefix s f k t) (lag : ℕ) where
  labels : Bands
  plans : Fin 3 → Plan t
  legal : ∀ i,scheduled P lag (labels i) (plans i).stop
  future : (Fin 3 → Option Trace) → Prop

variable {P : Prefix s f k t} (o : Owners P lag)

def Owners.holds (x : Bucket 3) :=
  (∀ i,atStop P (realSeat i) (o.plans i).stop (x i)) ∧
  o.future (fun i => shown k (o.plans i) (x i))

def Owners.test (g : Fin 6) (y : Fin 3 → Option Trace) :=
  o.future (y ∘ (shuffle g).symm)

theorem Owners.row {g : Fin 6} (e : sortedBy o.labels g) (i : Fin 3) :
    suitable P lag (layout o.labels).1 (layout o.labels).2.1 (layout o.labels).2.2
      i.val ((o.plans ∘ order g) i).stop :=
  calendar P (e i) (o.legal (order g i))

theorem Owners.book (g : Fin 6) (x : Bucket 3) (h : o.holds x) :
    booked P (o.plans ∘ order g) (o.test g) g x := by
  refine ⟨fun i => h.1 _,?_⟩
  unfold test
  let y := fun i => shown k (o.plans i) (x i)
  change o.future ((y ∘ (shuffle g)) ∘ (shuffle g).symm)
  rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  exact h.2

theorem sortedOrbit {B : Bands} {g h : Fin 6} (a : sortedBy B g)
    (m : h ∈ orbit (layout B) g) : sortedBy B h := by
  intro i
  rw [←bandEq g h m i,←a,slotEq]

theorem Owners.payment (c : Choices s f k t lag (layout o.labels)) (x : Bucket 3)
    (r : ℚ) (hit : o.holds x)
    (menus : ∀ g,sortedBy o.labels g → ∃ a : Fin c.count,
      r ≤ c.w a ∧ c.P=P ∧ c.L a=o.plans ∘ order g ∧ ∀ y,o.test g y → c.A a y) :
    r ≤ payout c x := by
  obtain ⟨he,g,hg⟩ := arrange o.labels
  apply (le_div_iff₀ (by exact_mod_cast copiesPos (layout o.labels) :
    (0:ℚ)<copies (layout o.labels))).mpr
  rw [mul_comm]
  apply supports c he
  right
  refine ⟨g,?_⟩
  intro h m
  obtain ⟨a,l,p,b,z⟩ := menus h (sortedOrbit hg m)
  refine ⟨a,l,?_⟩
  rw [p,b]
  have q := o.book h x hit
  exact ⟨q.1,z _ q.2⟩
#print axioms Owners.payment
end

section
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
variable {n : ℕ} (hn : 3 ≤ n)

def refill (b : Bucket n) (x : Bucket 3) : Bucket n :=
  fun i => if h : i.val < 3 then x ⟨i.val,h⟩ else b i

def takeThree (b : Bucket n) : Bucket 3 := fun i => b (Fin.castLE hn i)
theorem refillAt (b : Bucket n) (x : Bucket 3) (i : Fin 3) :
    refill b x (Fin.castLE hn i)=x i := by simp [refill]

def replaceThree : Equiv.Perm (Bucket n × Bucket 3) where
  toFun w := (refill w.1 w.2,takeThree hn w.1)
  invFun w := (refill w.1 w.2,takeThree hn w.1)
  left_inv := by
    rintro ⟨b,x⟩
    refine Prod.ext ?_ (funext (refillAt hn b x))
    funext i
    by_cases h : i.val<3 <;> simp [refill,takeThree,h]
  right_inv := by
    rintro ⟨b,x⟩
    refine Prod.ext ?_ (funext (refillAt hn b x))
    funext i
    by_cases h : i.val<3 <;> simp [refill,takeThree,h]

include hn in
theorem drawAverage (A : Bucket n → Prop) :
    probability A = avg (fun b : Bucket n => probability (fun x : Bucket 3 => A (refill b x))) := by
  let v : Bucket n × Bucket 3 → ℚ := fun z => Masks.ind (A z.1)
  have e : avg v = avg (fun z => v (replaceThree hn z)) := by
    unfold avg
    rw [Equiv.sum_comp]
  rw [avgProd,avgProd] at e
  simp only [v,avgConst] at e
  exact e
#print axioms drawAverage
end

open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
variable (t : Fin 46)

def invert (a : Ticket) := deal.symm (complement t (deal a))
theorem invertTwice (a : Ticket) : invert t (invert t a)=a := by
  rw [invert,invert,Equiv.apply_symm_apply,flipTwice t,Equiv.symm_apply_apply]

theorem invertTime (a : Ticket) : Event.turn (invert t a) t.val = !(Event.turn a t.val) := by
  change (deal (invert t a)).2.1 t = !(deal a).2.1 t
  rw [invert,Equiv.apply_symm_apply]
  simp [complement]

theorem invertSite (k : Fin 3) (a : Ticket) :
    (Event.path k (invert t a)).site t.val = (Event.path k a).site t.val := by
  apply knownSite k (cut:=0) _ _ le_rfl
  unfold known invert
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,fun j h => if_neg (ne_of_lt h),fun _ _ => rfl⟩

def mirror (x : Bucket 3) := Function.update x 2 (invert t (x 2))

theorem mirrorTwice (x : Bucket 3) : mirror t (mirror t x)=x := by
  simp [mirror,invertTwice]

def reflected : Equiv.Perm (Bucket 3) :=
  ⟨mirror t,mirror t,mirrorTwice t,mirrorTwice t⟩

def foldWeight (out : Bool) (A : Bucket 3 → Prop) (x : Bucket 3) :=
  if Event.turn (x 2) t.val=out then Masks.ind (A x)+Masks.ind (A (mirror t x)) else 0

theorem sameAvg {X : Type} [Fintype X] (e : Equiv.Perm X) (f : X → ℚ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Equiv.sum_comp]

theorem foldAverage (out : Bool) (A : Bucket 3 → Prop) :
    avg (foldWeight t out A) = probability A := by
  have inv (f : Bucket 3 → ℚ) : avg (fun x => f (mirror t x)) = avg f := by
    exact sameAvg (reflected t) f
  have turn (x : Bucket 3) : Event.turn (mirror t x 2) t.val = !(Event.turn (x 2) t.val) := by
    simp [mirror,invertTime]
  let f := foldWeight t out A
  let g := fun x => Masks.ind (A x)
  have he : (fun x => f x+f (mirror t x))=(fun x => g x+g (mirror t x)) := by
    funext x
    simp only [f,g,foldWeight,turn,mirrorTwice]
    cases out <;> cases Event.turn (x 2) t.val <;> simp [add_comm]
  have z := congrArg avg he
  rw [avgPlus,avgPlus,inv,inv] at z
  change avg f=avg g
  linarith only [z]
#print axioms foldAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
