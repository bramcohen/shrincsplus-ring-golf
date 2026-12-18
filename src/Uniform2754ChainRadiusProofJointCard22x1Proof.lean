import Uniform2754ChainRadiusProofJointCard22x1
import Uniform2754ChainWarmProofCompileLate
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
namespace Scalar
namespace Direct
namespace Variable
namespace Card22x1
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 120000

theorem ticketEq (x : Ticket) (a b c d : ℕ)
    (ok : x.a=a ∧ x.b=b ∧ x.c=c ∧ x.d=d) : x=⟨a,b,c,d⟩ := by
  cases x
  simp only at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩
  rfl


variable (L B : ℕ) (big regular : Bool)
def pile := catalogue 1 (ceilingDepth 1)
def shape := basket (ceilingDepth 1) pile ((program 22 0).late 1) (later 22 big)
def offer (i : ℕ) := supportedAt (ceilingDepth 1) pile i
def payAt (A : Finset Wide.Ticket) : ℕ → Ticket :=
  if A.Nonempty then fun n => cif (rateTicket 22 big A (if regular then 1 else n))
  else fun _ => ⟨0,0,0,0⟩
def costs (i : ℕ) := payAt big regular (offer i)
def Real := Ranked L B (costs big regular) (shape big) one

theorem stable (i n : ℕ) : costs big regular i (n+1) = costs big regular i 1 := by
  unfold costs payAt
  split
  · cases regular <;> simp [rateTicket]
  rfl

theorem emptyRow : Real L B big regular 0 0 WarmMini.noMore := by
  intro d k n hd
  cases d with
  | zero => omega
  | succ d =>
    have stop : (shape big).quote 0 k = Move.draw := rfl
    have b : (shape big).bands 0 = ∅ := by cases big <;> decide +kernel
    rw [table,step]
    simp only [stop,b,Finset.sum_empty]
    rfl

theorem quoteRow (z h : ℕ) (hp : 0 < h)
    (hz : ∀ k,opcode 22 9 h k = ((z >>> (2*(k-1)))%4)) (k : ℕ) :
    (shape big).quote h k = mode z h k := by
  change PhysicalSum.ChainRim.rule 22 9 h k = _
  rw [PhysicalSum.ChainRim.rule,if_neg (by omega),hz,mode]
  generalize ((z >>> (2*(k-1)))%4) = i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl

theorem price2 (n : ℕ) :
    fee L B (costs big regular 2 n) = WarmMini.Tail.Card22x1.v2 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 2 n.val =
      ⟨max 132096 (WarmMini.Tail.Card22x1.pad big regular n.val*512),512,max 268288 (WarmMini.Tail.Card22x1.pad big regular n.val*1536),1536⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid2 : Real L B big regular 1 2 (WarmMini.Tail.Card22x1.dx2 L B big regular) := by
  have lo : (shape big).down 2 = 0 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx2
  refine realizeRow (rank:=0) (by decide) (fun _ => rfl)
    (price2 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 2 = ({2} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_singleton]
    simp only [price2 L B big regular]
  · rw [lo]
    exact emptyRow L B big regular

theorem price6 (n : ℕ) :
    fee L B (costs big regular 6 n) = WarmMini.Tail.Card22x1.v6 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 6 n.val =
      ⟨max 66560 (WarmMini.Tail.Card22x1.pad big regular n.val*256),256,max 266240 (WarmMini.Tail.Card22x1.pad big regular n.val*1024),1024⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid6 : Real L B big regular 2 6 (WarmMini.Tail.Card22x1.dx6 L B big regular) := by
  have lo : (shape big).down 6 = 2 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx6
  refine realizeRow (rank:=1) (by decide) (fun _ => rfl)
    (price6 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 6 = ({2,6} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular]
  · rw [lo]
    exact valid2 L B big regular

theorem price14 (n : ℕ) :
    fee L B (costs big regular 14 n) = WarmMini.Tail.Card22x1.v14 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 14 n.val =
      ⟨max 33792 (WarmMini.Tail.Card22x1.pad big regular n.val*128),128,max 135168 (WarmMini.Tail.Card22x1.pad big regular n.val*512),512⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid14 : Real L B big regular 3 14 (WarmMini.Tail.Card22x1.dx14 L B big regular) := by
  have lo : (shape big).down 14 = 6 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx14
  refine realizeRow (rank:=2) (by decide) (fun _ => rfl)
    (price14 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 14 = ({2,6,14} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular,price14 L B big regular,add_assoc]
  · rw [lo]
    exact valid6 L B big regular

theorem price30 (n : ℕ) :
    fee L B (costs big regular 30 n) = WarmMini.Tail.Card22x1.v30 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 30 n.val =
      ⟨max 17408 (WarmMini.Tail.Card22x1.pad big regular n.val*64),64,max 69632 (WarmMini.Tail.Card22x1.pad big regular n.val*256),256⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid30 : Real L B big regular 4 30 (WarmMini.Tail.Card22x1.dx30 L B big regular) := by
  have lo : (shape big).down 30 = 14 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx30
  refine realizeRow (rank:=3) (by decide) (fun _ => rfl)
    (price30 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 30 = ({2,6,14,30} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular,price14 L B big regular,price30 L B big regular,add_assoc]
  · rw [lo]
    exact valid14 L B big regular

theorem price62 (n : ℕ) :
    fee L B (costs big regular 62 n) = WarmMini.Tail.Card22x1.v62 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 62 n.val =
      ⟨max 9216 (WarmMini.Tail.Card22x1.pad big regular n.val*32),32,max 28672 (WarmMini.Tail.Card22x1.pad big regular n.val*64),64⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid62 : Real L B big regular 5 62 (WarmMini.Tail.Card22x1.dx62 L B big regular) := by
  have lo : (shape big).down 62 = 30 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx62
  refine realizeRow (rank:=4) (by decide) (fun _ => rfl)
    (price62 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 62 = ({2,6,14,30,62} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular,price14 L B big regular,price30 L B big regular,price62 L B big regular,add_assoc]
  · rw [lo]
    exact valid30 L B big regular

theorem price126 (n : ℕ) :
    fee L B (costs big regular 126 n) = WarmMini.Tail.Card22x1.v126 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 126 n.val =
      ⟨max 5120 (WarmMini.Tail.Card22x1.pad big regular n.val*16),16,max 0 (WarmMini.Tail.Card22x1.pad big regular n.val*0),0⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid126 : Real L B big regular 6 126 (WarmMini.Tail.Card22x1.dx126 L B big regular) := by
  have lo : (shape big).down 126 = 62 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx126
  refine realizeRow (rank:=5) (by decide) (fun _ => rfl)
    (price126 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 126 = ({2,6,14,30,62,126} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular,price14 L B big regular,price30 L B big regular,price62 L B big regular,price126 L B big regular,add_assoc]
  · rw [lo]
    exact valid62 L B big regular

theorem price254 (n : ℕ) :
    fee L B (costs big regular 254 n) = WarmMini.Tail.Card22x1.v254 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 254 n.val =
      ⟨max 3072 (WarmMini.Tail.Card22x1.pad big regular n.val*8),8,max 0 (WarmMini.Tail.Card22x1.pad big regular n.val*0),0⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid254 : Real L B big regular 7 254 (WarmMini.Tail.Card22x1.dx254 L B big regular) := by
  have lo : (shape big).down 254 = 126 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx254
  refine realizeRow (rank:=6) (by decide) (fun _ => rfl)
    (price254 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 254 = ({2,6,14,30,62,126,254} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular,price14 L B big regular,price30 L B big regular,price62 L B big regular,price126 L B big regular,price254 L B big regular,add_assoc]
  · rw [lo]
    exact valid126 L B big regular

theorem price510 (n : ℕ) :
    fee L B (costs big regular 510 n) = WarmMini.Tail.Card22x1.v510 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 510 n.val =
      ⟨max 1024 (WarmMini.Tail.Card22x1.pad big regular n.val*2),2,max 0 (WarmMini.Tail.Card22x1.pad big regular n.val*0),0⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid510 : Real L B big regular 8 510 (WarmMini.Tail.Card22x1.dx510 L B big regular) := by
  have lo : (shape big).down 510 = 254 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x1.dx510
  refine realizeRow (rank:=7) (by decide) (fun _ => rfl)
    (price510 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 510 = ({2,6,14,30,62,126,254,510} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big regular,price6 L B big regular,price14 L B big regular,price30 L B big regular,price62 L B big regular,price126 L B big regular,price254 L B big regular,price510 L B big regular,add_assoc]
  · rw [lo]
    exact valid254 L B big regular

theorem exactCard (n : ℕ) (hn : n ≤ 14) :
    programWord (shape big) (fun i => transfer L (payAt big regular (offer i))) one
      521 (Draws.ceiling (ceilingDepth 1) pile) (floorDue 22 (Ordinary2754.cap 22) 1 22) n B =
      WarmMini.Tail.Card22x1.pay L B big regular n := by
  have h : Draws.ceiling (ceilingDepth 1) pile = 510 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 1 22 = 413 := by decide +kernel
  rw [h,k,←tableEq]
  exact valid510 L B big regular 521 413 n (by omega)
#print axioms exactCard
