import Uniform2754ChainRadiusProofJointCard22x3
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
namespace Card22x3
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
def pile := catalogue 3 (ceilingDepth 3)
def shape := basket (ceilingDepth 3) pile ((program 22 0).late 3) (later 22 big)
def offer (i : ℕ) := supportedAt (ceilingDepth 3) pile i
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
    (hz : ∀ k,opcode 22 11 h k = ((z >>> (2*(k-1)))%4)) (k : ℕ) :
    (shape big).quote h k = mode z h k := by
  change PhysicalSum.ChainRim.rule 22 11 h k = _
  rw [PhysicalSum.ChainRim.rule,if_neg (by omega),hz,mode]
  generalize ((z >>> (2*(k-1)))%4) = i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl

theorem price4 (n : ℕ) :
    fee L B (costs big regular 4 n) = WarmMini.Tail.Card22x3.v4 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 4 n.val =
      ⟨max 66560 (WarmMini.Tail.Card22x3.pad big regular n.val*768),768,max 68608 (WarmMini.Tail.Card22x3.pad big regular n.val*1024),1024⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid4 : Real L B big regular 1 4 (WarmMini.Tail.Card22x3.dx4 L B big regular) := by
  have lo : (shape big).down 4 = 0 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx4
  refine realizeRow (rank:=0) (by decide) (fun _ => rfl)
    (price4 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 4 = ({4} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_singleton]
    simp only [price4 L B big regular]
  · rw [lo]
    exact emptyRow L B big regular

theorem price12 (n : ℕ) :
    fee L B (costs big regular 12 n) = WarmMini.Tail.Card22x3.v12 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 12 n.val =
      ⟨max 33792 (WarmMini.Tail.Card22x3.pad big regular n.val*384),384,max 71680 (WarmMini.Tail.Card22x3.pad big regular n.val*1024),1024⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid12 : Real L B big regular 2 12 (WarmMini.Tail.Card22x3.dx12 L B big regular) := by
  have lo : (shape big).down 12 = 4 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx12
  refine realizeRow (rank:=1) (by decide) (fun _ => rfl)
    (price12 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 12 = ({4,12} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B big regular,price12 L B big regular]
  · rw [lo]
    exact valid4 L B big regular

theorem price28 (n : ℕ) :
    fee L B (costs big regular 28 n) = WarmMini.Tail.Card22x3.v28 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 28 n.val =
      ⟨max 17408 (WarmMini.Tail.Card22x3.pad big regular n.val*192),192,max 69632 (WarmMini.Tail.Card22x3.pad big regular n.val*768),768⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid28 : Real L B big regular 3 28 (WarmMini.Tail.Card22x3.dx28 L B big regular) := by
  have lo : (shape big).down 28 = 12 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx28
  refine realizeRow (rank:=2) (by decide) (fun _ => rfl)
    (price28 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 28 = ({4,12,28} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B big regular,price12 L B big regular,price28 L B big regular,add_assoc]
  · rw [lo]
    exact valid12 L B big regular

theorem price60 (n : ℕ) :
    fee L B (costs big regular 60 n) = WarmMini.Tail.Card22x3.v60 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 60 n.val =
      ⟨max 9216 (WarmMini.Tail.Card22x3.pad big regular n.val*96),96,max 36864 (WarmMini.Tail.Card22x3.pad big regular n.val*384),384⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid60 : Real L B big regular 4 60 (WarmMini.Tail.Card22x3.dx60 L B big regular) := by
  have lo : (shape big).down 60 = 28 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx60
  refine realizeRow (rank:=3) (by decide) (fun _ => rfl)
    (price60 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 60 = ({4,12,28,60} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B big regular,price12 L B big regular,price28 L B big regular,price60 L B big regular,add_assoc]
  · rw [lo]
    exact valid28 L B big regular

theorem price124 (n : ℕ) :
    fee L B (costs big regular 124 n) = WarmMini.Tail.Card22x3.v124 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 124 n.val =
      ⟨max 5120 (WarmMini.Tail.Card22x3.pad big regular n.val*48),48,max 20480 (WarmMini.Tail.Card22x3.pad big regular n.val*192),192⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid124 : Real L B big regular 5 124 (WarmMini.Tail.Card22x3.dx124 L B big regular) := by
  have lo : (shape big).down 124 = 60 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx124
  refine realizeRow (rank:=4) (by decide) (fun _ => rfl)
    (price124 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 124 = ({4,12,28,60,124} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B big regular,price12 L B big regular,price28 L B big regular,price60 L B big regular,price124 L B big regular,add_assoc]
  · rw [lo]
    exact valid60 L B big regular

theorem price252 (n : ℕ) :
    fee L B (costs big regular 252 n) = WarmMini.Tail.Card22x3.v252 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 252 n.val =
      ⟨max 3072 (WarmMini.Tail.Card22x3.pad big regular n.val*24),24,max 4096 (WarmMini.Tail.Card22x3.pad big regular n.val*64),64⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid252 : Real L B big regular 6 252 (WarmMini.Tail.Card22x3.dx252 L B big regular) := by
  have lo : (shape big).down 252 = 124 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx252
  refine realizeRow (rank:=5) (by decide) (fun _ => rfl)
    (price252 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 252 = ({4,12,28,60,124,252} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B big regular,price12 L B big regular,price28 L B big regular,price60 L B big regular,price124 L B big regular,price252 L B big regular,add_assoc]
  · rw [lo]
    exact valid124 L B big regular

theorem price508 (n : ℕ) :
    fee L B (costs big regular 508 n) = WarmMini.Tail.Card22x3.v508 L B big regular n := by
  have eq (n : Fin 2) : costs big regular 508 n.val =
      ⟨max 1024 (WarmMini.Tail.Card22x3.pad big regular n.val*4),4,max 0 (WarmMini.Tail.Card22x3.pad big regular n.val*0),0⟩ := by
    cases big <;> cases regular <;> fin_cases n <;> apply ticketEq <;> decide +kernel
  cases n with
  | zero => exact congrArg (fee L B) (eq 0)
  | succ n =>
    rw [stable]
    exact congrArg (fee L B) (eq 1)

theorem valid508 : Real L B big regular 7 508 (WarmMini.Tail.Card22x3.dx508 L B big regular) := by
  have lo : (shape big).down 508 = 252 := by cases big <;> decide +kernel
  unfold Real WarmMini.Tail.Card22x3.dx508
  refine realizeRow (rank:=6) (by decide) (fun _ => rfl)
    (price508 L B big regular) (quoteRow big _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape big).bands 508 = ({4,12,28,60,124,252,508} : Finset ℕ) := by cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B big regular,price12 L B big regular,price28 L B big regular,price60 L B big regular,price124 L B big regular,price252 L B big regular,price508 L B big regular,add_assoc]
  · rw [lo]
    exact valid252 L B big regular

theorem exactCard (n : ℕ) (hn : n ≤ 14) :
    programWord (shape big) (fun i => transfer L (payAt big regular (offer i))) one
      521 (Draws.ceiling (ceilingDepth 3) pile) (floorDue 22 (Ordinary2754.cap 22) 3 22) n B =
      WarmMini.Tail.Card22x3.pay L B big regular n := by
  have h : Draws.ceiling (ceilingDepth 3) pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 3 22 = 160 := by decide +kernel
  rw [h,k,←tableEq]
  exact valid508 L B big regular 521 160 n (by omega)
#print axioms exactCard
