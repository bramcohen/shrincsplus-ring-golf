import Uniform2754ChainRadiusProofJointLate22x3Big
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
namespace Late22x3Big
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 120000

theorem ticketEq (x : Ticket) (a b c d : ℕ)
    (ok : x.a=a ∧ x.b=b ∧ x.c=c ∧ x.d=d) : x=⟨a,b,c,d⟩ := by
  cases x
  simp only at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩
  rfl

variable (L B : ℕ)


def pile := catalogue 3 (ceilingDepth 3)
def shape := basket (ceilingDepth 3) pile ((program 22 0).late 3) (later 22 true)
def offer (i : ℕ) := supportedAt (ceilingDepth 3) pile i
def payAt (A : Finset Wide.Ticket) : ℕ → Ticket :=
  if A.Nonempty then (fun n => cif (rateTicket 22 true A n))
  else fun _ => ⟨0,0,0,0⟩

def costs (i : ℕ) := payAt (offer i)
def Real := Ranked L B costs shape one

theorem unroll (A : Finset Wide.Ticket) :
    latePass L 22 true A = transfer L (payAt A) := by
  unfold latePass payAt
  split
  · rfl
  funext x n R
  cases n <;> simp [transfer]

theorem stable (i n : ℕ) : costs i (n+1) = costs i 1 := by
  unfold costs payAt
  split
  · simp [rateTicket]
  rfl

theorem emptyRow : Real L B 0 0 WarmMini.noMore := by
  intro d k n hd
  cases d with
  | zero => omega
  | succ d =>
    have stop : shape.quote 0 k = Move.draw := rfl
    have b : shape.bands 0 = ∅ := by decide +kernel
    rw [table,step]
    simp only [stop,b,Finset.sum_empty]
    rfl

theorem quoteRow (z h : ℕ) (hp : 0 < h)
    (hz : ∀ k,opcode 22 11 h k = ((z >>> (2*(k-1)))%4)) (k : ℕ) :
    shape.quote h k = mode z h k := by
  change PhysicalSum.ChainRim.rule 22 11 h k = _
  rw [PhysicalSum.ChainRim.rule,if_neg (by omega),hz,mode]
  generalize ((z >>> (2*(k-1)))%4) = i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl

theorem price4 (n : ℕ) : fee L B (costs 4 n) = WarmMini.Tail.Late22x3Big.v4 L B n := by
  have e : costs 4 0 = ⟨66560,768,68608,1024⟩ := by apply ticketEq; decide +kernel
  have f : costs 4 1 = ⟨121344,768,161792,1024⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v4]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v4]

theorem valid4 : Real L B 1 4 (WarmMini.Tail.Late22x3Big.dx4 L B) := by
  have lo : shape.down 4 = 0 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx4
  refine realizeRow (rank:=0) (by decide) (fun _ => rfl)
    (price4 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 4 = ({4} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_singleton]
    simp only [price4 L B]
  · rw [lo]
    exact emptyRow L B

theorem price12 (n : ℕ) : fee L B (costs 12 n) = WarmMini.Tail.Late22x3Big.v12 L B n := by
  have e : costs 12 0 = ⟨33792,384,71680,1024⟩ := by apply ticketEq; decide +kernel
  have f : costs 12 1 = ⟨60672,384,161792,1024⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v12]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v12]

theorem valid12 : Real L B 2 12 (WarmMini.Tail.Late22x3Big.dx12 L B) := by
  have lo : shape.down 12 = 4 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx12
  refine realizeRow (rank:=1) (by decide) (fun _ => rfl)
    (price12 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 12 = ({4,12} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B,price12 L B]
  · rw [lo]
    exact valid4 L B

theorem price28 (n : ℕ) : fee L B (costs 28 n) = WarmMini.Tail.Late22x3Big.v28 L B n := by
  have e : costs 28 0 = ⟨17408,192,69632,768⟩ := by apply ticketEq; decide +kernel
  have f : costs 28 1 = ⟨30336,192,121344,768⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v28]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v28]

theorem valid28 : Real L B 3 28 (WarmMini.Tail.Late22x3Big.dx28 L B) := by
  have lo : shape.down 28 = 12 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx28
  refine realizeRow (rank:=2) (by decide) (fun _ => rfl)
    (price28 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 28 = ({4,12,28} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B,price12 L B,price28 L B,add_assoc]
  · rw [lo]
    exact valid12 L B

theorem price60 (n : ℕ) : fee L B (costs 60 n) = WarmMini.Tail.Late22x3Big.v60 L B n := by
  have e : costs 60 0 = ⟨9216,96,36864,384⟩ := by apply ticketEq; decide +kernel
  have f : costs 60 1 = ⟨15168,96,60672,384⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v60]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v60]

theorem valid60 : Real L B 4 60 (WarmMini.Tail.Late22x3Big.dx60 L B) := by
  have lo : shape.down 60 = 28 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx60
  refine realizeRow (rank:=3) (by decide) (fun _ => rfl)
    (price60 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 60 = ({4,12,28,60} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B,price12 L B,price28 L B,price60 L B,add_assoc]
  · rw [lo]
    exact valid28 L B

theorem price124 (n : ℕ) : fee L B (costs 124 n) = WarmMini.Tail.Late22x3Big.v124 L B n := by
  have e : costs 124 0 = ⟨5120,48,20480,192⟩ := by apply ticketEq; decide +kernel
  have f : costs 124 1 = ⟨7584,48,30336,192⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v124]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v124]

theorem valid124 : Real L B 5 124 (WarmMini.Tail.Late22x3Big.dx124 L B) := by
  have lo : shape.down 124 = 60 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx124
  refine realizeRow (rank:=4) (by decide) (fun _ => rfl)
    (price124 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 124 = ({4,12,28,60,124} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B,price12 L B,price28 L B,price60 L B,price124 L B,add_assoc]
  · rw [lo]
    exact valid60 L B

theorem price252 (n : ℕ) : fee L B (costs 252 n) = WarmMini.Tail.Late22x3Big.v252 L B n := by
  have e : costs 252 0 = ⟨3072,24,4096,64⟩ := by apply ticketEq; decide +kernel
  have f : costs 252 1 = ⟨3792,24,10112,64⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v252]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v252]

theorem valid252 : Real L B 6 252 (WarmMini.Tail.Late22x3Big.dx252 L B) := by
  have lo : shape.down 252 = 124 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx252
  refine realizeRow (rank:=5) (by decide) (fun _ => rfl)
    (price252 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 252 = ({4,12,28,60,124,252} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B,price12 L B,price28 L B,price60 L B,price124 L B,price252 L B,add_assoc]
  · rw [lo]
    exact valid124 L B

theorem price508 (n : ℕ) : fee L B (costs 508 n) = WarmMini.Tail.Late22x3Big.v508 L B n := by
  have e : costs 508 0 = ⟨1024,4,0,0⟩ := by apply ticketEq; decide +kernel
  have f : costs 508 1 = ⟨1024,4,0,0⟩ := by apply ticketEq; decide +kernel
  cases n with
  | zero => rw [e];simp [fee,WarmMini.Tail.Late22x3Big.v508]
  | succ n => rw [stable,f];simp [fee,WarmMini.Tail.Late22x3Big.v508]

theorem valid508 : Real L B 7 508 (WarmMini.Tail.Late22x3Big.dx508 L B) := by
  have lo : shape.down 508 = 252 := by decide +kernel
  unfold Real WarmMini.Tail.Late22x3Big.dx508
  refine realizeRow (rank:=6) (by decide) (fun _ => rfl)
    (price508 L B) (quoteRow _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : shape.bands 508 = ({4,12,28,60,124,252,508} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price4 L B,price12 L B,price28 L B,price60 L B,price124 L B,price252 L B,price508 L B,add_assoc]
  · rw [lo]
    exact valid252 L B


theorem rearPricing10 (B n : ℕ) (hn : n ≤ 14) :
    BatchMenu.back n 22 10 ({3} : Mask) true n B = WarmMini.Tail.Late22x3Big.pay 256 B n := by
  have h : Draws.ceiling (ceilingDepth 3) pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 3 10 = 256 := by decide +kernel
  simp [BatchMenu.back,Wide.History2754.firstLoss]
  change programWord shape (fun i => latePass n 22 true (offer i))
    one 521 (Draws.ceiling (ceilingDepth 3) pile) (floorDue 22 (Ordinary2754.cap 22) 3 10) n B = _
  simp only [h,k,unroll,←tableEq]
  exact valid508 n B 521 256 n (by omega)

theorem bills10 (n : Fin 15) : WarmMini.Tail.Late22x3Big.bill10 n.val := by
  fin_cases n
  · exact WarmMini.Tail.Late22x3Big.checked10x0
  · exact WarmMini.Tail.Late22x3Big.checked10x1
  · exact WarmMini.Tail.Late22x3Big.checked10x2
  · exact WarmMini.Tail.Late22x3Big.checked10x3
  · exact WarmMini.Tail.Late22x3Big.checked10x4
  · exact WarmMini.Tail.Late22x3Big.checked10x5
  · exact WarmMini.Tail.Late22x3Big.checked10x6
  · exact WarmMini.Tail.Late22x3Big.checked10x7
  · exact WarmMini.Tail.Late22x3Big.checked10x8
  · exact WarmMini.Tail.Late22x3Big.checked10x9
  · exact WarmMini.Tail.Late22x3Big.checked10x10
  · exact WarmMini.Tail.Late22x3Big.checked10x11
  · exact WarmMini.Tail.Late22x3Big.checked10x12
  · exact WarmMini.Tail.Late22x3Big.checked10x13
  · exact WarmMini.Tail.Late22x3Big.checked10x14

theorem allRows10 (n s j : ℕ) (hn : n ≤ 14) (hs : s ≤ n) (hj : j ≤ n) :
    finalRows 22 10 ({3} : Mask) true n s j =
      _root_.Uniform2754.Small.Packed.limb (BatchMenu.radix n) (WarmMini.Tail.Late22x3Big.expected10 n) (s*(n+1)+j) := by
  have h := bills10 ⟨n,by omega⟩
  change WarmMini.Tail.Late22x3Big.pay 256 1 n < BatchMenu.radix n ∧
    WarmMini.Tail.Late22x3Big.pay 256 (BatchMenu.radix n) n = WarmMini.Tail.Late22x3Big.expected10 n at h
  rw [backRead _ _ _ _ _ _ _ hs hj (by rw [rearPricing10 _ _ hn]; exact h.1),
    pull,rearPricing10 _ _ hn,h.2]

#print axioms allRows10

theorem rearPricing11 (B n : ℕ) (hn : n ≤ 14) :
    BatchMenu.back n 22 11 ({3} : Mask) true n B = WarmMini.Tail.Late22x3Big.pay 160 B n := by
  have h : Draws.ceiling (ceilingDepth 3) pile = 508 := by decide +kernel
  have k : floorDue 22 (Ordinary2754.cap 22) 3 11 = 160 := by decide +kernel
  simp [BatchMenu.back,Wide.History2754.firstLoss]
  change programWord shape (fun i => latePass n 22 true (offer i))
    one 521 (Draws.ceiling (ceilingDepth 3) pile) (floorDue 22 (Ordinary2754.cap 22) 3 11) n B = _
  simp only [h,k,unroll,←tableEq]
  exact valid508 n B 521 160 n (by omega)

theorem bills11 (n : Fin 15) : WarmMini.Tail.Late22x3Big.bill11 n.val := by
  fin_cases n
  · exact WarmMini.Tail.Late22x3Big.checked11x0
  · exact WarmMini.Tail.Late22x3Big.checked11x1
  · exact WarmMini.Tail.Late22x3Big.checked11x2
  · exact WarmMini.Tail.Late22x3Big.checked11x3
  · exact WarmMini.Tail.Late22x3Big.checked11x4
  · exact WarmMini.Tail.Late22x3Big.checked11x5
  · exact WarmMini.Tail.Late22x3Big.checked11x6
  · exact WarmMini.Tail.Late22x3Big.checked11x7
  · exact WarmMini.Tail.Late22x3Big.checked11x8
  · exact WarmMini.Tail.Late22x3Big.checked11x9
  · exact WarmMini.Tail.Late22x3Big.checked11x10
  · exact WarmMini.Tail.Late22x3Big.checked11x11
  · exact WarmMini.Tail.Late22x3Big.checked11x12
  · exact WarmMini.Tail.Late22x3Big.checked11x13
  · exact WarmMini.Tail.Late22x3Big.checked11x14

theorem allRows11 (n s j : ℕ) (hn : n ≤ 14) (hs : s ≤ n) (hj : j ≤ n) :
    finalRows 22 11 ({3} : Mask) true n s j =
      _root_.Uniform2754.Small.Packed.limb (BatchMenu.radix n) (WarmMini.Tail.Late22x3Big.expected11 n) (s*(n+1)+j) := by
  have h := bills11 ⟨n,by omega⟩
  change WarmMini.Tail.Late22x3Big.pay 160 1 n < BatchMenu.radix n ∧
    WarmMini.Tail.Late22x3Big.pay 160 (BatchMenu.radix n) n = WarmMini.Tail.Late22x3Big.expected11 n at h
  rw [backRead _ _ _ _ _ _ _ hs hj (by rw [rearPricing11 _ _ hn]; exact h.1),
    pull,rearPricing11 _ _ hn,h.2]

#print axioms allRows11
