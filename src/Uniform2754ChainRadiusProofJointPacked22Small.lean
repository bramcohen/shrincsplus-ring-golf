import Uniform2754ChainRadiusProofJointPilot22
import Uniform2754ChainWarmProofCompile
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

namespace Pilot22Small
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

def costs (far : Bool) (i : ℕ) := advanceCost 22 false (firstMenu 0 far i)
def shape (far : Bool) := stamps (program 22 0).first (stampOp 22 false 0 far)
def Real (far : Bool) := Realize L B (costs far) (shape far) one

theorem emptyRow (far : Bool) : Real L B far 0 WarmMini.noMore := by
  intro d k n hd
  cases d with
  | zero => omega
  | succ d =>
    have stop : (shape far).quote 0 k = Move.draw := rfl
    have b : (shape far).bands 0 = ∅ := by
      change (Wide.History2754.levels.filter (fun i => 0 < i ∧ i ≤ 0)) = ∅
      decide +kernel
    rw [table,step]
    simp only [stop,b,Finset.sum_empty]
    rfl

theorem quoteRow (far : Bool) (z h : ℕ) (hp : 0 < h)
    (hz : ∀ k, opcode 22 0 h k = ((z >>> (2*(k-1)))%4)) (k : ℕ) :
    (shape far).quote h k = mode z h k := by
  change PhysicalSum.ChainRim.rule 22 0 h k = _
  rw [PhysicalSum.ChainRim.rule,if_neg (by omega),hz,mode]
  generalize ((z >>> (2*(k-1)))%4) = i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl

theorem price0x2 (n : ℕ) : fee L B (costs false 2 n) = (132096+512*B) := by
  have e : costs false 2 0 = ⟨132096,512,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 2 0) = _
  rw [e]
  simp [fee]

theorem valid0x2 : Real L B false 2 (WarmMini.Pilot22.d0x2 B) := by
  have lo : (shape false).down 2 = 0 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x2
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x2 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 2 = ({2} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_singleton]
    simp only [price0x2 L B]
  · rw [lo]
    exact emptyRow L B false

theorem price0x6 (n : ℕ) : fee L B (costs false 6 n) = (66560+256*B) := by
  have e : costs false 6 0 = ⟨66560,256,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 6 0) = _
  rw [e]
  simp [fee]

theorem valid0x6 : Real L B false 6 (WarmMini.Pilot22.d0x6 B) := by
  have lo : (shape false).down 6 = 2 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x6
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x6 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 6 = ({2,6} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price0x2 L B,price0x6 L B]
  · rw [lo]
    exact valid0x2 L B

theorem price0x14 (n : ℕ) : fee L B (costs false 14 n) = (33792+128*B) := by
  have e : costs false 14 0 = ⟨33792,128,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 14 0) = _
  rw [e]
  simp [fee]

theorem valid0x14 : Real L B false 14 (WarmMini.Pilot22.d0x14 B) := by
  have lo : (shape false).down 14 = 6 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x14
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x14 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 14 = ({2,6,14} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price0x2 L B,price0x6 L B,price0x14 L B,add_assoc]
  · rw [lo]
    exact valid0x6 L B

theorem price0x30 (n : ℕ) : fee L B (costs false 30 n) = (17408+64*B) := by
  have e : costs false 30 0 = ⟨17408,64,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 30 0) = _
  rw [e]
  simp [fee]

theorem valid0x30 : Real L B false 30 (WarmMini.Pilot22.d0x30 B) := by
  have lo : (shape false).down 30 = 14 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x30
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x30 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 30 = ({2,6,14,30} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price0x2 L B,price0x6 L B,price0x14 L B,price0x30 L B,add_assoc]
  · rw [lo]
    exact valid0x14 L B

theorem price0x62 (n : ℕ) : fee L B (costs false 62 n) = (9216+32*B) := by
  have e : costs false 62 0 = ⟨9216,32,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 62 0) = _
  rw [e]
  simp [fee]

theorem valid0x62 : Real L B false 62 (WarmMini.Pilot22.d0x62 B) := by
  have lo : (shape false).down 62 = 30 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x62
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x62 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 62 = ({2,6,14,30,62} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price0x2 L B,price0x6 L B,price0x14 L B,price0x30 L B,price0x62 L B,add_assoc]
  · rw [lo]
    exact valid0x30 L B

theorem price0x126 (n : ℕ) : fee L B (costs false 126 n) = (5120+16*B) := by
  have e : costs false 126 0 = ⟨5120,16,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 126 0) = _
  rw [e]
  simp [fee]

theorem valid0x126 : Real L B false 126 (WarmMini.Pilot22.d0x126 B) := by
  have lo : (shape false).down 126 = 62 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x126
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x126 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 126 = ({2,6,14,30,62,126} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price0x2 L B,price0x6 L B,price0x14 L B,price0x30 L B,price0x62 L B,price0x126 L B,add_assoc]
  · rw [lo]
    exact valid0x62 L B

theorem price0x254 (n : ℕ) : fee L B (costs false 254 n) = (3072+8*B) := by
  have e : costs false 254 0 = ⟨3072,8,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs false 254 0) = _
  rw [e]
  simp [fee]

theorem valid0x254 : Real L B false 254 (WarmMini.Pilot22.d0x254 B) := by
  have lo : (shape false).down 254 = 126 := by decide +kernel
  unfold Real WarmMini.Pilot22.d0x254
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price0x254 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape false).bands 254 = ({2,6,14,30,62,126,254} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price0x2 L B,price0x6 L B,price0x14 L B,price0x30 L B,price0x62 L B,price0x126 L B,price0x254 L B,add_assoc]
  · rw [lo]
    exact valid0x126 L B

theorem price1x2 (n : ℕ) : fee L B (costs true 2 n) = (66560+384*B) := by
  have e : costs true 2 0 = ⟨66560,384,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 2 0) = _
  rw [e]
  simp [fee]

theorem valid1x2 : Real L B true 2 (WarmMini.Pilot22.d1x2 B) := by
  have lo : (shape true).down 2 = 0 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x2
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x2 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 2 = ({2} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_singleton]
    simp only [price1x2 L B]
  · rw [lo]
    exact emptyRow L B true

theorem price1x6 (n : ℕ) : fee L B (costs true 6 n) = (33792+192*B) := by
  have e : costs true 6 0 = ⟨33792,192,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 6 0) = _
  rw [e]
  simp [fee]

theorem valid1x6 : Real L B true 6 (WarmMini.Pilot22.d1x6 B) := by
  have lo : (shape true).down 6 = 2 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x6
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x6 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 6 = ({2,6} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price1x2 L B,price1x6 L B]
  · rw [lo]
    exact valid1x2 L B

theorem price1x14 (n : ℕ) : fee L B (costs true 14 n) = (17408+96*B) := by
  have e : costs true 14 0 = ⟨17408,96,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 14 0) = _
  rw [e]
  simp [fee]

theorem valid1x14 : Real L B true 14 (WarmMini.Pilot22.d1x14 B) := by
  have lo : (shape true).down 14 = 6 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x14
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x14 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 14 = ({2,6,14} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price1x2 L B,price1x6 L B,price1x14 L B,add_assoc]
  · rw [lo]
    exact valid1x6 L B

theorem price1x30 (n : ℕ) : fee L B (costs true 30 n) = (9216+48*B) := by
  have e : costs true 30 0 = ⟨9216,48,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 30 0) = _
  rw [e]
  simp [fee]

theorem valid1x30 : Real L B true 30 (WarmMini.Pilot22.d1x30 B) := by
  have lo : (shape true).down 30 = 14 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x30
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x30 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 30 = ({2,6,14,30} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price1x2 L B,price1x6 L B,price1x14 L B,price1x30 L B,add_assoc]
  · rw [lo]
    exact valid1x14 L B

theorem price1x62 (n : ℕ) : fee L B (costs true 62 n) = (5120+24*B) := by
  have e : costs true 62 0 = ⟨5120,24,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 62 0) = _
  rw [e]
  simp [fee]

theorem valid1x62 : Real L B true 62 (WarmMini.Pilot22.d1x62 B) := by
  have lo : (shape true).down 62 = 30 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x62
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x62 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 62 = ({2,6,14,30,62} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price1x2 L B,price1x6 L B,price1x14 L B,price1x30 L B,price1x62 L B,add_assoc]
  · rw [lo]
    exact valid1x30 L B

theorem price1x126 (n : ℕ) : fee L B (costs true 126 n) = (3072+12*B) := by
  have e : costs true 126 0 = ⟨3072,12,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 126 0) = _
  rw [e]
  simp [fee]

theorem valid1x126 : Real L B true 126 (WarmMini.Pilot22.d1x126 B) := by
  have lo : (shape true).down 126 = 62 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x126
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x126 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 126 = ({2,6,14,30,62,126} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price1x2 L B,price1x6 L B,price1x14 L B,price1x30 L B,price1x62 L B,price1x126 L B,add_assoc]
  · rw [lo]
    exact valid1x62 L B

theorem price1x254 (n : ℕ) : fee L B (costs true 254 n) = (1024+2*B) := by
  have e : costs true 254 0 = ⟨1024,2,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (costs true 254 0) = _
  rw [e]
  simp [fee]

theorem valid1x254 : Real L B true 254 (WarmMini.Pilot22.d1x254 B) := by
  have lo : (shape true).down 254 = 126 := by decide +kernel
  unfold Real WarmMini.Pilot22.d1x254
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price1x254 L B) (quoteRow _ _ _ (by decide) (fun _ => rfl)) ?_ ?_
  · intro b k g
    have bands : (shape true).bands 254 = ({2,6,14,30,62,126,254} : Finset ℕ) := by decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price1x2 L B,price1x6 L B,price1x14 L B,price1x30 L B,price1x62 L B,price1x126 L B,price1x254 L B,add_assoc]
  · rw [lo]
    exact valid1x126 L B

theorem endPrice (L B : ℕ) (n : ℕ) :
    fee L B (advanceCost 22 false (anchor 0) n) = 1024 + 2 * B := by
  have z : advanceCost 22 false (anchor 0) 0 = ⟨1024,2,0,0⟩ := by apply ticketEq; decide +kernel
  change fee L B (advanceCost 22 false (anchor 0) 0) = _
  rw [z]
  simp [fee]

theorem frontPricing (B n c : ℕ) (hn : n ≤ 8) :
    BatchMenu.front n 22 0 c ({0} : Mask) false n B = WarmMini.Pilot22.pay B n := by
  have base : frontLayer n 22 0 ({0} : Mask) false = one := by
    have xs : earlySlots ({0} : Mask) 0 [0,1,2,3] = [] := by decide +kernel
    rw [frontLayer,xs,wordLayer]
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,←tableEq,base]
  have cc : c * (2^((0:Fin 4).val+1)-2) = 0 := by simp
  have e : Second.need 22 (Ordinary2754.cap 22) (28+(0:Fin 4).val+1) 512 = 419 := by decide +kernel
  have f : 256 - Wave.window 22 (Ordinary2754.cap 22) (36-(28+(0:Fin 4).val+1)) 256 - 22*2 = 179 := by decide +kernel
  simp only [cc,Nat.sub_zero,e,f]
  have layer : (program 22 0).depth = 521 := rfl
  rw [layer]
  have near := valid0x254 n B 521 419 n (by omega)
  cases n with
  | zero =>
    rw [transfer,mul_zero,add_zero,WarmMini.Pilot22.pay]
    exact near
  | succ n =>
    rw [transfer,WarmMini.Pilot22.pay,←tableEq]
    change table (n+1) B (costs false) (shape false) one 521 254 419 (n+1) +
      WarmMini.coeff * (fee (n+1) B (advanceCost 22 false (anchor 0) n) *
        table (n+1) B (costs true) (shape true) one 521 254 179 n) = _
    rw [near,endPrice,valid1x254 (n+1) B 521 179 n (by omega)]

theorem bills (n : Fin 9) : WarmMini.Pilot22.bill n.val := by
  fin_cases n
  · exact WarmMini.Pilot22.checked0
  · exact WarmMini.Pilot22.checked1
  · exact WarmMini.Pilot22.checked2
  · exact WarmMini.Pilot22.checked3
  · exact WarmMini.Pilot22.checked4
  · exact WarmMini.Pilot22.checked5
  · exact WarmMini.Pilot22.checked6
  · exact WarmMini.Pilot22.checked7
  · exact WarmMini.Pilot22.checked8

theorem allRows (c n j : ℕ) (hn : n ≤ 8) (hj : j ≤ n) :
    initialRows 22 0 c ({0} : Mask) false n 0 j =
      _root_.Uniform2754.Small.Packed.limb (BatchMenu.radix n) (WarmMini.Pilot22.expected n) j := by
  have h := bills ⟨n,by omega⟩
  change WarmMini.Pilot22.pay 1 n < BatchMenu.radix n ∧
    WarmMini.Pilot22.pay (BatchMenu.radix n) n = WarmMini.Pilot22.expected n at h
  rw [frontRead _ _ _ _ _ _ _ hj (by rw [frontPricing _ _ _ hn]; exact h.1),
    pull,frontPricing _ _ _ hn,h.2,zero_mul,zero_add]

#print axioms allRows
