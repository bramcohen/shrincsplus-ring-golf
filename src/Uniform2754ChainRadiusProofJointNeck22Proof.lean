import Uniform2754ChainRadiusProofJointNeck22
import Uniform2754ChainWarmProofJoinRows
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

namespace Neck22
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 120000

theorem ticketEq (x : Ticket) (a b c d : ℕ)
    (ok : x.a=a ∧ x.b=b ∧ x.c=c ∧ x.d=d) : x=⟨a,b,c,d⟩ := by
  cases x
  simp only at ok
  rcases ok with ⟨rfl,rfl,rfl,rfl⟩
  rfl


variable (L B : ℕ) (big : Bool) (s : Fin 4)
def pile := catalogue s 8
def shape := basket 8 (pile s) ((program 22 0).early s) (earlyOp 22 big)
def offer (i : ℕ) := supportedAt 8 (pile s) i
def payAt (A : Finset Wide.Ticket) : ℕ → Ticket :=
  if A.Nonempty then advanceCost 22 big (menu A earlyUnit)
  else fun _ => ⟨0,0,0,0⟩
def costs (i : ℕ) := payAt big (offer s i)
def Real := Realize L B (costs big s) (shape big s) one
theorem unroll (A : Finset Wide.Ticket) :
    earlyPass L 22 big A = transfer L (payAt big A) := by
  unfold earlyPass payAt
  split
  · rfl
  funext x n R
  cases n <;> simp [transfer]

theorem emptyRow : Real L B big s 0 WarmMini.noMore := by
  intro d k n hd
  cases d with
  | zero => omega
  | succ d =>
    have stop : (shape big s).quote 0 k = Move.draw := rfl
    have b : (shape big s).bands 0 = ∅ := by fin_cases s <;> cases big <;> decide +kernel
    rw [table,step]
    simp only [stop,b,Finset.sum_empty]
    rfl

theorem quoteRow (z h : ℕ) (hp : 0 < h)
    (hz : ∀ k, opcode 22 (4+s.val) h k = ((z >>> (2*(k-1)))%4)) (k : ℕ) :
    (shape big s).quote h k = mode z h k := by
  change PhysicalSum.ChainRim.rule 22 (4+s.val) h k = _
  rw [PhysicalSum.ChainRim.rule,if_neg (by omega),hz,mode]
  generalize ((z >>> (2*(k-1)))%4) = i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _+3 => rfl

theorem price2 (n : ℕ) :
    fee L B (costs big s 2 n) = (132096+512*B) := by
  have eq : costs big s 2 0 = ⟨132096,512,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 2 n = costs big s 2 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid2 (hs : s ≠ 0) : Real L B big s 2 (WarmMini.Neck22.d2 B) := by
  have lo : (shape big s).down 2 = 0 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d2
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price2 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 2 = ({2} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_singleton]
    simp only [price2 L B big s]
  · rw [lo]
    exact emptyRow L B big s

theorem price6 (n : ℕ) :
    fee L B (costs big s 6 n) = (66560+256*B) := by
  have eq : costs big s 6 0 = ⟨66560,256,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 6 n = costs big s 6 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid6 (hs : s ≠ 0) : Real L B big s 6 (WarmMini.Neck22.d6 B) := by
  have lo : (shape big s).down 6 = 2 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d6
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price6 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 6 = ({2,6} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s]
  · rw [lo]
    exact valid2 L B big s hs

theorem price14 (n : ℕ) :
    fee L B (costs big s 14 n) = (33792+128*B) := by
  have eq : costs big s 14 0 = ⟨33792,128,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 14 n = costs big s 14 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid14 (hs : s ≠ 0) : Real L B big s 14 (WarmMini.Neck22.d14 B) := by
  have lo : (shape big s).down 14 = 6 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d14
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price14 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 14 = ({2,6,14} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,add_assoc]
  · rw [lo]
    exact valid6 L B big s hs

theorem price30 (n : ℕ) :
    fee L B (costs big s 30 n) = (17408+64*B) := by
  have eq : costs big s 30 0 = ⟨17408,64,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 30 n = costs big s 30 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid30 (hs : s ≠ 0) : Real L B big s 30 (WarmMini.Neck22.d30 B) := by
  have lo : (shape big s).down 30 = 14 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d30
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price30 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 30 = ({2,6,14,30} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,price30 L B big s,add_assoc]
  · rw [lo]
    exact valid14 L B big s hs

theorem price62 (n : ℕ) :
    fee L B (costs big s 62 n) = (9216+32*B) := by
  have eq : costs big s 62 0 = ⟨9216,32,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 62 n = costs big s 62 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid62 (hs : s ≠ 0) : Real L B big s 62 (WarmMini.Neck22.d62 B) := by
  have lo : (shape big s).down 62 = 30 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d62
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price62 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 62 = ({2,6,14,30,62} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,price30 L B big s,price62 L B big s,add_assoc]
  · rw [lo]
    exact valid30 L B big s hs

theorem price126 (n : ℕ) :
    fee L B (costs big s 126 n) = (5120+16*B) := by
  have eq : costs big s 126 0 = ⟨5120,16,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 126 n = costs big s 126 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid126 (hs : s ≠ 0) : Real L B big s 126 (WarmMini.Neck22.d126 B) := by
  have lo : (shape big s).down 126 = 62 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d126
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price126 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 126 = ({2,6,14,30,62,126} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,price30 L B big s,price62 L B big s,price126 L B big s,add_assoc]
  · rw [lo]
    exact valid62 L B big s hs

theorem price254 (n : ℕ) :
    fee L B (costs big s 254 n) = (3072+8*B) := by
  have eq : costs big s 254 0 = ⟨3072,8,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 254 n = costs big s 254 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid254 (hs : s ≠ 0) : Real L B big s 254 (WarmMini.Neck22.d254 B) := by
  have lo : (shape big s).down 254 = 126 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d254
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price254 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 254 = ({2,6,14,30,62,126,254} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,price30 L B big s,price62 L B big s,price126 L B big s,price254 L B big s,add_assoc]
  · rw [lo]
    exact valid126 L B big s hs

theorem price510 (n : ℕ) :
    fee L B (costs big s 510 n) = (1024+2*B) := by
  have eq : costs big s 510 0 = ⟨1024,2,0,0⟩ := by
    fin_cases s <;> cases big <;> apply ticketEq <;> decide +kernel
  have same : costs big s 510 n = costs big s 510 0 := by
    unfold costs payAt
    split <;> rfl
  rw [same,eq]
  simp [fee]

theorem valid510 (hs : s ≠ 0) : Real L B big s 510 (WarmMini.Neck22.d510 B) := by
  have lo : (shape big s).down 510 = 254 := by fin_cases s <;> cases big <;> decide +kernel
  unfold Real WarmMini.Neck22.d510
  refine realizeRow (by decide) (by rw [lo];decide) (fun _ => rfl)
    (price510 L B big s) (quoteRow big s _ _ (by decide) ?_) ?_ ?_
  · intro k
    fin_cases s
    · exact (hs rfl).elim
    all_goals rfl
  · intro b k g
    have bands : (shape big s).bands 510 = ({2,6,14,30,62,126,254,510} : Finset ℕ) := by fin_cases s <;> cases big <;> decide +kernel
    rw [bands,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [price2 L B big s,price6 L B big s,price14 L B big s,price30 L B big s,price62 L B big s,price126 L B big s,price254 L B big s,price510 L B big s,add_assoc]
  · rw [lo]
    exact valid254 L B big s hs

def earlyCard := Join.cards (fun _ => 8)
  (fun i => Wide.demand 22 (Ordinary2754.cap 22) 28 i 8 - 22 * (2^(i.val+1)-2))
  (program 22 0).early 521 (earlyOp 22 big) (earlyPass L 22 big) s

theorem exactCard (hs : s ≠ 0) (n : ℕ) (hn : n ≤ 8) :
    earlyCard L big s n B = WarmMini.Neck22.pay B s.val n := by
  have h : Draws.ceiling 8 (pile s) = 510 := by fin_cases s <;> decide +kernel
  have k : Wide.demand 22 (Ordinary2754.cap 22) 28 s 8 - 22 * (2^(s.val+1)-2) =
      (if s.val=1 then 391 else if s.val=2 then 308 else 138) := by
    fin_cases s
    · exact (hs rfl).elim
    all_goals decide +kernel
  unfold earlyCard Join.cards
  dsimp only
  simp_rw [unroll]
  rw [k,←tableEq]
  unfold pile at h
  rw [h]
  exact valid510 L B big s hs 521 _ n (by omega)
#print axioms exactCard
