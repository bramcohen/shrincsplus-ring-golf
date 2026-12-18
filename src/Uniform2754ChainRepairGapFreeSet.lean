import Uniform2754ChainRepairGapFreeRelease
import Uniform2754ChainRepairGapFreeTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

def laterSet (f : FrameOf) (R : ℕ) (S : Finset Spot) (x : Ticket) (z : Bucket n) :=
  d.target x ∧ history (markedHistory d.A xs k r j) z ∧
    licensed f (Event.tapes k z) (j+12+d.w.depth) R S ∧ Event.regular k z x

theorem laterSetBound (f : FrameOf) {R h : ℕ} {S : Finset Spot}
    (sub : S⊆slotsHere R h) (len : 0 < h) (last : j+12+d.w.depth+h-1 ≤ 40)
    (lo : 29 ≤ n) (hi : n ≤ 73) (q : loose 10 d.Q) (g : ∀ i,loose 10 (d.A i))
    {C : ℕ → ℚ} (rate : landingCeiling (Coins.Forty.on40 n k) C) {p : ℚ}
    (nn : 0 ≤ p) (cap : FreeBook.continuation n (j+1) (j+12+d.w.depth+h-1) C ≤ p) :
    avg (fun x => probability (d.laterSet f R S x)) ≤
      d.prior * (∏ a,d.uplift a) * SheetMass.freshCount n S.card * p := by
  let Y (a : ↥S ↪ Fin n) := FreeBook.request (d.expired f a sub len last)
  have step (x : Ticket) : probability (d.laterSet f R S x) ≤ ∑ a, probability (Y a x) := by
    refine bucketUnion _ univ (fun a => Y a x) _ ?_ fun a _ => le_rfl
    rintro z ⟨t,hb,w,reg⟩
    obtain ⟨a,r⟩ := serve hb w
    exact ⟨a,mem_univ _,t,r,reg⟩
  refine (avgMono step).trans ?_
  rw [averageSum]
  let H := markedHistory d.A xs k r j
  let T := j+12+d.w.depth
  let u := (∏ a,d.uplift a)*(1/2048:ℚ)^S.card
  refine le_trans (sum_le_sum (g:=fun _ => d.prior*u*p) ?_) ?_
  · intro a _
    have e := FreeBook.total (d.expired f a sub len last) (freeTarget k r j q)
      (freeHeld (schedule a) (freeMarked xs k r j g)) rate (by have := d.early;omega) lo hi
    refine e.trans ((mul_le_mul_of_nonneg_left cap (mul_nonneg (probNN _) (probNN _))).trans
      (mul_le_mul_of_nonneg_right ?_ nn))
    · rw [prior,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (probNN _)
      refine (SheetMass.charges f k T R H d.extraRate a (fun a z hz => d.extraTest f R a z
        ?_)).trans (mul_le_mul_of_nonneg_left (d.extraBound S a) (probNN _))
      have := ((slotsMem _).mp (sub hz)).1
      omega
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,
    Fintype.card_coe,SheetMass.freshCount]
  unfold u
  exact le_of_eq (by ring)
#print axioms laterSetBound
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

