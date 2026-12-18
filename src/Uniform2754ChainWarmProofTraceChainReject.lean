import Uniform2754ChainWarmProofTraceChainGross
import Uniform2754ChainWarmProofTraceChainLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Intake (Occupancy Bank)
set_option maxHeartbeats 2000000

def gateAt (W : ℕ → Occupancy) (q : ℕ) :=
  Machine.gate q (Limit.limit (choose W))

def reject (W : Occupancy) (R : Bank) : Occupancy := fun k i g c F G C =>
  if k+i ≤ 9 ∧ (i < F ∨ W k i g c F G C = 0) then
    WarmCore.Intake.read R k i g c F G C
  else 0

theorem relaxIssue (q : ℕ) (e : Emission) (he : e ∈ emitted (keys q 9)) :
    relaxed (issue e) q ∧ (issue e).base.lit+(issue e).base.one ≤ 9 := by
  rcases e with ⟨⟨l,n,t,i,g,F,G⟩,z,j⟩
  obtain ⟨hb,hp⟩ := mem_sigma.mp he
  have hj := mem_range.mp (mem_product.mp hp).2
  obtain ⟨a,b,c,d,f⟩ := (keyMem q 9 _).mp hb
  simp only [bucket,Key.mk.injEq] at a
  simp only [issue,Key.next,relaxed,Counts.size]
  dsimp only at hj b c d f
  cases z <;> simp <;> omega

theorem lostBound (q p : ℕ) (R : Bank) (W : ℕ → Occupancy) (hp : p<6) (k : ℕ) :
    lost (gateAt W q) p (emitted (keys q 9)) issue (readRate (values R)) k ≤
      gross (reject (W (6-p)) R) q k := by
  let I := (emitted (keys q 9)).filter (fun e => ¬gateAt W q p (issue e))
  let S : Machine.State := ⟨I.image issue,priceOf R,fun _ => 0⟩
  have exactRead (e : Emission) (he : e ∈ I) :
      priceOf R (issue e) = readRate (values R) e := by
    have er := refund (B:=keys q 9) (fun b h => ((keyMem _ _ b).mp h).same)
      e (mem_filter.mp he).1
    conv => rhs;rw [←er]
    exact readEq (values R) _ _ _ _ _ _ _
  have hi : Set.InjOn issue I := by
    intro x hx y hy e
    have eq (a : Emission) (ha : a ∈ I) :=
      refund (B:=keys q 9) (fun b h => ((keyMem _ _ b).mp h).same) a (mem_filter.mp ha).1
    exact (eq x hx).symm.trans ((congrArg lookupEmission e).trans (eq y hy))
  have amount : lost (gateAt W q) p (emitted (keys q 9)) issue (readRate (values R)) k =
      Limit.totals S.retained S.fineWeight k := by
    change _ = ∑ s ∈ (I.image issue).filter (fun s => s.base.lit=k),priceOf R s
    rw [sum_filter,sum_image hi]
    unfold lost
    rw [←filter_filter,sum_filter]
    exact sum_congr rfl fun e he => by rw [exactRead e he]
  rw [amount]
  apply grossBound
  · intro s hs
    obtain ⟨e,h,rfl⟩ := mem_image.mp hs
    exact (relaxIssue q e (mem_filter.mp h).1).1
  intro s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  obtain ⟨hm,hn⟩ := mem_filter.mp h
  obtain ⟨hr,hc⟩ := relaxIssue q e hm
  have hd : (issue e).base.one<(issue e).one ∨ weight (W (6-p)) (issue e) = 0 := by
    by_contra! bad
    have sound : Sound (issue e) q := ⟨hr.1,bad.1,hr.2⟩
    have pos := Nat.pos_of_ne_zero bad.2
    exact hn (by simp [gateAt,Machine.gate,sound,Limit.limit,hp,Limit.constrain,hc,choose,pos])
  unfold weight at hd
  unfold weight reject
  rw [if_pos ⟨hc,hd⟩]
  exact le_rfl

#print axioms lostBound
