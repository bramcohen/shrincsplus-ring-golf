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

open WarmCore.Intake (Occupancy)
open WarmCore.Token (accumulate)
open RootRates (node numeratorAt Outcome routed possibilities)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 65536

def erased (q u : ℕ) (W : Occupancy) (k : ℕ) :=
  accumulate (fun l => accumulate (fun F =>
    if k ≤ l ∧ (l-k < F ∨ W k (l-k) 0 0 F 0 0 = 0) then
      WarmCore.Token.comb q l * (u-1)^(q-l) * digit l k F
    else 0) 2) (q+1)

def firstFallback (q u : ℕ) (W : Occupancy) (k : ℕ) :=
  up (erased q u W k) (u^q*2^500) (2^192)

theorem discarded (W : ℕ → Occupancy) (q l k : ℕ) (z : Bool) (hl : l≤q) (hk : k≤l)
    (bad : ¬routed (Machine.gate q (Limit.limit (choose W))) 6 (node (l,z,k))) :
    l-k < z.toNat ∨ W 0 k (l-k) 0 0 z.toNat 0 0 = 0 := by
  by_contra! fail
  have sound : Sound (node (l,z,k)) q := by
    cases z <;> simp [Sound,node,rootKey,initialMark,Key.next,Counts.size] at fail ⊢ <;> omega
  have hm : Sound (initialMark l) q := by simp [Sound,initialMark,Counts.size,hl]
  have el : (parent (node (l,z,k))).live=l := congrArg Prod.fst (RootRates.before l k z hk)
  have pos : 0 < weight (W 0) (node (l,z,k)) := by
    cases z <;> simp [weight,node,rootKey,initialMark,Key.next] at fail ⊢ <;> omega
  apply bad
  simp [routed,el,Machine.gate,sound,hm,Limit.limit,choose,pos]

theorem initialLoss (W : ℕ → Occupancy) (q u k : ℕ) :
    (Fast.initial u q (2^192) (Machine.gate q (Limit.limit (choose W)))).fallbackWeight k ≤
      firstFallback q u (W 0) k := by
  unfold Fast.initial firstFallback
  apply up_le
  let K := Machine.gate q (Limit.limit (choose W))
  let I := (possibilities q).filter (fun e => ¬routed K 6 (node e) ∧ (node e).base.lit=k)
  have data (x : Outcome) (hx : x ∈ I) :
      x.1≤q ∧ x.2.2≤x.1 ∧ x.2.2=k ∧ ¬routed K 6 (node x) := by
    obtain ⟨hm,hn,hk⟩ := mem_filter.mp hx
    obtain ⟨⟨l,z,j⟩,h,rfl⟩ := mem_image.mp hm
    simp only [mem_sigma,mem_filter,mem_range,mem_product] at h
    exact ⟨by dsimp;omega,by dsimp;omega,hk,hn⟩
  unfold lost erased
  apply splitColumn (fun x => x.1) (fun x hx => Nat.lt_succ_of_le (data x hx).1)
  intro l hl J j e
  apply splitColumn (fun x => x.2.1.toNat) (fun x _ => by cases x.2.1 <;> decide)
  intro F hF B b f
  have he (x : Outcome) (hx : x ∈ B) : x=(l,decide (F=1),k) := by
    rw [←e x (b hx),←f x hx,←(data x (j (b hx))).2.2.1]
    rcases x with ⟨m,z,t⟩
    cases z <;> rfl
  apply oneColumn _ he
  intro x hx
  have r := data x (j (b hx))
  rw [he x hx] at r ⊢
  have eq : (decide (F=1)).toNat=F := by interval_cases F <;> rfl
  have d := discarded W q l k (decide (F=1)) r.1 r.2.1 r.2.2.2
  rw [eq] at d
  rw [if_pos ⟨r.2.1,d⟩,Fallback.combEq,Fallback.chooseEq]
  exact le_rfl

#print axioms initialLoss
