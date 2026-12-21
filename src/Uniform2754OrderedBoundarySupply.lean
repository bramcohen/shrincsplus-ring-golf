import Uniform2754OrderedSwitchPrefix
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {M : Policies}
    {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Reentry.Uniform2754.HighSource
variable {p : Fin 44} {x : Ticket} {d : ℕ} {H : Ticket → Prop}



variable {h : ℕ}


variable {X : Type} {paths : X → Contacts.Path} {T : Finset X}

theorem siblingSupply (one : T.Nonempty) (hi : s≤32) (past : date+1 ≤ s) (young : s ≤ date+3)
    (sp : Sparse paths blank T (date+1) T.card)
    (hit : ∀ y∈T,(paths y).site (date+1)=Sibling w date) :
    Supplied w s 0 0 paths T (fun b => b=false) (usedRate (2/2048)) := by
  let site := AnyCut.normal (w.site 0) 0 (date+1) (Sibling w date)
  obtain ⟨U,st,r,sp',loc,count⟩ := singleSiteSupply (w:=w) site past hi sp
    (fun y hy => congrArg (AnyCut.normal (w.site 0) 0 (date+1)) (hit y hy))
  have rel : Recent (shiftGoal w) U s 0 (date+1) 1 U.card := by
    refine ⟨past,hi,by decide,sp',fun y hy z hz => (loc y hy).trans (loc z hz).symm,?_⟩
    intro y hy _
    obtain ⟨u,hu⟩ := one
    apply shiftReleased (a:=paths u) (by omega) (siblingReleased (hit u hu))
    rw [hit u hu]
    exact loc y hy
  have rate : releaseRate 0 s (date+1) 1=2/2048 := by
    norm_num [releaseRate,Reentry.Partial.Ordered.units,show s < date+1+12 by omega,
      Reentry.Partial.Ordered.tag]
  rw [←rate]
  refine ⟨⟨_,U,card_pos.mp (by rw [count];positivity),st,r,?_,?_⟩⟩
  · intro y hy
    apply Bool.eq_false_iff.mpr
    intro on
    have delay := rel.returnAge hy ((Reentry.sameCenter _ _ _ 0).mp on)
    change 10 ≤ _ + 0 at delay
    omega
  intro hot _
  refine allowance.recent 0 (date+1) 1 U.card rel (by omega) ?_
  intro l
  unfold usedRate
  split <;> simp [mul_comm]

theorem centeredSupply (hi : s≤32) (sp : Sparse paths blank T s T.card)
    (hit : ∀ y∈T,(paths y).site s=w.site s) :
    Supplied w s 0 0 paths T (fun b => b=true) (fun _ => 1) := by
  obtain ⟨U,st,r,_,base,count⟩ := singleSiteSupply (w:=w) ((shiftGoal w).site s)
    le_rfl hi sp (by
      intro y hy
      rw [hit y hy]
      exact (targetOrigin w (B:=0) (Nat.zero_le s) (by omega)).site.symm)
  refine ⟨⟨_,U,card_pos.mp (by rw [count];positivity),st,r,
    fun y hy => (Reentry.sameCenter _ _ _ 0).mpr (base y hy),?_⟩⟩
  intro hot accept
  refine allowance.liveNow base accept ?_
  rw [count,Nat.cast_pow,Nat.cast_ofNat,one_mul]
#print axioms siblingSupply
#print axioms centeredSupply
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
