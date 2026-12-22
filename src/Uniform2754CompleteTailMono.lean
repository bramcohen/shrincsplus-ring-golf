import Uniform2754CompleteTailFiber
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
namespace Coins.Density
variable {s n : ℕ}
variable {d : ℕ} {S : Finset Seed}

theorem pastBits {x y : Seed} (hs : s ≤ 46) (eq : history hs x = history hs y)
    {i : ℕ} (hi : i < s) : bitAt x.2 i = bitAt y.2 i := by
  have e := congrFun eq ⟨s-1-i,by omega⟩
  simp only [history,show 46-s+(s-1-i) = 45-i by omega] at e
  exact e

theorem pastSite {x y : Seed} (hs : s ≤ 46) (eq : history hs x = history hs y)
    (pos : (play x).site s = (play y).site s) (hd : d ≤ s) :
    (play x).site d = (play y).site d := by
  induction hd using Nat.decreasingInduction with
  | self => exact pos
  | of_succ i hi ih =>
    change step ((play x).site i) (bitAt x.2 i) = step ((play y).site i) (bitAt y.2 i) at ih
    rw [pastBits hs eq hi] at ih
    exact moveInjective _ ih

theorem TailClosed.mono (hs : s ≤ 46) (hd : d ≤ s)
    (closed : TailClosed (hd.trans hs) S) : TailClosed hs S := by
  intro x hx v
  let y := restore ((key s x).1,v) (history hs x)
  have eq : history hs y = history hs x := historyRestore hs _ _
  have pos : (play y).site s = (play x).site s :=
    (Prod.mk.inj (show ((key s y).1,(key s y).2) = ((key s x).1,v) from keyRestore _ _)).1
  have site : (key d y).1 = (key d x).1 := pastSite hs eq pos hd
  have hist : history (hd.trans hs) y = history (hd.trans hs) x := by
    funext i
    have e := congrFun eq ⟨s-d+i.val,by omega⟩
    simp only [history,show 46-s+(s-d+i.val) = 46-d+i.val by omega] at e
    exact e
  change y ∈ S
  have done := closed x hx (key d y).2
  rw [← site,← hist,Prod.mk.eta,restoreKey] at done
  exact done

#print axioms TailClosed.mono
end Coins.Density
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
