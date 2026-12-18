import Uniform2754ChainRepairGapTrailLedger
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


namespace Forest.Walk
variable {i : Fin 63} {j : ℕ}

theorem toMenu (hj : j<26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    {M : ℕ → ℚ} {q : ℚ} {l m : ℕ} {v : ℕ → ℕ} {u D o R : ℚ} {Z : Scale} {W : ℕ → ℚ}
    (cert : Plan.Projected n B v) (cut : j+12 ≤ B)
    (route : Route n (j+1) m u) (start : j+1 ≤ m) (stop : m ≤ B)
    (hd : 1 ≤ D) (ho : 0 ≤ o) (hr : 0 ≤ R) (zero : ∀ h,Z.V h 0=0)
    (roll : ∀ h ≤ n,M h ≤ R*o^h)
    (rows : ∀ h ≤ n,h≠1 → ∃ (P : ℤ → ℚ) (x : ℚ),
      let F := emptyRoster n k hj w hw
      0 ≤ x ∧ 0 < x^h ∧ 0 ≤ base F D o x (Grouped.read Z h) ∧
      Daily F D o x (Grouped.read Z h) P ∧
      R*(∑ y∈starts i,P y)/x^h ≤ W h)
    (bill : Grouped.linear (Coins.Integers.census v) (j+12) B m u n W ≤
      D^(need n (j+12) w.depth w.width)*q) :
    Menu n k hj w hw l M q := by
  refine .inr ⟨B,m,v,u,D,o,R,Z,W,cert,cut,route,start,stop,hd,ho,hr,zero,roll,?_,bill⟩
  intro h t s
  obtain ⟨P,x,hx,nz,nb,e,r⟩ := rows h t s
  exact ticket _ P nb e hr h hx nz r
#print axioms toMenu
end Forest.Walk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

