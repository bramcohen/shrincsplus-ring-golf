import Uniform2754ChainRepairPhysicalNear
import Uniform2754ChainThreeLaunch

/-!
New module (no old counterpart). Item (5), path part: the path lemmas behind `Named.Quiet`
(`docs/reduction/ThreeQuiet2752.md`, "Far and middle" and "Encoded near"). These are cost
accounting lemmas for the revised credit chain. They hold for single paths and use no rank
condition.

* `absentAt`: a kept visit `u` (`u.holds a w`) leaves `near a w e` false for every `e` with
  `u.date < e ≤ u.date + 5`. The proof uses `Visit.stamp` and `Flex.delay`. A Used in the word
  gives a later site at a date at most `e+3`. A now visit at block `e` gives a stamped marker
  whose later site is at most `e+4`. Both are below `u.date+10`. `absentVisit` is the case
  `e = u.block+4`.
* `absentReleased`: `Released a w t 1` with `t ≤ e` and `e+4 ≤ t+8` leaves `near a w e` false.
  A Used gives a Demand within seven of release (`ageNarrow`). A now visit gives a marker at
  distance at most eight (`Partial.limits`, release radius one, needs ten).
* `Grant.landQuiet`: the far and middle words. For `j ≤ 27` and a landing
  `inGroup a w j 8 g (width g)` with `g ≤ 7`, `near a w` is false at `alignedStart j`, and also
  at `alignedStart j + 4` when `remaining j = 0`. The visit has block `j − j%4`, slot `j%4`,
  grade `g` and date `j`.
* `Grant.releasedQuiet`: the encoded near word. `Released a w (j+1) 1` gives the same two
  conclusions.

Hypotheses: only the landing (`inGroup`) and the release (`Released`) premises, which the
project side has to supply for the shifted paths of each trial. Both are satisfiable (a path
that follows the far marker of the frame at `j`).
-/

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
set_option Elab.async false
variable {a w : Contacts.Path}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid

/-- **absentAt**: a kept visit leaves `near` false on the five dates after it. -/
theorem absentAt {u : Visit} (m : u.holds a w) {e : ℕ} (lo : u.date < e) (hi : e ≤ u.date+5) :
    ¬near a w e := by
  obtain ⟨j,sm,_,y,sz,mk⟩ := Visit.stamp m
  rintro (⟨t,l,h,us⟩|⟨v,eb,z,r⟩)
  · have d : laterSite a w u.date t := Or.inl ⟨by omega,usedAlias _ _ us⟩
    have := (delay mk sz sm d).1
    omega
  obtain ⟨j',sm',eq',y',sz',mk'⟩ := Visit.stamp r
  have ord : u.date < v.date := by unfold Visit.date at *; omega
  have d : laterSite a w u.date (v.date+1+j') := Or.inr (Or.inl ⟨v.date,j',y',ord,rfl,sz',mk'⟩)
  have := (delay mk sz sm d).1
  have := v.slot.isLt
  unfold Visit.date at *
  unfold Visit.now at z
  omega

/-- **absentReleased**: a release of radius one leaves `near` false on the words that end
within eight of it. -/
theorem absentReleased {t e : ℕ} (rel : Released a w t 1) (lo : t ≤ e) (hi : e+4 ≤ t+8) :
    ¬near a w e := by
  rintro (⟨d,l,h,us⟩|⟨v,eb,z,r⟩)
  · have u : Reentry.Demand a w d := Or.inl us
    rw [show d=t+(d-t) by omega] at u
    have := (ageNarrow rel (by norm_num) u).1
    omega
  obtain ⟨j,sm,eq,y,b,mark⟩ := Visit.stamp r
  have p := (Reentry.Partial.limits (i:=v.date) (j:=j) (x:=y) (rev:= !w.dir v.date)
    (by unfold Visit.date;omega) rel mark).2.2 le_rfl
  have := v.slot.isLt
  unfold Visit.date at p
  unfold Visit.now at z
  omega

#print axioms absentAt
#print axioms absentReleased
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option Elab.async false
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
variable {a w : Contacts.Path} {j : Fin 44}

theorem alignedEq (hj : j.val ≤ 27) : alignedStart j = j.val - j.val%4 + 4 := by
  have := alignedBounds hj
  unfold alignedStart remaining
  omega

/-- **landQuiet**: the far and middle words are quiet at the aligned start, and four later when
`remaining j = 0`. -/
theorem landQuiet (hj : j.val ≤ 27) {g : ℕ} (hg : g ≤ 7)
    (land : inGroup a w j.val 8 g (Flex.Wide.Repair.width g)) :
    ¬Coins.Account.near a w (alignedStart j) ∧
      (remaining j = 0 → ¬Coins.Account.near a w (alignedStart j + 4)) := by
  let u : Visit :=
    ⟨j.val - j.val%4,⟨j.val%4,Nat.mod_lt _ (by norm_num)⟩,g,hg,by omega⟩
  have hd : u.date = j.val := by
    change j.val - j.val%4 + j.val%4 = j.val
    omega
  have m : u.holds a w := by
    left
    change inGroup a w (j.val - j.val%4 + j.val%4) 8 g (Flex.Wide.Repair.width g)
    rw [show j.val - j.val%4 + j.val%4 = j.val by omega]
    exact land
  rw [alignedEq hj]
  refine ⟨Coins.Account.absentAt m (by omega) (by omega),fun r => ?_⟩
  unfold remaining at r
  exact Coins.Account.absentAt m (by omega) (by omega)

/-- **releasedQuiet**: the encoded near word is quiet at the aligned start, and four later when
`remaining j = 0`. -/
theorem releasedQuiet (hj : j.val ≤ 27) (rel : Released a w (j.val+1) 1) :
    ¬Coins.Account.near a w (alignedStart j) ∧
      (remaining j = 0 → ¬Coins.Account.near a w (alignedStart j + 4)) := by
  rw [alignedEq hj]
  refine ⟨Coins.Account.absentReleased rel (by omega) (by omega),fun r => ?_⟩
  unfold remaining at r
  exact Coins.Account.absentReleased rel (by omega) (by omega)

#print axioms alignedEq
#print axioms landQuiet
#print axioms releasedQuiet
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
