import Uniform2754ChainRepairRerank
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


namespace Coins
open PhysicalRanks Paired
structure Switched (a w : Contacts.Path) (x : Aux) : Prop where
  agree : same44 a w
  hi : a.dir 44=x.1
  lo : a.dir 45=x.2.1

theorem switchedSeed (x : Seed) (b : Aux) : Switched (play (rotate x (fstBits b))) (play x) b :=
  ⟨sameSeed _ _,rfl,rfl⟩

theorem switchedGoal (t : Tape) (b : Aux) (h : B≤44) :
    Switched (goal B (swapEnds t (fstBits b))) (goal B t) b :=
  ⟨sameGoal _ _ h,rfl,rfl⟩

variable {y z : Contacts.Path} {b c : Aux} {i : ℕ}

theorem Switched.done (h : Switched a w b) (j : i≤45) :
    a.site i=(completePath w b).site i := by
  by_cases l : i≤44
  · rw [unchangedSite _ _ l,h.agree.1 _ l]
  rw [show i=44+1 by omega,a.follows,(completePath w b).follows,h.hi,h.agree.1 _ le_rfl,
    unchangedSite _ _ (by decide : 44≤44)]
  rfl

theorem Switched.stamp {t : ℕ} {d : ℤ} (h : Switched a w b) (k : Switched y z c)
    (j : i<44) (l : i+1+t≤45) (m : markAt a y i t d) :
    markAt (completePath w b) (completePath z c) i t d := by
  rw [markAt,extFrame _ _ j,←k.agree.frame j]
  exact ⟨m.1,m.2.1,by
    change (Reentry.Partial.frame y i).atSite t ((completePath w b).site (i+1+t)) _
    rw [←h.done l];exact m.2.2⟩

theorem Switched.at44 (h : Switched a w b) (u : AnyCut.Rank) :
    endAt a (column (setTag u b.2.2))=realize (w.site 44) b := by
  have e : column (setTag u b.2.2)=PhysicalRanks.word b.2.2.1 :=
    congrArg (fun x : PhysicalRanks.Rank => PhysicalRanks.word x.1) (tagNew u _)
  rw [endAt,e,h.hi,h.lo,h.agree.1 _ le_rfl];rfl
#print axioms Switched.stamp
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

