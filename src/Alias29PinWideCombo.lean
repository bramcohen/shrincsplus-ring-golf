import Alias29PinWideOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
 {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
abbrev Bids (H : Type) := (H → Option Ticket) × (H → Option Ticket)
theorem quietNext {a : Path} {t : Ticket} {b : Run} (m : Models a w 32 b)
  (h : t.keeps 28 a w) : b=.dark := by
 obtain ⟨x,l,u,e⟩ := inGroup.hit h
 have sz := size_pos t.j
 have k : markAt a w (28+t.d.val) t.j x := ⟨l,by omega,e⟩
 have sm := t.small
 by_contra d
 obtain ⟨_,lo,hi⟩ := Run.span m.1 d
 exact Run.definite m.1 le_rfl lo (((m.2 _ (lo.trans_le hi)).symm).trans
  (afterSilent k (by omega) (by omega) (by omega : 28+t.d.val < 32+b.first) (by omega)))
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
