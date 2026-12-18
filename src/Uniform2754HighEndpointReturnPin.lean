import Uniform2754HighSourceExposure
/-! Return pin: once a ticket's site at level t₁ is fixed, its site at a later level t₂
is pinned with probability at most 2^-min(11, t₂-t₁). For a class-8 return with head
at relative level h ≤ 9 and the returning mark at level 10, t₂-t₁ = 10-h, so the
second mark of a returning key costs a factor 2^-(10-h) on top of the head's rate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

theorem returnPin (k : Fin 3) {r t₁ t₂ : ℕ} {H : Ticket → Prop} (h : Exposed k r H)
    (hr : r ≤ t₁) (u : t₁ ≤ t₂) (v : t₂ ≤ 46) (s₁ s₂ : Site) :
    probability (fun x => (H x ∧ (Event.path k x).site t₁ = s₁) ∧
        (Event.path k x).site t₂ = s₂) ≤
      probability (fun x => H x ∧ (Event.path k x).site t₁ = s₁) *
        (1/2^(min 11 (t₂-t₁))) :=
  pointAfter ((h.later hr).both (exposedSite k (u.trans v) s₁)) u v s₂
#print axioms returnPin
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
