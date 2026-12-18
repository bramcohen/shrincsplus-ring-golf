import Uniform2754ChainRepairCredit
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
namespace Credit
variable {S : Finset Seed} {r : Run} {c : Credit}
def recent : Credit → Prop
  | gone d _ => 28≤d
  | pin s _ _ => s=28
  | _ => True

theorem departedEmpty {d : ℕ} {M : ℚ} (low : 28≤d) (h : holds w 32 S (gone d M))
    (l : r≠.dark) (v : r.valid) (m : ∀ x∈S,Models (play x) w 32 r)
    (k : (r.atSlot 0).central=false) : S=∅ := by
  have b := h.1
  have a := Run.span v l
  have e : r.toll=1 := incomingRuns l (by rw [k];decide)
  refine eq_empty_of_forall_notMem fun x j => ?_
  have z : Reentry.Demand (play x) w (32+r.first) := Or.inl (Reentry.contact (m x j) e).1
  rw [show 32+r.first=d+(32+r.first-d) by omega] at z
  have := (ageNarrow (h.2.away _ j) le_rfl z).1
  omega

theorem markedEmpty {t : Wide.Ticket} {M : ℚ} (h : holds w 32 S (pin 28 t M))
    (l : r≠.dark) (v : r.valid) (m : ∀ x∈S,Models (play x) w 32 r) : S=∅ := by
  have a := Run.span v l
  refine eq_empty_of_forall_notMem fun x j => ?_
  have z := h.2.2.1.sleep (by omega) (by omega) (Subset.refl _) j
  have u := (m x j).2 r.first (by omega)
  rw [z.2 _ (by omega)] at u
  exact Run.definite v le_rfl a.2.1 u.symm

theorem heldLater (h : holds w 32 S c) (k : c.hot=false) : holds w 36 S c := by
  cases c with
  | fresh => trivial
  | center => contradiction
  | gone _ _ => exact ⟨h.1.trans (by decide),h.2⟩
  | pin _ _ _ => exact ⟨h.1,h.2.1.trans (by decide),h.2.2⟩
#print axioms departedEmpty
#print axioms markedEmpty
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

