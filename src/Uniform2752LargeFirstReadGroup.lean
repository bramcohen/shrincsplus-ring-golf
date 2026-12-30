import Uniform2752RetainedPrefixGroupRank
import Uniform2752LargeFirstReadDirect

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
namespace Reads
variable (b : p.Reads k t r S c x I P N) (D : Finset I) (h : b.Valid D)

variable [DecidableEq P] [DecidableEq N] {n : ℕ} (e : Fin n ≃ Visits t c P N)

def fromEntry (z : Fin 11) (i : Fin (t.state z.castSucc).1.val) : Visits t c P N :=
  .inr (.inl (.inl ⟨z,i⟩))

def fromExtra (z : Fin 11) (i : Fin ((t.arrivals z).val - must (compulsory c z))) :
    Visits t c P N := .inr (.inl (.inr (.inl ⟨z,i⟩)))

variable (z : Fin 11)

local notation "enterAt" => (fromEntry (t := t) (c := c) (P := P) (N := N) z)
local notation "extraAt" => (fromExtra (t := t) (c := c) (P := P) (N := N) z)

theorem enter_inj : Function.Injective enterAt := by
  intro i j eq
  simpa [fromEntry] using eq

theorem extra_inj : Function.Injective extraAt := by
  intro i j eq
  simpa [fromExtra] using eq

def groupAt (t : Timeline) (c : Change) (P N : Type) [DecidableEq P] [DecidableEq N]
    (z : Fin 11) : Finset (Visits t c P N) :=
  univ.image (fromEntry (t := t) z) ∪ univ.image (fromExtra (t := t) (c := c) z)

theorem group_source (a : Visits t c P N) (ha : a ∈ groupAt t c P N z) :
    ∃ r : Runs t c, a = .inr (.inl r) ∧ runBlock t c r = z := by
  rcases mem_union.mp ha with left|right
  · obtain ⟨i,_,rfl⟩ := mem_image.mp left
    exact ⟨.inl ⟨z,i⟩,rfl,rfl⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp right
  exact ⟨.inr (.inl ⟨z,i⟩),rfl,rfl⟩

include h in
theorem block_deduction (a : Fin ((t.arrivals z).val - must (compulsory c z))) :
    Deduction b.pick e D (extraAt a)
      (beforeSet (number e) (groupAt t c P N z) (extraAt a)) := by
  apply group_rank
  · exact mem_union_right _ (mem_image_of_mem extraAt (mem_univ a))
  intro i hi l hl m hm eq
  obtain ⟨u,rfl,hu⟩ := group_source z l hl
  obtain ⟨v,rfl,hv⟩ := group_source z m hm
  have same := p.run_distinct k t r S c (b.labels i) x (b.naming i) b.fallback (b.tape i)
    (h.active i hi) u v (hu.trans hv.symm) eq
  rw [same]

#print axioms block_deduction
end Reads
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
