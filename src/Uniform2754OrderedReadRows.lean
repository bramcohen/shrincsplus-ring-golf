import Uniform2754OrderedSeenRows
import Uniform2754OrderedOfferFirst
import Uniform2754ChainRepairPhysicalDraw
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}


namespace Offers

variable {i : Fin n} {D : Finset Seed} {C : Account} {P : ℚ}
    {y : List (Record (Fin n))}


variable {a a' w' : Contacts.Path} {Y : ℕ → Run}

theorem observe {a : Fin n → Contacts.Path}
    (dates : calendar s bs) (h : guided g q f a w R X z M bs us)
    (physical : ∀ d∈bs, Models (a i) w d (Y d))
    (mask : ∀ d∈bs, m d = Wide.Repair.missing a w R d) :
    seenRows (a i) w g i m Y bs us := by
  induction bs generalizing s us with
  | nil =>
    cases us <;> simp [guided,seenRows] at h ⊢
  | cons b bs ih =>
    cases us with
    | nil => simp [guided] at h
    | cons u us =>
      obtain ⟨rfl,small,rest⟩ := dates
      rw [guided] at h
      rw [seenRows,mask b List.mem_cons_self]
      exact ⟨physical b List.mem_cons_self,labels small h.1 i,
        ih rest h.2 (fun d hd => physical d (List.mem_cons_of_mem _ hd))
          (fun d hd => mask d (List.mem_cons_of_mem _ hd))⟩

theorem seenRows.mirror (dates : calendar s bs) (rows : seenRows a w g i m Y bs us)
    (sx : same44 a a') (sw : same44 w w') : seenRows a' w' g i m Y bs us := by
  induction bs generalizing s us with
  | nil => cases us <;> simp [seenRows] at rows ⊢
  | cons b bs ih =>
    cases us with
    | nil => simp [seenRows] at rows
    | cons u us =>
      obtain ⟨rfl,small,rest⟩ := dates
      rw [seenRows] at rows ⊢
      exact ⟨(same44.models (by omega : b ≤ 40) sx sw).mp rows.1,
        fun a ha => ⟨(rows.2.1 a ha).1,(mirrorVisit a sx sw).mp (rows.2.1 a ha).2⟩,
        ih rest rows.2.2⟩
#print axioms observe
#print axioms seenRows.mirror
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
