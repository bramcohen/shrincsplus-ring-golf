import Uniform2754ChainRepairEarly
import Uniform2754ChainRepairPulse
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
variable {q z : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}
    {v : Role} {r : Draw n} {u : ℕ}

theorem activeStart (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (h : Timing.whenPaid k B x b ys i u) (block : (s=28 ∧ B=28) ∨ s=32)
    (m : i∈Wide.Repair.direct k b x s) :
    u≤ s ∨ startsAt (Event.path k (b i)) (Event.path k x) s u := by
  rw [Timing.whenPaid] at h
  split at h
  · rw [Timing.onTime] at h
    split at h
    · rcases block with p|p
      · exact Or.inr (p.1.symm ▸ h)
      exact Or.inl (by have := h.2.1;omega)
    rename_i earlier frontier
    obtain ⟨t,a,v⟩ := h
    have marker : i∈marksOf ys.1 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,a,rfl⟩)
    rcases block with ⟨rfl,rfl⟩|rfl
    · exact (frontier m).elim
    have prior : B=28 := earlier.1
    subst B
    exact (Plan.sleeping fit marker m).elim
  rename_i prior
  have e : s=32 := block.resolve_left (fun a => prior ⟨a.2,
    mem_union.mpr (Or.inl (a.1 ▸ m))⟩)
  subst s
  rw [if_pos (show i∈paidHere k x b 32 ys.2 from mem_union.mpr (Or.inl m)),Timing.onTime,if_pos m] at h
  exact Or.inr h

theorem events (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (h : Timing.chosen k B x b ys i v) (block : (s=28 ∧ B=28) ∨ s=32)
    (m : i∈Wide.Repair.direct k b x s)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (t : ℕ) (lo : s ≤ t) (hi : t< s+4) :
    Reentry.event (simulated B (r.2 i) v) (target B r) t =
      Reentry.event (Event.path k (b i)) (Event.path k x) t := by
  have y : tracks k ((Event.path k x).site B) B v (b i) := ⟨h.1.2.1.2.1,h.1.2.2⟩
  have st : B≤ s := by omega
  have sh : s+4 ≤ 36 := by omega
  by_cases a : B+v.lag≤t
  · exact copies.event (by omega) (followsRole y ca a (by omega))
      (followsTarget (r:=r) k ta (by omega) (by omega))
  have f := (activeStart l fit h.1.1 block m).resolve_left (by omega)
  have j := f.2.1
  have g := normalized (a':=simulated B (r.2 i) v) (Timing.firstLit f sh)
    st (by omega) (siteSame y ca le_rfl (by omega))
  rw [←(followsTarget (r:=r) k ta st (by omega)).1] at g
  exact (noPrior g sh lo (by omega) j).trans (f.2.2.2 _ lo (by omega)).symm
#print axioms events
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

