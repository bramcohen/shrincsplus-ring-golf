import Uniform2754ChainRepairSleep
import Uniform2754ChainRepairDusk
import Uniform2754ChainRepairMarks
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
variable {q z : ℕ} {i : Fin n} {b : Bucket n} {t : ℕ} {y : DrawRanks n}
    {r : Draw n} {U : Finset (Fin n)} {e : Plan.Key n} {v : Role} {ys : OrderedOffers n}

structure Pairing (B : ℕ) (z : Site) (a w a' w' : Contacts.Path) (u : ℕ) : Prop where
  top : u≤45
  early : arrival a w u
  mirror : arrival a' w' u
  post : ∀ t,u≤t → t<46 → copies a a' z B t
  base : ∀ t,36≤t → t<46 → copies w w' z B t
  depth : B≤36

theorem pairing (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (pay : Timing.chosen k B x b ys i v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0) :
    Pairing B ((Event.path k x).site B) (Event.path k (b i)) (Event.path k x)
      (simulated B (r.2 i) v) (target B r) (B+v.lag) := by
  have u := pay.1.2
  have top := u.1.1
  have a : tracks k ((Event.path k x).site B) B v (b i) := ⟨u.1.2.1,u.2⟩
  have c (s) (h : B≤ s) (g : s+4≤36) (Y)
      (e : Wide.Repair.fits q z k b x s Y)
      (p : Timing.onTime k x b s Y i (B+v.lag)) :
      arrival (Event.path k (b i)) (Event.path k x) (B+v.lag) ∧
      arrival (simulated B (r.2 i) v) (target B r) (B+v.lag) := by
    rw [Timing.onTime] at p
    split at p
    · have := p.2.1
      exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
    obtain ⟨t,m,o⟩ := p
    have orig := tagHit e m
    have mapped := tagSimulation (r:=r) h g u orig o.le ca ta
    rw [o]
    exact ⟨arrival.ofHit g orig,arrival.ofHit g mapped⟩
  have h := pay.1.1
  have pair : arrival (Event.path k (b i)) (Event.path k x) (B+v.lag) ∧
      arrival (simulated B (r.2 i) v) (target B r) (B+v.lag) := by
    rw [Timing.whenPaid] at h
    split at h
    · rename_i e
      have t := fit.2
      rw [if_pos e.1] at t
      exact c 28 e.1.le (by decide) ys.1 t h
    split at h
    · exact c 32 (by omega) (by decide) ys.2 fit.1 h
    have g := normalized (a':=simulated B (r.2 i) v) h.2
      (by omega : B≤36) top (siteSame a ca le_rfl (top.trans (by decide)))
    rw [←(followsTarget (r:=r) k ta (by omega : B≤36) (by decide)).1] at g
    exact ⟨Or.inr (Or.inl (illuminated h.2)),Or.inr (Or.inl g)⟩
  exact ⟨top,pair.1,pair.2,fun _ g t => followsRole a ca g t,
    fun _ g p => followsTarget (r:=r) k ta (by omega) p,by omega⟩

namespace Pairing
variable {a' w' : Contacts.Path} {u : ℕ} {z : Site}
theorem eventEq (p : Pairing B z a w a' w' u) (lo : 36≤t) (hi : t<46) :
    Reentry.event a' w' t=Reentry.event a w t := by
  rcases le_or_gt u t with h|h
  · exact copies.event (p.depth.trans lo) (p.post _ h hi) (p.base _ lo hi)
  exact (p.mirror.quiet lo h).trans (p.early.quiet lo h).symm

open PhysicalRanks
theorem guardEq (p : Pairing B z a w a' w' u) (x y : GuardWord) (i : Fin 4) :
    Masks.supplies (endAt a' x) (endAt w' y) i ↔ Masks.supplies (endAt a x) (endAt w y) i :=
  endMatch (p.depth.trans (by decide)) (p.post _ p.top (by decide))
    (p.base _ (by decide) (by decide)) (p.base _ (by decide) (by decide))
    (p.eventEq (by decide) (by decide)) x y i

theorem marker {j : ℕ} {x : ℤ} (p : Pairing B z a w a' w' u) (lo : 36≤t)
    (hi : t+1+j≤45) (m : markAt a w t j x) (g : x<size j) :
    markAt a' w' t j x := by
  have d := p.early.outer lo hi m g
  have e := (p.post _ d (Nat.lt_succ_of_le hi)).1
  exact ⟨m.1,m.2.1,((p.base _ lo (by omega)).siteRelative (p.depth.trans lo) e _).mpr m.2.2⟩
#print axioms marker
#print axioms guardEq
end Pairing
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

