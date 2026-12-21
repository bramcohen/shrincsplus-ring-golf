import Uniform2754OrderedDormant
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

open Reentry.Partial.Ordered
open _root_.Uniform2754.OrderedAssign
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {D : Finset Seed} {P : ℚ} {r : Run} {visit : Visit} {i j δ L : ℕ} {ξ : ℤ}


variable {cut d : ℕ}

variable {fee : ℕ → ℚ} {l : Lane} {k' : Fin n} {y : List (Record (Fin n))}
    {vs : List Visit} {a' : Seed}

theorem Dormant.noEarly (o : Dormant w D i cut fee)
    (lo : i+1 ≤ s) (lag : s ≤ i+1+3)
    (mem : a'∈D) (time : visit.block=s) (avoid : visit.date≠cut)
    (real : visit.holds (play a') w) : ¬visit.now := by
  have first : i+1 ≤ visit.date := by unfold Visit.date;omega
  intro now
  unfold Visit.now at now
  rcases real with hit|⟨pos,hit⟩
  · have := o.waitVisit a' mem _ _ _ first avoid hit
    unfold Visit.date at *
    omega
  have := o.waitVisit a' mem _ _ _ first avoid hit
  unfold Visit.date at *
  omega

theorem Dormant.noRun (o : Dormant w D i cut fee)
    (lo : i+1 ≤ s) (lag : s ≤ i+1+3)
    (mem : a'∈D) (real : Models (play a') w s r) (use : r.toll=1) : False := by
  have act : r≠.dark := by rintro rfl;contradiction
  have span := Run.span real.1 act
  have e := usedAlias _ _ (Reentry.contact real use).1
  rw [show s+r.first=i+1+(s+r.first-(i+1)) by omega] at e
  have := o.waitAlias a' mem _ e
  omega

theorem Dormant.cold (o : Dormant w D i cut fee)
    (lo : i+1 ≤ s) (hi : s ≤ 36) (mem : a'∈D) :
    live (play a') w s=false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact o.inactive _ lo hi _ mem ((Reentry.sameCenter _ _ _ 0).mp e)

theorem Dormant.toll (o : Dormant w D i cut fee)
    (lo : i+1 ≤ s) (hi : s ≤ 36) (mem : a'∈D)
    (real : Models (play a') w s r) (nz : r ≠ .dark) : r.toll=1 := by
  have off := o.cold lo hi mem
  rw [live,real.2 0 (by decide)] at off
  cases r <;> simp [Run.atSlot,Run.toll,Reentry.Event.central] at off nz ⊢
  split_ifs at off
  simp at off
  omega

#print axioms Dormant.noEarly
#print axioms Dormant.noRun
#print axioms Dormant.toll
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
