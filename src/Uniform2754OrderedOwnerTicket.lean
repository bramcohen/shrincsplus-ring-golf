import Uniform2754OrderedOwnerDirect
import Uniform2754OrderedLaneAge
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


theorem Owner.visitAge {b h v : ℕ} (o : Owner w D i j δ ξ P)
    (after : i+1 ≤ b) {a : Seed} (mem : a ∈ D)
    (hit : inGroup (play a) w b 8 h v) :
    i+1+δ ≤ b+1+h := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le after
  obtain ⟨y,lo,hi,pt⟩ := inGroup.hit hit
  have := size_pos h
  have later : markAt (play a) w (i+1+u) h y := ⟨lo,by omega,pt⟩
  obtain ⟨low,edge⟩ := laterOuter (o.mark a mem) o.short o.outer later (by omega)
  have w9 := o.wait9
  by_cases eq : u+1+h=9
  · have := o.far (edge eq)
    omega
  omega

theorem Owner.ticket (o : Owner w D i j δ ξ P) (time : visit.block=s)
    (after : i+1 ≤ visit.date) (lane : i+1+L ≤ visit.date+1+visit.grade)
    (real : ∀ x ∈ D,visit.holds (play x) w) :
    ready w (s+4) D (.marked visit (feeAt P δ L j)) := by
  refine ticketReady (mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)) time real ?_
  intro V r k lo hi sub group U inc same
  have early : visit.date < 36 := visit.early
  have stop : visit.date+1+r ≤ 44 := by omega
  have ord : i+1+L ≤ visit.date+1+r := by omega
  rcases U.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · intro W hw _
    rw [subset_empty.mp hw,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (sparseNonneg _ o.sparse) (by unfold Reentry.Partial.Ordered.reuse;positivity)
  exact o.pin (inc.trans sub) stop ord
    (fun x hx => o.visitAge after (sub (inc hx)) (group x (inc hx)))
    (fun x hx => same x hx a ha)
#print axioms Owner.ticket
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
