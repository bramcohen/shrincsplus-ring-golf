import Uniform2754ChainRepairPhysicalRollingPrice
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

variable {D : Finset Seed} {P : ℚ} {r : Run} {u : Visit}

theorem directReady (validRun : r.valid) (active : r≠.dark) (stop : s+4≤36)
    (actual : ∀ x∈D, Models (play x) w s r)
    (points : Sparse play blank D (s+r.first) P) :
    ready w (s+4) D (.ordinary (Credit.done s r P)) := by
  intro U sub
  have m (x) (hx : x∈U) := actual x (sub hx)
  apply afterDirect
  exact Credit.afterRun validRun active stop m
    (paidAt m active validRun (by omega) (fun V hv eq => points V (hv.trans sub) eq))

def markPoints (w : Contacts.Path) (D : Finset Seed) (u : Visit) (P : ℚ) :=
  ∀ {V : Finset Seed} {r k : ℕ}, u.grade ≤ r → r ≤ 8 → V ⊆ D →
    (∀ x ∈ V, inGroup (play x) w u.date 8 r k) →
    ∀ U ⊆ V, (∀ x ∈ U, ∀ y ∈ U, (play x).site (u.date+1+r)=(play y).site (u.date+1+r)) →
      Sparse play blank U (u.date+1+r) P

theorem ticketReady (nn : 0 ≤ P) (time : u.block=s)
    (actual : ∀ x∈D,u.holds (play x) w) (points : markPoints w D u P) :
    ready w (s+4) D (.marked u P) := by
  intro U sub
  refine ⟨by unfold Visit.date;omega,?_⟩
  refine store (s:=u.block) (d:=u.slot) u.small (fun x hx => actual x (sub hx)) ?_
  intro V r k lo hi inside group
  exact ⟨u.early,hi,nn,fun x hx => inGroup.hit (group x hx),
    points lo hi (inside.trans sub) group⟩
#print axioms directReady
#print axioms ticketReady
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
