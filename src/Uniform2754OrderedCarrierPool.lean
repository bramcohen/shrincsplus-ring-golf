import Uniform2754OrderedOwnerSeeds
import Uniform2754OrderedObserved
import Uniform2754ChainRepairRotated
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

variable {τ : Tape}

variable {G d : ℕ} {y : Seed}

/-- A centered seed follows the target for d steps and leaves at d if d < G. -/
def directions (w : Contacts.Path) (s G d : ℕ) (x : Seed) :=
  ∀ b < min G (d+1), (play x).dir (s+b) = w.dir (s+b) ↔ b < d

def carrierPool (w : Contacts.Path) (s G d : ℕ) :=
  (anchoredAt s (w.site s)).filter (directions w s G d)

theorem carrierStable (bound : s+G ≤ 44) : stable (carrierPool w s G d) := by
  intro x hx b
  obtain ⟨pin,matchBits⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨stablePin _ (by omega) x pin b,?_⟩
  intro i hi
  rw [(sameSeed x b).2 _ (by omega)]
  exact matchBits i hi

theorem carrierStart (mem : y∈carrierPool w s G d) : (play y).site s = w.site s :=
  pinned (mem_filter.mp mem).1

theorem carrierRun (mem : y∈carrierPool w s G d) : prefixRun (play y) w s G d := by
  have eq := (mem_filter.mp mem).2
  have site (b : ℕ) (hb : b ≤ min G d) : (play y).site (s+b) = w.site (s+b) := by
    induction b with
    | zero => exact carrierStart mem
    | succ b ih =>
      rw [← Nat.add_assoc,Path.follows,Path.follows,ih (by omega),(eq b (by omega)).mpr (by omega)]
  intro b hb
  unfold Reentry.slot Reentry.event
  simp only [emit,site b (by omega),if_true]
  rw [←eq b hb]
  by_cases h : (play y).dir (s+b) = w.dir (s+b) <;> simp [h,Reentry.Event.live]

#print axioms carrierStable
#print axioms carrierRun
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
