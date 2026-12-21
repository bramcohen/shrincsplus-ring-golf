import Uniform2754OrderedObserved
import Uniform2754OrderedSkipped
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

variable {G d : ℕ}

theorem prefixRun.sibling (run : prefixRun a w s G d)
    (start : a.site s=w.site s) (stop : d<G) :
    a.site (s+d+1)=Sibling w (s+d) := by
  have here : a.site (s+d)=w.site (s+d) := by
    cases d with
    | zero => exact start
    | succ k =>
      have h := (run k (by omega)).mpr (by omega)
      rw [Reentry.carry] at h
      exact (Reentry.sameCenter ..).mp h
  have ne : a.dir (s+d) ≠ w.dir (s+d) := by
    intro e
    have b := run d (by omega)
    have live : (Reentry.slot a w s d).live=true := by
      simp [Reentry.slot,Reentry.event,emit,here,e,Reentry.Event.live]
    exact lt_irrefl _ (b.mp live)
  rw [a.follows,here,Sibling]
  have eq : a.dir (s+d)=(!(w.dir (s+d))) := by
    cases q : a.dir (s+d) <;> cases r : w.dir (s+d) <;> simp [q,r] at ne ⊢
  rw [eq]

theorem grantedFromSeed (h : B≤44) (stop : d<G) (small : s+d<36)
    (run : prefixRun (play (x i)) (goal B t) s G d)
    (start : (play (x i)).site s=(goal B t).site s)
    (sel : u.selected bs g q f M z R (play ∘ shifts b x) (goal B (Coins.shift b t))) :
    skipped (s+d) u.masks bs := by
  have sw : same44 (goal B (Coins.shift b t)) (goal B t) := sameGoal t (fstBits b.1) h
  have sx : same44 (play (shifts b x i)) (play (x i)) := sameSeed _ _
  apply granted sel
  refine ⟨i,?_⟩
  change (play (shifts b x i)).site (s+d+1) = _
  rw [sx.1 _ (by omega),run.sibling start stop]
  unfold Sibling
  rw [sw.1 _ (by omega),sw.2 _ (by omega)]
#print axioms grantedFromSeed
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
