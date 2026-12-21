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

theorem Owner.restrictTo {V : Finset Seed} (o : Owner w D i j δ ξ P) (sub : V ⊆ D) :
    Owner w V i j δ ξ P :=
  ⟨o.short,o.early,o.outer,o.wait9,o.far,fun x hx => o.mark x (sub hx),
    fun U hu eq => o.sparse U (hu.trans sub) eq⟩

theorem Edge.restrictTo {V : Finset Seed} (o : Edge w D i j cut P) (sub : V ⊆ D) :
    Edge w V i j cut P :=
  ⟨o.short,o.before,fun x hx y hy => o.fixed x (sub hx) y (sub hy),
    fun U hu eq => o.sparse U (hu.trans sub) eq,fun x hx => o.away x (sub hx),
    fun x hx => o.waitAlias x (sub hx),fun x hx => o.waitMark x (sub hx)⟩

def appointment (w : Contacts.Path) (D : Finset Seed) (i j δ cut : ℕ) (P : ℚ) :=
  (cut=0 ∧ ∃ ξ, Owner w D i j δ ξ P) ∨ (δ=10 ∧ Edge w D i j cut P)

theorem appointment.honor {V : Finset Seed} (a : appointment w D i j δ cut P)
    (sub : V ⊆ D) (lo : 26 ≤ i) (hi : i+1 ≤ 32) :
    Dormant w V i cut (fun L => feeAt P δ L j) := by
  rcases a with ⟨rfl,ξ,o⟩|⟨rfl,o⟩
  · exact (o.restrictTo sub).dormant lo hi
  exact (o.restrictTo sub).dormant lo hi
#print axioms appointment.honor
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
