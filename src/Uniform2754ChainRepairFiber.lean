import Uniform2754ChainRepairStage
import Uniform2754ChainRepairExposure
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
    {v : Role} {r : Draw n}
open Timing

def target (B : ℕ) (r : Draw n) :=
    through r.1 (backward r.1 B (siteAt 0))

theorem lighting (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (pay : Timing.chosen k B x b ys i v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (s : ℕ) (eq : Timing.stage B ys i (B+v.lag)=s) :
    if i∈marksOf (Timing.picked s ys) then
      ∀ w : Wide.Ticket,(i,w)∈(Timing.picked s ys).flatten → B+v.lag=s+w.d.val+1+w.j
    else lit ((target B r).site s) s (simulated B (r.2 i) v) (B+v.lag) := by
  have c := Timing.condition fit pay.1.1
  dsimp only at c
  rw [eq] at c
  split at c
  · rename_i h;rw [if_pos h];exact c
  rename_i h
  rw [if_neg h]
  have bs : B≤ s := by
    rw [←eq,Timing.stage]
    split
    · rename_i t;exact t.1.le
    split <;> omega
  have st : s ≤ 46 := c.1.1.trans (c.1.2.1.trans (by decide))
  have w := targetTracks k x (B:=B) (by omega)
  have t : (target B r).site s = normal ((Event.path k x).site B) B s ((Event.path k x).site s) :=
    siteSame w ta bs st
  have p := pay.1.2
  have m : tracks k ((Event.path k x).site B) B v (b i) := ⟨p.1.2.1,p.2⟩
  rw [t]
  exact normalized c.1 bs c.2 (siteSame m ca le_rfl (pay.1.2.1.1.trans (by decide)) )

theorem identify {b' : Bucket n} {x' : Ticket} {v' : Role}
    (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (pay : Timing.chosen k B x b ys i v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (fit' : viable q z B k x' b' ys) (pay' : Timing.chosen k B x' b' ys i v')
    (ca' : exposes v'.bits (r.2 i) ≠ 0) (ta' : exposes (readBits x' B (46-B)) r.1 ≠ 0)
    (e : Timing.stage B ys i (B+v.lag)=Timing.stage B ys i (B+v'.lag))
    (m : start B (r.2 i) v=start B (r.2 i) v') :
    (v.lag,v.offset)=(v'.lag,v'.offset) := by
  have a := lighting (r:=r) l fit pay ca ta _ e
  have c := lighting (r:=r) l fit' pay' ca' ta' _ rfl
  have t : v.lag=v'.lag := by
    split at a
    · rename_i p
      rw [if_pos p] at c
      obtain ⟨⟨j,w⟩,h,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp p)
      change j=i at eq
      subst j
      exact Nat.add_left_cancel ((a w h).trans (c w h).symm)
    rename_i p
    rw [if_neg p] at c
    rw [simulated,m] at a
    exact Nat.add_left_cancel (lit.unique a c)
  exact Prod.ext t (Timing.offsetEq pay pay' t m)
#print axioms identify
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

