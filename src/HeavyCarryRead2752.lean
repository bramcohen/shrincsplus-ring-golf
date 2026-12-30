import HeavyCarryNames2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

def bit {R : Type} (b : Read.Word) (d : Draw R) (i : Fin 4) :=
  if i ∈ Read.reads d.1 b d.2.2 then d.2.2 i else !(b i)

theorem physical_bit (a : Bucket q) (r : Ticket) (z : Fin 11) (i : Fin q)
    (v : Data) (l : Entry) (f : Option (Fin 4)) (b : Read.Word) (y : Sample z l f)
    (d : Lane l f) (ok : y.2 ∈ pool v k z l f b)
    (obs : Observed k a r z i b (y.2 d)) (t : Fin 4) (ht : t ∈ localBits z l f b y d) :
    Event.turn (a i) (time z t) = bit b (y.2 d) t := by
  unfold bit
  split
  · rename_i e
    exact (central k a r z i b _ obs t e).2
  rename_i no
  unfold localBits requested at ht
  dsimp only at ht
  split at ht
  · rename_i e
    have eq := (mem_insert.mp ht).resolve_right no
    subst t
    exact (entry_bit k a r z i b _ obs _ (ordinary_prior k v z l f b y d ok e)).2
  exact False.elim (no ht)

variable {l : Timeline} {f : Setting} (h : Reference q k j l f) (p : Orders l f)
  (z : Fin 11)
variable {x : Core k} {N : Fin 5} {s : Source q} {d : Fin N.val → ↥shifts}
  {u : Index k l N q} {v : Data} {t : Trials (Fin q)} {y : History l f}

theorem prescribed (ok : Realized k j s l N d x f v u h p y t)
    (a : Lane (l z) (f z)) (b : Fin 4)
    (hb : b ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a) :
    direction k (u.1 (h.listing.names p z a)) (time z b) =
      bit (Reference.word k x z) ((y z).2 a) b := by
  obtain ⟨w,hw⟩ := ok.residual
  have hc := (mem_filter.mp hw).2.1
  let i := h.listing.names p z a
  have eq : (Reentry.draw k (t (.inr i))).1 = (u.1 i).1 := congrFun hc (.inr i)
  have lt : time z b < 44 := by unfold time; omega
  change direction k (u.1 i) _ = _
  rw [direction,if_neg lt.ne,← eq,sameDir k _ _ lt]
  exact physical_bit k _ _ z i v _ _ _ (y z) a (ok.ok z) (ok.observed z a) b hb
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.physical_bit
#print axioms MarkerTerms.Paid.Carry.prescribed
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
