import Uniform2754OrderedFixedTapes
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

def routeBits (w : Contacts.Path) (s d b : ℕ) :=
  if b<d then w.dir (s+b) else !(w.dir (s+b))

theorem routeWritten (bound : s+G ≤ 46) (x : Seed) :
    x.2 ∈ fixedTapes s (min G (d+1)) (routeBits w s d) ↔ directions w s G d x := by
  rw [written (by omega)]
  unfold directions
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  change (bitAt x.2 (s+b) = routeBits w s d b) ↔
    ((bitAt x.2 (s+b) = w.dir (s+b)) ↔ b<d)
  unfold routeBits
  by_cases h : b<d
  · simp [h]
  cases bitAt x.2 (s+b) <;> cases w.dir (s+b) <;> simp [h]

theorem carrierImage (bound : s+G ≤ 46) :
    carrierPool w s G d =
      (fixedTapes s (min G (d+1)) (routeBits w s d)).image
        (fun t : Tape => (Coins.backward t s (w.site s),t)) := by
  ext x
  constructor
  · intro mem
    obtain ⟨pin,bits⟩ := mem_filter.mp mem
    obtain ⟨t,_,rfl⟩ := mem_image.mp pin
    exact mem_image.mpr ⟨t,(routeWritten bound _).mpr bits,rfl⟩
  intro mem
  obtain ⟨t,ht,rfl⟩ := mem_image.mp mem
  exact mem_filter.mpr ⟨mem_image.mpr ⟨t,mem_univ _,rfl⟩,(routeWritten bound _).mp ht⟩

theorem carrierCount (bound : s+G ≤ 46) :
    (carrierPool w s G d).card = 2^(46-min G (d+1)) := by
  rw [carrierImage bound,card_image_of_injective _ (by intro t u eq;exact congrArg Prod.snd eq)]
  exact fixedTapesCount (by omega) _
#print axioms carrierCount
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
