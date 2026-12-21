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



def anchoredAt (d : ℕ) (y : Site) :=
  univ.image (fun t : Tape => (Coins.backward t d y,t))

theorem pinned {d : ℕ} {y : Site} {x : Seed} (mem : x ∈ anchoredAt d y) :
    (play x).site d=y := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp mem
  exact Coins.right t d y

theorem stablePin {d : ℕ} (y : Site) (hi : d ≤ 44) :
    stable (anchoredAt d y) := by
  intro x hx b
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨swapEnds t b,mem_univ _,Prod.ext (swapBack t b y hi) rfl⟩

theorem countPin (d : ℕ) (y : Site) : (anchoredAt d y).card=2^46 := by
  unfold anchoredAt
  rw [card_image_of_injective _ (by intro t u eq; exact congrArg Prod.snd eq),card_univ]
  simp [Tape]

def atMark (w : Contacts.Path) (i j : ℕ) (ξ : ℤ) :=
  anchoredAt (i+1+j) (Reentry.Partial.target (Reentry.Partial.frame w i) j ξ)

theorem ofMark (w : Contacts.Path) (short : j ≤ 8) (early : i+1+j ≤ 44)
    (lo : 0 ≤ ξ) (outer : ξ < size j) (wait : δ = 9 ∨ δ = 10)
    (far : ξ = 0 → δ = 9) :
    Owner w (atMark w i j ξ) i j δ ξ (2^46) := by
  refine ⟨short,early,outer,wait,far,?_,?_⟩
  · intro a ha
    refine ⟨lo,outer.le,?_⟩
    change (Reentry.Partial.frame w i).atSite j ((play a).site (i+1+j)) (1024+ξ)
    rw [pinned ha]
    exact atTarget ..
  exact freeSource early (fun _ ha _ hb => (pinned ha).trans (pinned hb).symm)

theorem Owner.inactive (o : Owner w D i j δ ξ P)
    (lo : 26 ≤ i) (before : i+1 ≤ s) (limit : s ≤ 36)
    (a : Seed) (ha : a ∈ D) : (play a).site s ≠ w.site s := by
  intro eq
  rw [show s=i+1+(s-(i+1)) by omega] at eq
  exact o.outer.ne (returnCenter (o.mark a ha) (by have := o.short;omega) (by omega) eq).2
#print axioms stablePin
#print axioms countPin
#print axioms ofMark
#print axioms Owner.inactive
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
