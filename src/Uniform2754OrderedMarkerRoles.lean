import Uniform2754OrderedMarkerSupply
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
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

variable {G d δ cut : ℕ} {ξ : ℤ} {X : Type} {p₀ : X → Contacts.Path} {T : Finset X}
variable {site : Site} {bits : ℕ → Bool}

theorem FixedMarker.normal (u : FixedMarker w i j p₀ T site bits)
    (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (lag : s ≤ i+1+3)
    (small : j ≤ 8) (outer : ξ < size j)
    (wait : δ=9 ∨ δ=10) (far : ξ=0 → δ=9)
    {x : X} (mem : x∈T) (hit : markAt (p₀ x) w i j ξ) :
    Supplied w s G d p₀ T (fun b => b=false) (laneFee i s j δ) := by
  have bound : i+1+j ≤ 44 := by omega
  refine u.provide (cut:=0) lo hi first lag (by omega) ?_ (Or.inl rfl)
  refine Or.inl ⟨rfl,ξ,small,bound,outer,wait,far,fun _ hy => u.mark bound mem hit hy,?_⟩
  have sp := frozenSparse (site:=site) (bits:=bits) bound
  rw [frozenCount (by omega),Nat.cast_pow,Nat.cast_ofNat] at sp
  exact sp

theorem turned {e : ℕ} (hi : i+1+e<36)
    (h : leaves w i e) : leaves (shiftGoal w) i e := by
  intro b hb
  have bits (l : ℕ) (hl : l<44) : (shiftGoal w).dir l = w.dir l :=
    (targetOrigin w (Nat.zero_le l) hl.le).bits l le_rfl hl
  simpa only [Reentry.Partial.frame,FrameOf.turnBit,bits i (by omega),bits (i+1+b) (by omega)]
    using! h b hb

theorem FixedMarker.near (u : FixedMarker w i j p₀ T site bits)
    (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (lag : s ≤ i+1+3)
    (small : j ≤ 8) {e : ℕ} (before : e<j) (off : leaves w i e)
    (stop : i+1+e=s+d) (early : s+d<36) (dep : d<G)
    {x : X} (mem : x∈T) (hit : markAt (p₀ x) w i j (size j)) :
    Supplied w s G d p₀ T (fun b => b=false) (laneFee i s j 10) := by
  have bound : i+1+j ≤ 44 := by omega
  refine u.provide (cut:=i+1+e) lo hi first lag (by omega) ?_ (Or.inr ⟨stop,dep,early⟩)
  refine Or.inr ⟨rfl,nearEdge (turned (by omega) off) (by omega) before small
    (fun _ hy => u.mark bound mem hit hy) ?_⟩
  have sp := frozenSparse (site:=site) (bits:=bits) bound
  rw [frozenCount (by omega),Nat.cast_pow,Nat.cast_ofNat] at sp
  exact sp

theorem FixedMarker.mask (u : FixedMarker w i j p₀ T site bits)
    (lo : 26 ≤ i) (hi : i+1 ≤ 32) (first : i+1 ≤ s) (lag : s ≤ i+1+3)
    (small : j ≤ 9) {x : X} (mem : x∈T) (start : outerStart (p₀ x) w i) :
    Supplied w s G d p₀ T (fun b => b=false) (laneFee i s j 10) := by
  have bound : i+1+j ≤ 44 := by omega
  refine u.provide (cut:=0) lo hi first lag small ?_ (Or.inl rfl)
  refine Or.inr ⟨rfl,actualMask small bound ?_ ?_⟩
  · intro y hy
    have eq := (frozenStart hy).trans (u.fixed x mem).symm
    exact ((shiftCopies w (i:=i) (by omega)).siteRelative (a:=p₀ x) (a':=play y)
      (j:=0) (Nat.zero_le _) eq 0).mpr start
  intro a ha b hb l low high
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le low
  exact (frozenBits (by omega) ha r (by omega)).trans (frozenBits (by omega) hb r (by omega)).symm
#print axioms FixedMarker.normal
#print axioms FixedMarker.near
#print axioms FixedMarker.mask
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
