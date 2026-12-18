import Uniform2754OutsideTriplePhysicalFirst
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {j n d : ℕ} {k s : Fin 3} {r : Ticket} {a : Bucket n} {v : Names n}

def edge (j : ℕ) (k : Fin 3) (r : Ticket) (s : Fin 3) :=
  let y := (Event.path k r).site (j+1)
  if near s = 0 then y else step y ((firstFrame k r j).turnBit false)

def shared (j : ℕ) (k : Fin 3) (r : Ticket) (s : Fin 3) :=
  step (edge j k r s) ((firstFrame k r j).turnBit false)

theorem edge_site :
    (firstFrame k r j).atSite (near s) (edge j k r s) (size (near s)) := by
  have u := anchor k r j
  unfold edge
  dsimp only
  rcases show near s=0 ∨ near s=1 by have := (shapes s).2.1;omega with h|h
  · rw [h,if_pos rfl];exact u
  rw [h,if_neg (by decide : (1:ℕ)≠0)]
  exact (firstFrame k r j).stepSite u false

theorem exactChild (h : pins j k a r v)
    (hb : bit j k r v.1 (fun i => a (v.2 i)) = true) :
    (Event.path k (a (v.2 2))).site (arrival j v.1 2) = shared j k r v.1 := by
  change (Event.path k (a (v.2 2))).site (j+1+(near v.1+1)) = _
  rw [←Nat.add_assoc]
  exact inwardShared h hb edge_site

theorem shortRate {m : ℕ} (hm : m ≤ 11) :
    Partial.siteRate m = 1/(2:ℚ)^m := by
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have b : 0 < (2:ℕ)^m := by positivity
  have q : ceiling (2^m)=1 := by unfold ceiling;omega
  rw [Partial.siteRate,q,Nat.cast_one]

/-- Price an early continuing visit by the unique inward source. A.M 2 has
already paid for the prescribed direction. Preserve every prescribed later visit. -/
theorem carryPrice {A : Carrier (Event.path k) k r j s}
    {T : Finset Ticket} (sub : T ⊆ A.S 2)
    (first : ∀ x ∈ T, (Event.path k x).site (arrival j s 2) = shared j k r s)
    (lo : 2 ≤ d) (hi : d ≤ 9) (lim : j+1+d ≤ 44)
    {y : Site} (dest : ∀ x ∈ T, (Event.path k x).site (j+1+d)=y)
    (tail : List Partial.Pin) (valid : Partial.valid (j+1+d) tail)
    (follow : ∀ x ∈ T, Partial.visits (Event.path k x) tail) :
    (T.card:ℚ) ≤ A.M 2 * (1/(2:ℚ)^(d-near s-1)) * Partial.factor (j+1+d) tail := by
  have hc := (shapes s).2.1
  have e : arrival j s 2 = j+1+(near s+1) := rfl
  have old := Partial.pin (A.old 2) sub (by omega : arrival j s 2 ≤ j+1+d) lim first dest
  rw [show j+1+d-arrival j s 2=d-near s-1 by omega,shortRate (by omega)] at old
  exact Partial.chain old dest tail valid follow

#print axioms exactChild
#print axioms carryPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Physical
