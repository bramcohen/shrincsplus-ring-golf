import Uniform2754OrdinaryHistoryProbeRimIngress
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPathProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def moving (w : Path) (t : ℕ) (b : Bool) (dir : ℕ → Bool) (s : ℕ) :=
  (b=w.dir t ∧ dir t= !b) ∧ ∀ i,t < i → i < s → dir i=w.dir i

def atPoint (w : Path) (t : ℕ) (b : Bool) (dir : ℕ → Bool) (d : Draw J) : Probe → Prop
  | .later s _ => if t=s then
        b= !(w.dir t) ∧ (dir t= !b ∨ ranks.goal t ≤ ranks.helper d.2 t)
      else moving w t b dir s ∧ (dir s≠w.dir s ∨ ranks.goal s ≤ ranks.helper d.2 s)
  | .last i => moving w t b dir 44 ∧ Masks.supplies
      ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ (endAt w ranks.last) i
  | _ => False

theorem movingEq {s : ℕ} {b : Bool} (f : frontier w n (a.site (36+n)))
    (time : t=36+n) (e : a.site t=incoming (w.site t) b) (lo : t < s) (hi : s ≤ 44)
    {dir : ℕ → Bool} (g : ∀ i,t ≤ i → i < 44 → a.dir i=dir i) :
    a.site s=w.site s ↔ moving w t b dir s := by
  subst t
  rw [postSite f lo (by omega),toTarget e,moving,g _ le_rfl (by omega)]
  refine and_congr_right fun _ => forall_congr' fun i =>
    forall_congr' fun p => forall_congr' fun q => ?_
  rw [g i p.le (by omega)]

omit [Fintype J] in
theorem pointIff {b : Bool} (d : Draw J) (f : frontier w n (a.site (36+n)))
    (time : t=36+n) (hi : t < 44) (e : a.site t=incoming (w.site t) b)
    {dir : ℕ → Bool} (g : ∀ i,t ≤ i → i < 44 → a.dir i=dir i)
    (p : a.dir 44=d.1.1) (z : a.dir 45=d.1.2.1)
    {q : Probe} (h : required q) (r : future t q) :
    serves w ranks a d.1 d.2 q ↔ atPoint ranks w t b dir d q := by
  cases q with
  | early | cover => exact False.elim h
  | later s ys =>
    change t ≤ s at r
    rw [atPoint]
    split
    · rename_i l
      subst s
      rw [atEntry ranks f time hi e h.2.2,g _ le_rfl hi]
    · rw [postDirect ranks f (by omega) h.2.1 h.2.2,
        movingEq f time e (by omega) h.2.1.le g,g _ r h.2.1]
  | last i =>
    have eq := movingEq f time e hi le_rfl g
    have k (u : a.site 44=w.site 44) : endAt a (ranks.column d.1) =
        ⟨w.site 44,d.1.1,d.1.2.1,ranks.column d.1⟩ := by rw [endAt,u,p,z]
    constructor
    · intro y
      have u := postGuard ranks f (by omega) y
      rw [serves,k u] at y
      exact ⟨eq.mp u,y⟩
    rintro ⟨u,y⟩
    rw [serves,k (eq.mpr u)]
    exact y
#print axioms pointIff
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
