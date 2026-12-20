import Uniform2754IncompletePrefixColumn
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits OrbitLimits.Suffix
namespace Stem
variable {u : Stem q} {h : ℕ} {S : Finset (Finset Spot)} {z : Bucket q × Ticket}

def chosen (u : Stem q) (k : Fin 3) (t : ℕ) (S : Finset (Finset Spot)) (z : Bucket q × Ticket) :=
  u.here k z ∧ ∃ s ∈ S, licensed u.f (Event.tapes k z.1) (t+11) u.g s

theorem entriesCover (ok : u.chosen k t S z) :
    1 ≤ ∑ i, ((u.entry S i).weight : ℚ) * Masks.ind ((u.entry S i).hits k t z) := by
  obtain ⟨a,s,hs,lic⟩ := ok
  obtain ⟨b,hb⟩ := serve a.2.2 lic
  let i : Assign S q := ⟨⟨s,hs⟩,b⟩
  have hit : (u.entry S i).hits k t z := ⟨a.1,a.2.1,hb⟩
  have nn (x : Assign S q) : 0 ≤ ((u.entry S x).weight : ℚ) * Masks.ind ((u.entry S x).hits k t z) :=
    mul_nonneg (by positivity) (by unfold Masks.ind; split <;> norm_num)
  refine le_trans ?_ (single_le_sum (s:=univ) (fun x _ => nn x) (mem_univ i))
  rw [Masks.ind,if_pos hit,mul_one]
  exact le_rfl

theorem Known.entry (m : Known u k t) (term : Term t)
    (time : t+11+h ≤ 46) (short : h ≤ 10)
    (sub : ∀ s ∈ S, s ⊆ slotsHere u.g h) (i : Assign S q) :
    Admits term k (u.entry S i) := by
  have ok := term.allowed
  unfold Admits
  cases e : term.route with
  | path => exact m.ready i.2 _
  | cut B =>
    rw [e] at ok
    exact m.visible i.2 _ (sub _ i.1.property) time short ok

#print axioms entriesCover
#print axioms Known.entry
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
