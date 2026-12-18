import Uniform2754ChainRepairPhysicalChart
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

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}

def Chart.usable (s : ℕ) (z : Lanes n) (x : Chart n) :=
  x.w.valid ∧ Rolling.admissible x.w x.P x.j (x.r+x.k) ∧
    Rolling.changed (decide (s=32)) x.w x.P x.j (x.r+x.k)=census z ∧
    x.r≤x.P.c ∧ x.k≤x.P.d

theorem ranks_nn (Y : Body n) (s : ℕ) : 0≤Y.ranks s := by
  refine mul_nonneg ?_ (prod_nonneg ?_)
  · unfold Leg.rankMass
    split
    · unfold avg
      exact div_nonneg (sum_nonneg fun _ _ => by unfold Contacts.Masks.ind;split <;> norm_num)
        (Nat.cast_nonneg _)
    exact le_rfl
  intro i _
  unfold runPart
  split <;> positivity

theorem marks_nn (Y : Body n) (g s : ℕ) (V : Finset (Fin n)) : 0≤Y.marks g s V := by
  refine mul_nonneg (Leg.chargeNN ..) (prod_nonneg ?_)
  intro i _
  unfold usedPart
  split
  · cases Y.demo.visits g s i with
    | nil => exact zero_le_one
    | cons => exact markerNN _ _
  exact zero_le_one

theorem chartLaw (ok : b.available g q f s M z) : (chart g s b).usable s z := by
  obtain ⟨u,rfl,hu,rfl⟩ := ok
  let o := u.kinds g s
  let Y := body u
  let R := markers o u.next
  have t := aggregate o u.next (decide (s=32)) hu.2.2.2.1 (ranks_nn Y s) (marks_nn Y g s R)
  have eq : (chart g s (groupOf g s u)).w =
      summarize o u.next (Y.ranks s) (Y.marks g s R) := by
    change {summarize o (fun _ => .none) (Y.ranks s) (Y.marks g s R) with returns := R.card} = _
    rw [show R.card=_ from markerCard o u.next]
    rfl
  rw [Chart.usable,eq]
  refine ⟨t.1,t.2.1,t.2.2,?_,?_⟩
  · have h := splitCard o u.next .c
    rw [findCard] at h
    exact le_trans (Nat.le_add_left _ _) (le_of_eq h)
  · have h := splitCard o u.next .d
    rw [findCard] at h
    exact le_trans (Nat.le_add_left _ _) (le_of_eq h)
#print axioms chartLaw
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

