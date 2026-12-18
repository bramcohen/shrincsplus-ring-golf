import Uniform2754ChainRepairPhysicalChannels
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
open PhysicalRanks Paired Wide.Repair.Hybrid Rolling
variable {I : Type} [Fintype I]

theorem hitCount (u : I → Operation) (p : I → Lane) (h : ∀ i,(u i).agrees (p i)) :
    ∑ i,(u i).directHits (p i) =
      taken u p .b + (taken u p .c + taken u p .d) - ∑ i,(u i).linked (p i) := by
  have e (i : I) := Nat.sub_add_cancel (laws (u i) (p i) (h i)).2.2.2.1
  have k := sum_congr rfl (fun i (_ : i∈(univ : Finset I)) => e i)
  simp only [sum_add_distrib] at k
  unfold taken Operation.directHits
  omega

def rowBlock (Y : I → Run) (Z : I → List Visit) (p : I → Lane) :=
  summarize (fun i => view (Y i) (Z i)) p (∏ i,runPart (Y i)) (∏ i,usedPart (Y i) (Z i) (p i))

theorem rowRate (Y : I → Run) (Z : I → List Visit) (p : I → Lane) (stop : s+4≤36)
    (h : ∀ i,(view (Y i) (Z i)).agrees (p i)) :
    let u := fun i => view (Y i) (Z i)
    let w := rowBlock Y Z p
    let j := taken u p .b
    let l := taken u p .c+taken u p .d
    (∏ i,oneRate s (Y i) (Z i) (p i)) =
      w.rank*w.marker*directScale s^(j+l-w.returns)*(1/3:ℚ)^(taken u p .d) := by
  dsimp only
  rw [prod_congr rfl (fun i (_ : i∈(univ : Finset I)) => channelEq stop (h i))]
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [hitCount _ _ h]
  rfl

theorem rowFit (Y : I → Run) (Z : I → List Visit) (p : I → Lane) (last : Bool)
    (h : ∀ i,(view (Y i) (Z i)).agrees (p i)) :
    let u := fun i => view (Y i) (Z i)
    let w := rowBlock Y Z p
    let j := taken u p .b
    let l := taken u p .c+taken u p .d
    w.valid ∧ Rolling.admissible w (census p) j l ∧
      Rolling.changed last w (census p) j l = census (shift u p last) := by
  refine aggregate _ _ _ h (prod_nonneg ?_) (prod_nonneg ?_)
  · intro i _
    unfold runPart
    split <;> positivity
  intro i _
  unfold usedPart
  split
  · cases Z i with
    | nil => exact zero_le_one
    | cons => exact markerNN _ _
  exact zero_le_one

#print axioms rowRate
#print axioms rowFit
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

