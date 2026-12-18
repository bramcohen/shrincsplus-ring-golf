import Uniform2754HighSourceOrbitPosting
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

abbrev SubsetOfSize (n i : ℕ) := ↥((univ : Finset (Fin n)).powersetCard i)
theorem subsetCount (n i : ℕ) : Fintype.card (SubsetOfSize n i)=n.choose i := by
  simp only [SubsetOfSize,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

abbrev Selection (w : Rolling.Block) (p : Census) (j r s : ℕ) :=
    SubsetOfSize p.b j × SubsetOfSize p.c r × SubsetOfSize p.d s ×
    Fin (j+(r+s)).factorial × SubsetOfSize w.departures (j+(r+s)-w.returns)
abbrev LaneTag (w : Rolling.Block) (p : Census) :=
    Σ j : Fin (p.b+1),Σ r : Fin (p.c+1),Σ s : Fin (p.d+1),Selection w p j.val r.val s.val
variable (endBlock : Bool) (w : Rolling.Block) (p z : Census)
def channel (j r s : ℕ) :=
  if Rolling.admissible w p j (r+s) ∧ Rolling.changed endBlock w p j (r+s)=z then
    (1/3:ℚ)^s * w.rank * w.marker * (1/(if endBlock then 256 else 512))^(j+(r+s)-w.returns)
  else 0

def byLabel (x : LaneTag w p) := channel endBlock w p z x.1.val x.2.1.val x.2.2.1.val

theorem channelSum (j r s : ℕ) :
    (∑ _ : Selection w p j r s,channel endBlock w p z j r s) =
    Rolling.weight p.b p.c p.d j r s * Rolling.advance endBlock w p z j (r+s) := by
  simp only [sum_const,card_univ,nsmul_eq_mul,Selection,Fintype.card_prod,subsetCount,
    Fintype.card_fin,Nat.cast_mul,channel,Rolling.weight,Rolling.advance,Rolling.localFee,Rolling.release]
  split <;> ring

theorem laneMap : (∑ x : LaneTag w p,byLabel endBlock w p z x)=Rolling.lane endBlock w p z := by
  rw [Rolling.expand]
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun s _ => ?_
  exact channelSum endBlock w p z j.val r.val s.val
#print axioms channelSum
#print axioms laneMap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
