import Uniform2754OutsideTripleReturnCover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

def marginal (k : Fin 3) (t : ℕ) : ℚ :=
  (ceiling (Event.width k * 2^t) : ℚ) / ((Event.width k:ℚ) * 2^t)

def coarse (j : ℕ) (k : Fin 3) (s : Fin 3) :=
  marginal k (j+1+far s) * marginal k (j+1+1) * marginal k (j+1+near s)

private theorem normalize (u e q r : ℚ) (hn : e ≠ 0) :
    (q*e/r)/(u*e) = q/(u*r) := by
  rw [div_div, show r*(u*e)=u*r*e by ring,
    mul_div_mul_right _ _ hn]

theorem marginal_eq (k : Fin 3) (t : ℕ) :
    siteBudget k t / (Fintype.card Ticket : ℚ) = marginal k t := by
  have pos : (Fintype.card Ticket : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ne : free k ≠ 0 := by
    intro e
    rw [free_count k,e,mul_zero] at pos
    exact pos rfl
  rw [free_count k,siteBudget,marginal]
  exact normalize _ _ _ _ ne

theorem both_cost (j : ℕ) (k : Fin 3) (s : Fin 3) :
    (∑ _ : Bool, ∏ i : Fin 3, opening j k s i) =
    siteBudget k (j+1+far s) * siteBudget k (j+1+1) * siteBudget k (j+1+near s) := by
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Fin.prod_univ_three]
  change (↑(2:ℕ):ℚ)*(siteBudget k (j+1+far s) * siteBudget k (j+1+1) *
    (siteBudget k (j+1+near s)/2)) = _
  push_cast
  ring

private theorem split_norm (a b c d : ℚ) :
    a*b*c/d^3 = a/d*(b/d)*(c/d) := by
  rw [div_mul_div_comm,div_mul_div_comm,show d^3=d*d*d by ring]

theorem normalize_coarse (j : ℕ) (k : Fin 3) (s : Fin 3) :
    (∑ _ : Bool, ∏ i : Fin 3, opening j k s i) / (Fintype.card Ticket : ℚ)^3 =
      coarse j k s := by
  rw [both_cost,split_norm,marginal_eq,marginal_eq,marginal_eq]
  rfl

variable {n : ℕ}

theorem position_bound (j : ℕ) (k : Fin 3) (v : Names n) (small : j ≤ 27)
    (a : Bucket n) (r : Ticket) :
    count j k v a r ≤ ∑ _ : Bool, ∏ i, opening j k v.1 i := by
  let C := Packet.merge fun b => zeroPacket (actualCarrier j k v a r b small)
  change count j k v a r ≤ C.cost
  apply covered (P:=hits j k v a r) C
  intro x hx
  exact ⟨Physical.bit j k r v.1 x,fun i => in_base hx rfl i⟩

theorem pin_coarse (j : ℕ) (k : Fin 3) (v : Names n) (small : j ≤ 27) :
    pinCost j k v ≤ Load.unitCap k * coarse j k v.1 := by
  apply le_trans (price j k v (fun _ _ => ∑ _ : Bool, ∏ i, opening j k v.1 i)
    (position_bound j k v small))
  unfold charge
  simp only [normalize_coarse,avgConst,le_refl]

#print axioms marginal_eq
#print axioms pin_coarse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
