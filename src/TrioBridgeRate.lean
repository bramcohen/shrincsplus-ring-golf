import TrioBridgeCount
import TrioBridgeSwap
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Middle
private theorem singleHit (o v : ℕ) : umean Digit
    (fun d => if nearby (2048*o+d.val) v then 1 else 0) ≤ 12/2048 := by
  let T := univ.filter fun d : Digit => nearby (2048*o+d.val) v
  let f (d : Digit) := (2048*o+d.val)%2049
  have maps : Set.MapsTo f ↑T ↑(displacements.image fun n => (v+n)%2049) := by
    intro d hd
    obtain ⟨t,ht,e⟩ := (mem_filter.mp hd).2
    exact mem_image.mpr ⟨t,ht,e.symm⟩
  have inj : Set.InjOn f ↑T := by
    intro a _ b _ h
    have := a.isLt
    have := b.isLt
    unfold f at h
    apply Fin.ext
    omega
  have card := (card_le_card_of_injOn f maps inj).trans (card_image_le.trans few)
  unfold umean
  simp only [Digit,Fintype.card_fin,sum_boole,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by norm_num)

variable {q : ℕ} (D : Finset (Fin q)) (o : Fin q → ℕ)
def state (x : Fin q → Digit) (j : Fin q) := if j ∈ D then o j else 2048*o j+(x j).val
theorem crowdRate (j : Fin q) (hj : j ∈ Dᶜ) :
    umean (Fin q → Digit) (fun x => if crowded (state D o x) j then 1 else 0) ≤
      (q-1:ℚ)*12/2048 := by
  let S := univ.erase j
  let g (k : Fin q) (x : Fin q → Digit) : ℚ :=
    if nearby (state D o x j) (state D o x k) then 1 else 0
  have point (x) : (if crowded (state D o x) j then (1:ℚ) else 0) ≤ ∑ k ∈ S, g k x := by
    have nn (k) (_ : k ∈ S) : 0 ≤ g k x := by unfold g; split <;> norm_num
    split
    · rename_i h
      obtain ⟨k,hk,h⟩ := h
      apply le_trans _ (single_le_sum nn (mem_erase.mpr ⟨hk,mem_univ _⟩))
      simp [g,h]
    exact sum_nonneg nn
  have cap (k : Fin q) (hk : k ∈ S) : umean (Fin q → Digit) (g k) ≤ 12/2048 := by
    rw [redraw j]
    apply le_trans _ (umean_const (Fin q → Digit) _).le
    apply umean_mono
    intro x
    have un (d : Digit) : state D o (Function.update x j d) k=state D o x k := by
      simp [state,Function.update_of_ne (mem_erase.mp hk).1]
    have self (d : Digit) : state D o (Function.update x j d) j=2048*o j+d.val := by
      simp [state,mem_compl.mp hj]
    simpa only [g,un,self] using singleHit (o j) (state D o x k)
  apply (umean_mono point).trans
  rw [umean_sum]
  apply (sum_le_sum cap).trans
  rw [sum_const,nsmul_eq_mul,show S.card=q-1 by simp [S],Nat.cast_sub (by have := j.isLt; omega)]
  norm_num
  <;> linarith
theorem extraMean : umean (Fin q → Digit) (fun x => ((extraHits (state D o x) D).card : ℚ)) ≤
    (Dᶜ.card:ℚ)*((q-1:ℚ)*12/2048) := by
  have e (x : Fin q → Digit) : ((extraHits (state D o x) D).card : ℚ) =
      ∑ j ∈ Dᶜ, if crowded (state D o x) j then (1:ℚ) else 0 := by simp [extraHits,sum_boole]
  rw [umean_congr e,umean_sum]
  exact (sum_le_sum (crowdRate D o)).trans (by rw [sum_const,nsmul_eq_mul])
theorem secondBridge (hD : D.card=4) :
    umean (Fin q → Digit) (fun x => (bridgeCount (state D o x) D:ℚ)^2) ≤ capB q := by
  let r := (Dᶜ.card:ℚ)
  have nn : 0 ≤ r := Nat.cast_nonneg _
  let c x := ((extraHits (state D o x) D).card:ℚ)
  have pt (x) : (bridgeCount (state D o x) D:ℚ)^2 ≤
      (8+r)^2+(2*(8+r)+r)*c x := by
    have upper : c x ≤ r := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have pos : 0 ≤ c x := Nat.cast_nonneg _
    have eq : (bridgeCount (state D o x) D:ℚ)=8+r+c x := by
      unfold bridgeCount
      rw [hD]
      norm_num [r,c]
    rw [eq]
    nlinarith [mul_le_mul_of_nonneg_right upper pos]
  apply (umean_mono pt).trans
  rw [umean_add,umean_const,umean_mul_left]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (extraMean D o)
    (by positivity : 0 ≤ 2*(8+r)+r))).trans
  unfold capB r
  rw [show Dᶜ.card=q-4 by simp [card_compl,hD]]
  exact le_of_eq (by ring)
#print axioms secondBridge
end Middle
end Window
end
end Short2755.Primary.TrioCross
