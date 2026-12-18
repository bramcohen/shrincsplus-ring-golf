import Alias29RowCost
import Alias29EdgeFuture
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
set_option exponentiation.threshold 70000
theorem mixEdge {b s k a c i p r : ℕ} {f : ℕ → ℕ} {tag : Bool}
    (hs : Integer.legalSlot (Integer.shape b) s) (hb : Integer.blocked s a c=false)
    (hk : k≠0) (ht : k+a+c≤6) (hi : i≤k+a+c) (hn : i≠0)
    (hj : b<11) (hr : r≤65) (hz : tag=true ↔ 8≤b ∧ i<k+a+c)
    (hv : Integer.narrow (f 0)) (hw : tag=true → Integer.narrow (f 1))
    (hf : tag=true → b=10 → f 1=f 0)
    (hp : p*Integer.scalar (Integer.shape b) s k a c i ≤ 2^216) :
    let y := Integer.edge b (Integer.shape b) s k a c i p f
    Integer.Tallied y (2^460) ∧ dyad p*Integer.rowValue (bins b s 0 k a c i)
      (gain b s k a c i) (f 0) (f (if tag then 1 else 0)) (a+c) r
      (Integer.excess (Integer.shape b) s k a c i) (if tag then 2 else 1) ≤ Integer.cost y r := by
  have h7 : ¬ k+a+c≥7 := by omega
  have n : ¬ (k+a+c≥7 ∨ k=0 ∨ i=0) := by omega
  have hm := gainMass b s k a c i hs hb hk ht hi
  rw [Integer.scalar,if_neg h7,if_neg hk,hm,mul_add] at hp
  have he : Integer.row (Integer.shape b) s 2 k a c i - Integer.row (Integer.shape b) s 0 k a c i =
      Convolve.reversed Integer.B (gain b s k a c i) := binsGain _ _ _ _ _ _ hs hb hk ht hi
  simp only [Integer.edge,if_neg n,he,hm,Nat.sub_sub,show 18-a-c=18-(a+c) by omega]
  simp only [binsRead]
  have plain := Integer.payRow (p:=p) (x:=Integer.excess (Integer.shape b) s k a c i)
    hv (by omega : a+c≤6) (binCap b s 0 k a c i) (gainCap b s k a c i) (gainZero b s k a c i)
    ((Nat.le_add_right _ _).trans hp) ((Nat.le_add_left _ _).trans hp) r hr
  by_cases e : Convolve.reversed Integer.B (gain b s k a c i)=0 ∨ b<8
  · rw [if_pos e]
    by_cases t : tag=true
    · have z := emptyGain _ (gainSmall b s k a c i) (e.resolve_right (by have := (hz.mp t).1;omega))
      have eq (w : ℕ) : Integer.weightedRow (gain b s k a c i) w (a+c-1) r=0 := by
        simp [Integer.weightedRow,Convolve.dot,z]
      simp only [Integer.rowValue,eq,dyad,Nat.cast_zero,zero_div,add_zero] at plain ⊢
      exact plain
    simp only [if_neg t]
    exact plain
  rw [if_neg e]
  have u := endGain b s k a c i hs hb hk ht hi (fun he => e (Or.inl he))
  have t := hz.mpr ⟨by omega,u.1⟩
  have other : f (if b<10 then 1 else 0)=f 1 := by split; rfl; exact (hf t (by omega)).symm
  rw [other,readReversed _ (gainSmall ..),Nat.add_sub_cancel,if_pos t,if_pos t]
  exact Integer.payDouble hv (hw t) (by omega) u.2 (binCap ..) (gainCap ..)
    ((Nat.le_add_right _ _).trans hp) ((Nat.le_add_left _ _).trans hp) r hr
#print axioms mixEdge
end
end Short2755.Primary.RootGame.Alias29.Reentry
