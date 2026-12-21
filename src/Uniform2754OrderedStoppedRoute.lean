import Uniform2754OrderedStoppedFee
import Uniform2754ChainOrderedProofPruned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired

namespace Stopping


variable {p : Fin 44} {m : Fin 9} {u : Ticket}

def templateCost (p : Fin 44) (m : Fin 9) (A : Finset (Fin n)) (W : Fin n → Rates) :=
  let d := m.val+3
  ∑ g ∈ templates (span p.val) d,
    ∑ S ∈ A.powersetCard d,(d.factorial:ℚ) * (panelPrice p g W S / generationFactor p g)

theorem sumRoute (v : Population k n p.val x) (ord : ordered p m) (hi : p.val <36)
    (pos : ∀ g S,0 ≤ panelPrice p g (rates v) S) :
    (∑ xs ∈ batches (p:=p) v m, netMass (p:=p) v xs / generationFactor p (xs.map Cover.forget)) ≤ templateCost p m (active v 36 (m.val+3)) (rates v) := by
  let d := m.val+3
  let A := active v 36 d
  let P := Equiv.Perm (Fin d)
  let B := templates (span p.val) d ×ˢ (A.powersetCard d ×ˢ (univ : Finset P))
  let F := fun y : List Tile × Finset (Fin n) × P => panelPrice p y.1 (rates v) y.2.1 / generationFactor p y.1
  have result : (∑ y ∈ B,F y)=templateCost p m (active v 36 (m.val+3)) (rates v) := by
    simp only [B,F,A,templateCost,sum_product,sum_const,card_univ,P,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,d]
  rw [←result]
  refine overcount _ B _ F (fun y _ => div_nonneg (pos _ _) (by unfold generationFactor;split <;> positivity)) (fun L y =>
    L.map Cover.forget=y.1 ∧ owners L=y.2.1 ∧ Reentry.Uniform2754.HighSource.keys y.2.1 y.2.2=L.map Cover.Mark.key) ?_ ?_
  · intro L hL
    obtain ⟨len,b,hb,act⟩ := batchSpec (p:=p) v hL
    have short : L.length ≤ 10 := by
      unfold ordered at ord
      rw [if_pos (show p.val ≤35 by omega)] at ord
      omega
    have z := menuCode act (span_le _) (Or.inr (by omega))
    change L.length=d at len
    have allow := eligible v 36 hi (span_le _) short hb act
    rw [len] at z allow
    obtain ⟨route,set,σ,code⟩ := z
    refine ⟨(L.map Cover.forget,owners L,σ),mem_product.mpr ⟨List.mem_toFinset.mpr route,
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨allow,(mem_powersetCard.mp set).2⟩,mem_univ _⟩⟩,⟨rfl,rfl,code⟩,?_⟩
    rw [massPanel (p:=p) v hL ord hi]
  rintro a c y ⟨u,_,z⟩ ⟨w,_,q⟩
  exact uniqueMarks (u.trans w.symm) (z.symm.trans q)

def basketCost (p : Fin 44) (m : Fin 9) (B : Multiset Rates) :=
  ∑ g ∈ templates (span p.val) (m.val+3),
    ((m.val+3).factorial:ℚ)*evaluate B (carrierEnd p g) (m.val+3) 0 0

theorem compileCost (A : Finset (Fin n)) (W : Fin n → Rates) (p : Fin 44) (m : Fin 9) :
    templateCost p m A W = basketCost p m (inventory univ A W) := by
  unfold templateCost basketCost
  dsimp only
  apply sum_congr rfl
  intro g _
  rw [←compiled,family,univ_inter,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [panelPrice]
  rw [panelTally,show univ \ S = Sᶜ by rfl]
  unfold generationFactor
  split <;> field_simp

theorem bill (v : Population k n 35 x) (ord : ordered 35 m) :
    discount v m ≤ basketCost 35 m (cohort 35 m v) := by
  refine le_trans ?_ ((sumRoute (p:=35) v ord (by decide) (panelPriceNN v 35)).trans_eq
    (compileCost _ _ _ _))
  unfold discount
  apply sum_le_sum
  intro L _
  unfold netMass depthOf generationFactor
  rw [show (35:Fin 44).val+1+generation (L.map Cover.forget)-36=generation (L.map Cover.forget) by
    change 36+_ -36=_;omega]
  split
  · exact le_of_eq (by field_simp)
  exact le_rfl
#print axioms bill
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
