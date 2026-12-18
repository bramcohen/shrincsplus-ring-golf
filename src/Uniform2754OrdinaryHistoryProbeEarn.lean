import Uniform2754OrdinaryHistoryProbeLocal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool)
theorem validOne (hj : j<44) (q : Probe) (h : selected j b q) :
    ∀ z ∈ compileProbe k j r q,allowedAtom z := by
  intro z hz
  exact validBatch k j r b {q} hj (fun t ht => by rw [mem_singleton.mp ht];exact h)
    _ (mem_biUnion.mpr ⟨q,mem_insert_of_mem (mem_singleton_self _),hz⟩)

theorem testBoost (hj : j<44) (q : Probe) (h : selected j b q) (w : ℚ) (hw : 1 ≤ w)
    (a : Ticket) :
    (if probe k j r a q then w else 1) ≤ (smooth k r (compileProbe k j r q) w).amount k a := by
  let D := compileProbe k j r q
  let y : Fin 11 → ℚ := fun i => if passesBlock k r D a i then 1 else w
  let z : ℚ := if endSafe k r D (Event.terminal k a) then 1 else w
  have low (i) : 1 ≤ y i := by unfold y;split <;> first | exact le_rfl | exact hw
  have up : 1 ≤ z := by unfold z;split <;> first | exact le_rfl | exact hw
  have pp : 1 ≤ ∏ i,y i := one_le_prod (fun i _ => low i)
  rw [smoothAmount]
  change _ ≤ (∏ i,y i)*z
  split
  · rename_i e
    by_cases l : endSafe k r D (Event.terminal k a)
    · have u : ¬∀ i,passesBlock k r D a i := by
        intro g
        obtain ⟨m,p,f⟩ := (probeHit k j r a q).mp e
        exact (smoothIff k r D j a (validOne k j r b hj q h)).mp ⟨g,l⟩ m p f
      obtain ⟨i,hi⟩ := not_forall.mp u
      apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans pp) up)
      rw [←mul_prod_erase _ y (mem_univ i),show y i=w by simp [y,hi]]
      exact le_mul_of_one_le_right (zero_le_one.trans hw) (one_le_prod fun t _ => low _)
    rw [show z=w by simp [z,l]]
    exact le_mul_of_one_le_left (zero_le_one.trans hw) pp
  exact one_le_mul_of_one_le_of_one_le pp up

def Factors.family (U : Finset Probe) (F : Probe → Factors) : Factors where
  block i x v z := ∏ q ∈ U,(F q).block i x v z
  last x y := ∏ q ∈ U,(F q).last x y

theorem Factors.familyEq (U : Finset Probe) (F : Probe → Factors) (a : Ticket) :
    (Factors.family U F).amount k a = ∏ q ∈ U,(F q).amount k a := by
  unfold Factors.amount Factors.factorsAt Factors.family
  dsimp only
  rw [prod_mul_distrib,prod_comm]

#print axioms testBoost
#print axioms Factors.familyEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
