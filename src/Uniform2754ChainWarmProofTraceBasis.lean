import Uniform2754ChainWarmProofTraceShared
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send

namespace Shared
abbrev Label := ℕ × ℕ × Mask × Mask
abbrev Index := ℕ × ℕ × ℕ

def signature (q : ℕ) (d : Fin 4) (e : Ticket) (m v : Mask) : Label :=
  (e.count,(e.cell q d 0).limit,m,v)

def labels (q : ℕ) :=
  range (q+1) ×ˢ range (q+6) ×ˢ (univ : Finset Mask) ×ˢ (univ : Finset Mask)

def cells (q : ℕ) := range (q+1) ×ˢ range (q+1) ×ˢ range (q+1)

def price (q : ℕ) (d : Fin 4) (x : Label) (i : Index) :=
  Ticket.cost q d x.1 x.2.1 x.2.2.1 x.2.2.2 i.1 i.2.1 i.2.2

def payment (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (x : Label) (i : Index) : Eval :=
  fun e m v => if signature q d e m v = x ∧ i.1 ≤ e.count-e.follow ∧
      i.2.1 ≤ q-(e.count+e.arrivals)
    then Sleep.folded e q (Send.endPrice B) v i.1 i.2.1 i.2.2 else 0

def basis (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) :=
  mix (labels q) (fun _ => 1) (fun x => mix (cells q) (price q d x) (payment q d B x))

theorem basisEq (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (e : Ticket) (m v : Mask)
    (he : e.count ≤ q) :
    basis q d B e m v = e.contract q d (Send.endPrice B) m v := by
  have hs : signature q d e m v ∈ labels q := by
    simp only [signature,labels,Ticket.cell,mem_product,mem_range,mem_univ,and_true]
    split <;> omega
  rw [Sleep.reducedEq]
  unfold basis mix
  rw [sum_eq_single_of_mem (signature q d e m v) hs,one_mul]
  · let small := (range (e.count-e.follow+1) ×ˢ range (q-(e.count+e.arrivals)+1) ×ˢ range (q+1))
    have sub : small ⊆ cells q := by
      intro x hx
      simp only [small,cells,mem_product,mem_range] at hx ⊢
      omega
    dsimp only
    rw [←sum_subset sub]
    · simp only [small,sum_product,Sleep.reduced]
      iterate 3
        apply sum_congr rfl
        intro _ h
        rw [mem_range] at h
      simp only [payment, price,signature,eq_self_iff_true,true_and]
      rw [if_pos (by constructor <;> omega)]
    intro i hi hn
    simp only [small,cells,mem_product,mem_range] at hi hn
    simp [payment,show ¬(i.1 ≤ e.count-e.follow ∧ i.2.1 ≤ q-(e.count+e.arrivals)) by omega]
  intro x _ hx
  simp [payment,Ne.symm hx]

theorem collectAgree (q k : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (hs : Send.admissible q s) (f g : Eval)
    (h : ∀ e m v,e.count ≤ q → f e m v = g e m v) :
    Send.collect q k d A s f = Send.collect q k d A s g := by
  simp only [Send.collect,shift,purchase]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro x hx
  simp only [allowed,mem_product,mem_range] at hx
  unfold Send.admissible at hs
  have e : s.base.lit+(x.1+x.2.1+(x.2.2.1+x.2.2.2.1)+x.2.2.2.2) ≤ q := by omega
  let r := sent s (x.1+x.2.1+(x.2.2.1+x.2.2.2.1)+x.2.2.2.2)
    (x.1+x.2.1) x.1 (x.2.2.1+x.2.2.2.1) x.2.2.1
  have eq (j n t a b c : ℕ) (v : Mask) :
      f (receipt q d r j n t a b c) m v = g (receipt q d r j n t a b c) m v := h _ _ _ e
  dsimp [r] at eq
  simp only [eq]

#print axioms basisEq
#print axioms collectAgree

end Shared
end Forward.RoundedRates.Send

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Shared
variable {i : Fin 28}

def compressed (T : Frames i) (d : Fin 4) :=
  ∑ x ∈ labels (i.val+1), ∑ j ∈ cells (i.val+1),
    Send.Shared.price (i.val+1) d x j *
      evaluate T d (payment (i.val+1) d WarmCore.Cube16B8.data x j)

theorem compressedEq (T : Frames i) (d : Fin 4) : jointCost T d = compressed T d := by
  calc
    _ = evaluate T d (basis (i.val+1) d WarmCore.Cube16B8.data) := by
      unfold jointCost evaluate
      apply sum_congr rfl
      intro s hs
      rw [collectAgree _ _ _ _ _ (legal T s hs) (basis _ _ _) 
        (fun e => e.contract (i.val+1) d (Send.endPrice WarmCore.Cube16B8.data))
        (fun e m v he => basisEq _ _ _ e m v he)]
    _ = _ := by
      simp only [basis,evaluateMix,one_mul,compressed]

#print axioms compressedEq
