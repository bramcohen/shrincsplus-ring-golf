import Uniform2754ChainLateProofEdges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def backwardTable (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ) :
    ℕ → Bool → ℚ
  | 0, _ => 1
  | t+1, u =>
    let b : Fin 11 := ⟨10-t,by omega⟩
    ∑ d ∈ A b u, w b d * backwardTable A w t (Reentry.Paired.pending d)

def table (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (b : ℕ) (u : Bool) := backwardTable A w (11-b) u

theorem tableStep (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (b : Fin 11) (u : Bool) :
    table A w b.val u = ∑ d ∈ A b u, w b d *
      table A w (b.val+1) (Reentry.Paired.pending d) := by
  unfold table
  rw [show 11-b.val = 11-(b.val+1)+1 by omega,backwardTable]
  simp only [show (⟨10-(11-(b.val+1)),by omega⟩ : Fin 11) = b by ext; simp; omega]

theorem tableProduct (A : Fin 11 → Bool → Finset Mask) (w : Fin 11 → Mask → ℚ)
    (nn : ∀ b d, 0 ≤ w b d) (c : Fin 11 → ℚ) (cn : ∀ b, 0 ≤ c b)
    (bound : ∀ b u, ∑ d ∈ A b u, w b d ≤ c b) (t b : ℕ) (h : b+t=11) (u : Bool) :
    table A w b u ≤ ∏ i ∈ univ.filter (fun i : Fin 11 => b ≤ i.val), c i := by
  induction t generalizing b u with
  | zero =>
    have e : b=11 := by omega
    subst b
    have empty : univ.filter (fun i : Fin 11 => 11 ≤ i.val) = ∅ := by
      ext i
      simp [i.isLt]
    rw [empty,prod_empty]
    exact le_rfl
  | succ t ih =>
    let i : Fin 11 := ⟨b,by omega⟩
    have hset : univ.filter (fun a : Fin 11 => b ≤ a.val) =
        insert i (univ.filter (fun a : Fin 11 => b+1 ≤ a.val)) := by
      ext a
      simp only [i,mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
      omega
    rw [hset,prod_insert (by simp [i])]
    change table A w i.val u ≤ _
    rw [tableStep]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (bound i u) (prod_nonneg fun a _ => cn a))
    rw [sum_mul]
    exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (ih (b+1) (by omega) _) (nn i d)

theorem tableBounds (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ)
    (r : Fin n → ℕ) (q : Fin 11 → Fin n → Choice) :
    let v := table (edges k x y j r) (oneSlotCost j q) 0 false
    jointPrice k x y j r q ≤ v ∧ v ≤ rankCost j q (pairedMasks k x y j r) := by
  constructor
  · exact twoState k x y j r q (table _ _) (fun _ => le_rfl)
      (fun b u => (tableStep _ _ b u).ge)
  · let c := fun b : Fin 11 => if 4*b.val ≤ j then
        ∑ m ∈ pairedMasks k x y j r b, Single.digitCost b (j-4*b.val) m (q b) else 1
    have nn (b : Fin 11) (m : Mask) (h : 4*b.val ≤ j) :
        0 ≤ Single.digitCost b (j-4*b.val) m (q b) := by
      simpa only [oneSlotCost,h,if_true] using slotNN j q b m
    have cn (b) : 0 ≤ c b := by
      unfold c
      split
      · rename_i h
        exact sum_nonneg fun m _ => nn b m h
      · exact zero_le_one
    have up (b : Fin 11) (u) : ∑ m ∈ edges k x y j r b u, oneSlotCost j q b m ≤ c b := by
      by_cases h : 4*b.val ≤ j
      · simp only [c,oneSlotCost,h,if_true]
        exact sum_le_sum_of_subset_of_nonneg (fun _ e => (edgeSupport e).1) (fun m _ _ => nn b m h)
      · have sub : edges k x y j r b u ⊆ ({∅} : Finset Mask) := by
          intro d m
          obtain ⟨a,_,rfl⟩ := mem_image.mp m
          apply mem_singleton.mpr
          ext i
          simp only [doubles,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
          rintro ⟨lt,_⟩
          omega
        have z := sum_le_sum_of_subset_of_nonneg sub (fun m _ _ => slotNN j q b m)
        simpa only [sum_singleton,oneSlotCost,h,if_false,c] using z
    simpa only [rankCost,Nat.zero_le,filter_true,c] using
      tableProduct _ _ (slotNN j q) c cn up 11 0 rfl false
#print axioms tableBounds
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
