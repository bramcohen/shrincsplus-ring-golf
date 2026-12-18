import Uniform2754ChainLateProofReserveRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {v : Population k n j x} (r : Reserve v)

def Reserve.tag (l u : ℕ) := r.outstanding (oddGap v l u)

theorem Reserve.whereExpensive (b c : ℕ) (date : j = b+c)
    (t : ℚ) (ht : t = 2 ∨ t = 4) :
    univ.filter (fun i => t < r.net i) ⊆
      r.tag b (j+1) ∪ r.tag (b-4) b ∪ r.tag (b-8) (b-4) ∪
        (if c = 0 ∧ t = 2 then r.tag (b-12) (b-8) else ∅) := by
  intro i hi
  have gt := (mem_filter.mp hi).2
  have two : 2 ≤ t := by rcases ht with h|h <;> rw [h] <;> norm_num
  have unpaid := r.unpaid two gt
  obtain ⟨hr,hd,lt,lt'⟩ := v.expensive i t two (gt.trans_le (r.netLE i))
  obtain ⟨lo,up,_⟩ := v.valid i hr
  rcases ht with rfl | rfl
  · have g := tagWindow v b c date 10 (.inr rfl) (mem_filter.mpr ⟨hr,hd,lt⟩)
    by_cases e : c=0 <;> simpa [tag,outstanding,unpaid,e] using g
  · have g := tagWindow v b c date 9 (.inl rfl) (mem_filter.mpr ⟨hr,hd,lt' le_rfl⟩)
    norm_num [tag,outstanding,unpaid] at g ⊢
    exact g

theorem Reserve.windows (b c : ℕ) (date : j = b+c) (hc : c < 4)
    (w X Y Z tx ty tz : ℕ)
    (hw : (v.C ∪ window v b (j+1)).card ≤ w)
    (hx : (window v (b-4) b).card ≤ X)
    (hy : (window v (b-8) (b-4)).card ≤ Y)
    (hz : (window v (b-12) (b-8)).card ≤ Z)
    (cur : (r.tag b (j+1)).card ≤ 1)
    (px : (r.tag (b-4) b).card ≤ tx)
    (py : (r.tag (b-8) (b-4)).card ≤ ty)
    (pz : (r.tag (b-12) (b-8)).card ≤ tz) :
    r.fits (packed n (w+X+Y+if c<2 then Z else 0)
      ((if w>0 then 1 else 0)+tx+ty) (if c=0 then tz else 0)) := by
  have now : (r.tag b (j+1)).card ≤ (if w>0 then 1 else 0) := by
    split
    · exact cur
    · have sub : r.tag b (j+1) ⊆ v.C ∪ window v b (j+1) :=
        (filter_subset _ _).trans ((filter_subset _ _).trans subset_union_right)
      have := card_le_card sub
      omega
  apply r.clamp
  · refine le_trans (card_le_card ?_) (threePlus (dateWindow v b c date hc) hw hx hy ?_)
    · intro i hi
      have e := v.recent i ((mem_filter.mp hi).2.trans_le (r.netLE i))
      simpa only [active,mem_union,mem_filter] using e
    · by_cases e : c < 2 <;> simp [e,hz]
  · simpa using threePlus (r.whereExpensive b c date 4 (.inr rfl)) now px py
      (z:=0) (by simp)
  · refine threePlus (r.whereExpensive b c date 2 (.inl rfl)) now px py ?_
    by_cases e : c=0 <;> simp [e,pz]
#print axioms Reserve.windows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
