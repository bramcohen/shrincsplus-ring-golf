import LateRate
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem sevenLong (x L y : ℕ) (hy : y < 2049) (h0 : y%256 ≠ 0) :
    (area x L y).card ≤ (L+2048)/2049 * 7 := by
  have h : (area x L y).card ≤ ((range ((L+2048)/2049)) ×ˢ (range 7)).card := by
    apply card_le_card_of_injOn (fun i => (i/2049,index y ((x+i)%2049)))
    · intro i hi
      obtain ⟨hh,p⟩ := mem_filter.mp hi
      unfold aligned at p
      simp only [mem_coe,mem_range,mem_product,index] at hh ⊢
      split <;> omega
    · intro i hi j hj e
      have u : i/2049 = j/2049 ∧ index y ((x+i)%2049) = index y ((x+j)%2049) := Prod.mk.inj e
      have p := (mem_filter.mp hi).2
      have q := (mem_filter.mp hj).2
      unfold aligned at p q
      unfold index at u
      split_ifs at u <;> omega
  rwa [card_product,card_range,card_range] at h

theorem sevenShort (x L y : ℕ) (h0 : y%256 ≠ 0) :
    (area x L y).card ≤ (L+255)/256 := by
  have h : (area x L y).card ≤ (range ((L+255)/256)).card := by
    apply card_le_card_of_injOn (fun i => i/256)
    · intro i hi
      have t : i < L := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (by change i/256 < _; omega)
    · intro i hi j hj e
      have p := (mem_filter.mp hi).2
      have q := (mem_filter.mp hj).2
      unfold aligned at p q
      change i/256=j/256 at e
      have a : ((x+i)%2049)/256 ≤ 7 ∧ ((x+j)%2049)/256 ≤ 7 := by omega
      have b : (x+i)/2049=(x+j)/2049 := by omega
      omega
  rwa [card_range] at h

theorem sevenRate (x y j : ℕ) (hy : y < 2049) (h0 : y%256 ≠ 0) (hj : j < 44) :
    ((area x (2^j) y).card:ℚ)/(2*2^j) ≤
      if j < 7 then 1 else if j=7 then 7*(4/7)/1024 else
      if j < 11 then 7/2048 else 7/4096 := by
  have small : ∀ i < 11, (((2^i+255)/256:ℕ):ℚ)/(2*2^i) ≤
      if i < 7 then 1 else if i=7 then 7*(4/7)/1024 else
      if i < 11 then 7/2048 else 7/4096 := by decide +kernel
  have big : ∀ i < 44, 11 ≤ i → (((2^i+2048)/2049*7:ℕ):ℚ)/(2*2^i) ≤
      if i < 7 then 1 else if i=7 then 7*(4/7)/1024 else
      if i < 11 then 7/2048 else 7/4096 := by decide +kernel
  by_cases h : j < 11
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (sevenShort _ _ _ h0)) (by positivity)).trans (small j h)
  · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (sevenLong _ _ _ hy h0)) (by positivity)).trans (big j hj (by omega))

theorem sevenFirstCount (o : Fin 16) (y b : ℕ) (hy : y < 2049) (h0 : y%256 ≠ 0) :
    (firstAligned o y b).card ≤ 7*((16*2^43+2048)/2049-2^43/2049) := by
  let A := area 0 2049 y
  let f := initial o.val (2^43)
  have count : A.card ≤ 7 := (sevenLong 0 2049 y hy h0).trans (by decide)
  have h : (firstAligned o y b).card ≤ (A.biUnion f).card := by
    apply card_le_card_of_injOn (fun x : Wire => x.val/2)
    · intro x hx
      have u := x.isLt
      have d : x.val/2^44 ≠ o.val := (mem_filter.mp hx).2.1
      have a : aligned y (x.val/2%2049) := (mem_filter.mp hx).2.2.1
      apply mem_biUnion.mpr
      refine ⟨x.val/2%2049,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩,?_⟩
      · simpa only [zero_add,Nat.mod_mod] using a
      · change x.val/2 ∈ initial o.val (2^43) (x.val/2%2049)
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,by rw [zero_add]⟩,?_⟩ <;> omega
    · intro x hx z hz e
      have a : x.val%2=b := (mem_filter.mp hx).2.2.2
      have c : z.val%2=b := (mem_filter.mp hz).2.2.2
      change x.val/2 = z.val/2 at e
      exact Fin.ext (by omega)
  apply (h.trans card_biUnion_le).trans
  calc
    _ ≤ ∑ _ ∈ A, ((16*2^43+2048)/2049-2^43/2049) := by
      apply sum_le_sum
      intro i hi
      exact initialUpper o.isLt (mem_range.mp (mem_filter.mp hi).1) _
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ count

def foreignSeven (o : Fin 16) (y b : ℕ) (hy : y < 2049) (h0 : y%256 ≠ 0) : Event where
  paths := firstAligned o y b
  price := 15/16*(7/4096)
  valid := by
    apply (Nat.cast_le.mpr (sevenFirstCount o y b hy h0)).trans
    decide +kernel

theorem sevenFirstPhysical (p : Pattern) (hp : p.same=false) (y b : ℕ) (hy : y < 2049) (h0 : y%256 ≠ 0) :
    umean Path (fun v => if realizes v p ∧ terminal v y b then 1 else 0) ≤
      15/16 * (7/4096) := by
  apply le_trans _ (single (foreignSeven p.start y b hy h0))
  apply umean_mono
  intro v
  split
  · rename_i h
    have a := (toWire h.1).1
    rw [if_neg (by simp [hp])] at a
    have e : wire v ∈ (foreignSeven p.start y b hy h0).paths :=
      mem_filter.mpr ⟨mem_univ _,a,readTerminal _ _ _ h.2⟩
    rw [ind,if_pos e]
  · exact indNN _ _
#print axioms sevenRate
#print axioms sevenFirstPhysical
end
end Short2755.Primary.Trio.Joint
