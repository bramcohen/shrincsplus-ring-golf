import TrioGroupedRate

namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem older (t : Mark) (lo : 11 ≤ t.gap) (hi : t.gap < 44) :
    t.rate ≤ 1/4096 := by
  have a := intervals.2 t.gap hi (by omega)
  rw [if_neg (by omega),if_neg (by omega)] at a
  unfold Mark.rate Mark.cap Mark.L
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact a

theorem olderFirst (t : Mark) (lo : 19 ≤ t.gap) (hi : t.gap < 44) :
    t.firstRate ≤ 1/4096 := by
  have h : ∀ j < 44, 19 ≤ j →
      (((16*2^j+2048)/2049 - (2^j)/2049 : ℕ) : ℚ)/(15*2*(2:ℚ)^j) ≤ 1/4096 := by decide +kernel
  unfold Mark.firstRate Mark.firstCap Mark.L
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h _ hi lo

def firstAligned (o : Fin 16) (y b : ℕ) : Finset Wire :=
  univ.filter fun x => x.val/2^44 ≠ o.val ∧ aligned y (x.val/2%2049) ∧ x.val%2=b

theorem firstCount (o : Fin 16) (y b : ℕ) (hy : y < 2049) :
    (firstAligned o y b).card ≤ 8*((16*2^43+2048)/2049-2^43/2049) := by
  let A := area 0 2049 y
  let f := initial o.val (2^43)
  have count : A.card ≤ 8 := (long 0 2049 y hy).trans (by decide)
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

def foreign (o : Fin 16) (y b : ℕ) (hy : y < 2049) : Event where
  paths := firstAligned o y b
  price := 15/16*(8/4096)
  valid := by
    apply (Nat.cast_le.mpr (firstCount o y b hy)).trans
    decide +kernel

theorem firstPhysical (p : Pattern) (hp : p.same=false) (y b : ℕ) (hy : y < 2049) :
    umean Path (fun v => if realizes v p ∧ terminal v y b then 1 else 0) ≤
      15/16 * (8/4096) := by
  apply le_trans _ (single (foreign p.start y b hy))
  apply umean_mono
  intro v
  split
  · rename_i h
    have a := (toWire h.1).1
    rw [if_neg (by simp [hp])] at a
    have e : wire v ∈ (foreign p.start y b hy).paths :=
      mem_filter.mpr ⟨mem_univ _,a,readTerminal _ _ _ h.2⟩
    rw [ind,if_pos e]
  · exact indNN _ _
#print axioms older
#print axioms olderFirst
#print axioms firstPhysical
end
end Short2755.Primary.Trio.Joint
