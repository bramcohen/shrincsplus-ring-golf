import Seven
namespace Short2755.Primary.Trio.Joint
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def pairFlag (i : ℕ) (p : Phys) :=
  flag (256*(i+1)-1) p + flag (256*(i+1)) p
def extra (p : Phys) := ∑ i ∈ range 7, pairFlag i p

theorem flagNN (i : ℕ) (p : Phys) : 0 ≤ pairFlag i p := by
  unfold pairFlag flag
  split_ifs <;> norm_num

theorem bonus (p : Phys) : 0 ≤ extra p := sum_nonneg fun i _ => flagNN i p

theorem extraMean : umean Phys extra ≤ 14/2048 := by
  unfold extra
  rw [umean_sum]
  calc
    _ ≤ ∑ _ ∈ range 7, (1/2048 + 1/2048:ℚ) := by
      apply sum_le_sum
      intro i _
      unfold pairFlag flag
      rw [umean_add]
      exact add_le_add (atom _) (atom _)
    _ = _ := by norm_num

def internal (p : Phys) := seam p%256=0 ∨ (seam p+1)%256=0

theorem splitChild (p : Phys) (h : ¬ exceptional p) :
    0 < seam p ∧ seam p+1 < 2048 := by
  have u : seam p < 2049 := Nat.mod_lt _ (by decide)
  unfold exceptional at h
  omega

theorem split7 (p : Phys) (h : ¬ exceptional p) (g : ¬ internal p)
    (b : Fin 2) :
    0 < (seam p+b.val)%2049 ∧ (seam p+b.val)%2049 < 2048 ∧
      ((seam p+b.val)%2049)%256 ≠ 0 := by
  have u := splitChild p h
  unfold internal at g
  have : b.val = 0 ∨ b.val = 1 := by omega
  rw [Nat.mod_eq_of_lt (show seam p+b.val < 2049 by omega)]
  rcases this with e|e <;> omega

theorem payExtra (p : Phys) (a : ¬ exceptional p) (h : internal p) : 1 ≤ extra p := by
  have u := splitChild p a
  have k : ∃ i ∈ range 7, seam p = 256*(i+1)-1 ∨ seam p = 256*(i+1) := by
    rcases h with e|e
    · exact ⟨seam p/256-1,mem_range.mpr (by omega),by omega⟩
    · exact ⟨(seam p+1)/256-1,mem_range.mpr (by omega),by omega⟩
  obtain ⟨i,hi,he⟩ := k
  apply le_trans _ (single_le_sum (f:=fun j => pairFlag j p) (fun j _ => flagNN j p) hi)
  unfold pairFlag flag
  split_ifs <;> first | omega | norm_num

theorem mixedMean {a c b : ℚ} (ha : 0 ≤ a) (hac : a ≤ c) (hb : 0 ≤ b)
    (f : Phys → ℚ)
    (wrap : ∀ p, exceptional p → f p ≤ b)
    (eight : ∀ p, ¬ exceptional p → internal p → f p ≤ c)
    (seven : ∀ p, ¬ exceptional p → ¬ internal p → f p ≤ a) :
    umean Phys f ≤ (2034/2048)*(a + 3/2048*b) + (14/2048)*(c + 3/2048*b) := by
  have nn := sub_nonneg.mpr hac
  have h (p : Phys) : f p ≤ envelope a b p + extra p * (c-a) := by
    have N := mul_nonneg (bonus p) nn
    unfold envelope
    split
    · rename_i u
      exact (wrap p u).trans (le_add_of_nonneg_right N)
    · rename_i u
      by_cases i : internal p
      · have hh := mul_le_mul_of_nonneg_right (payExtra p u i) nn
        linarith only [eight p u i,hh]
      · exact (seven p u i).trans (le_add_of_nonneg_right N)
  have v := umean_mono h
  rw [umean_add,umean_mul_right] at v
  have z := v.trans (add_le_add (envelopeMean ha hb) (mul_le_mul_of_nonneg_right extraMean nn))
  exact z.trans_eq (by ring)
theorem noLate (d j : ℕ) (hd : 39 ≤ d) (hj : j ≤ 44) :
    j-d-1 < 7 ∧ 43-d < 7 := by omega

theorem lateProjection (p : Pattern) (x : Path) (j y b : ℕ) (hl : p.rest = 2*2^j)
    (init : p.marks = [] → p.same = true)
    (hy : 0 < y ∧ y < 2048) (hj : j < 7) (δ e : ℤ)
    (hd : δ=1 ∨ δ= -1 ∨ δ=2 ∨ δ= -2) (he : -1 ≤ e ∧ e ≤ 1)
    (start : ((finish p.start p.marks:ℤ)-read x (43-j))%2049 = δ%2049)
    (stop : ((read x 43:ℤ)-y)%2049 = e%2049) :
    umean Path (fun v => if realizes v p ∧ terminal v y b then 1 else 0) ≤ 0 := by
  have h := groupedRate p x j y b hl init hy (by omega) δ e hd he start stop
  rwa [fee,if_pos hj,mul_zero] at h

#print axioms lateProjection
#print axioms split7
#print axioms mixedMean
end
end Short2755.Primary.Trio.Joint
