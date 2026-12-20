import Uniform2754IncompleteStored

namespace Uniform2754.IncompleteRows
open Finset BlockFold
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

private theorem collect {α : Type} (D : Finset α) (v : α → ℚ≥0) (count : α → ℕ)
    {q : ℕ} (hi : q ≤ 28) (r : ℕ) :
    ∑ x ∈ D, names q (count x) r * v x =
      ∑ h ∈ range 29, names q h r * ∑ x ∈ D, if count x = h then v x else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm (s:=range 29)]
  refine sum_congr rfl fun x _ => ?_
  by_cases m : count x ∈ range 29
  · rw [sum_eq_single_of_mem (count x) m]
    · simp
    intro b _ ne
    simp [Ne.symm ne]
  have z : ¬ count x ≤ q := by rw [mem_range] at m; omega
  rw [show names q (count x) r = 0 by simp [names,z],zero_mul]
  symm
  exact sum_eq_zero fun h mh => by
    have : count x ≠ h := by rintro eq; exact m (eq.symm ▸ mh)
    simp [this]

namespace Counts
open IncompleteBlockFold

def wavePart (R : Roots) (a e r I J : ℕ) : ℚ≥0 :=
  2^(I*a + J*(a-4)) *
    ∑ l ∈ range (r+1), (I.choose (r-l) : ℚ≥0) * J.choose l *
      R.up 8 (1 / 2^((4-a)*l*e))

def byWave (R : Roots) (a e r : ℕ) (bs : List ℕ) (h : ℕ) : ℚ≥0 :=
  ∑ s ∈ states 29, if s.k+s.a+(s.u+s.c+s.d) = h then
    waveWt (wavePart R a e r) s *
      foldVal (fun b => kernel (blocks b)) bs (seed IncompleteSeedForm.virt) s
    else 0

theorem waveCount (R : Roots) {q : ℕ} (hi : q ≤ 28) (a e r : ℕ) (bs : List ℕ) :
    wave R q a e r bs = ∑ h ∈ range 29, names q h r * byWave R a e r bs h := by
  let V := foldVal (fun b => kernel (blocks b)) bs (seed IncompleteSeedForm.virt)
  refine Eq.trans ?_ (collect (states 29) (fun s => waveWt (wavePart R a e r) s * V s)
    (fun s => s.k+s.a+(s.u+s.c+s.d)) hi r)
  unfold wave entry EntryMix
  refine sum_congr rfl fun s _ => ?_
  simp only [waveWt,waveWeight,wavePart,V,mul_assoc]

end Counts

open IncompleteEndFold

def byEnd (R : Roots) (rho : ℕ → ℚ≥0) (b a e r h : ℕ) : ℚ≥0 :=
  let p := price R a e
  if b = 44 then cut44 (fun d m => fee d m / (d.factorial : ℚ≥0)) (p 0) h r
  else foldVal kernel (Stored.stages R rho b a e) (guardSeed (billOf fee) (p (44-b))) ⟨0,h,r⟩

theorem endCount (R : Roots) (rho : ℕ → ℚ≥0) (q b a e r : ℕ) (hr : r ≤ 28) :
    terminal R rho q b a e r = ∑ h ∈ range 29, names q h r * byEnd R rho b a e r h := by
  by_cases h : b = 44
  · simp only [terminal,byEnd,h,if_true]
  simp only [terminal,byEnd,if_neg h,entry,EntryMixVia]
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [if_pos rfl]; rfl
  intro j _ ne; simp [ne]

#print axioms Counts.waveCount
#print axioms endCount
end
end Uniform2754.IncompleteRows
