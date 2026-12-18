import Uniform2754ChainLateProofRecover
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

set_option maxRecDepth 12000

def ringSite (w : ℕ) : Site := ⟨w%2049, Nat.mod_lt _ (by decide)⟩

theorem ringStep (w : ℕ) (d : Bool) :
    Alias29.step (ringSite w) d = ringSite (2*w+d.toNat) := by
  apply Fin.ext
  simp only [Alias29.step,ringSite]
  omega

def segment (base len : ℕ) (f : Site → ℚ) :=
  ∑ i ∈ range len, f (ringSite (base+i))

theorem expandSegment (a n : ℕ) (f : Site → ℚ) :
    segment a n (fun s => f (Alias29.step s false) + f (Alias29.step s true)) =
      segment (2*a) (2*n) f := by
  unfold segment
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,sum_range_succ,ih,
      sum_range_succ,sum_range_succ]
    simp only [ringStep,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,
      show 2*(a+n)=2*a+2*n by omega,add_assoc]

def blockEdge (A : Passage) (t : ℕ) (s : Site) (f : Site → ℚ) (d : Bool) :=
  if A t s d then 0 else f (Alias29.step s d)

theorem segmentAdvance (A : Passage) (m t a n : ℕ) :
    2 * segment a n (propagate A (m+1) t) =
      segment (2*a) (2*n) (propagate A m (t+1)) -
        segment a n (fun s => blockEdge A t s (propagate A m (t+1)) false +
          blockEdge A t s (propagate A m (t+1)) true) := by
  rw [← expandSegment]
  unfold segment
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [propagate,avg,Fintype.sum_bool,Fintype.card_bool,blockEdge]
  split_ifs <;> push_cast <;> ring

def visitCount (a n : ℕ) (s : Site) :=
  ((range n).filter fun i => ringSite (a+i) = s).card

theorem sparseSegment (a n : ℕ) (f : Site → ℚ) (S : Finset Site)
    (sparse : ∀ s, s ∉ S → f s = 0) :
    segment a n f = ∑ s ∈ S, (visitCount a n s : ℚ) * f s := by
  refine Eq.trans ?_ (sum_subset (subset_univ S) (fun s _ m => by rw [sparse s m,mul_zero])).symm
  unfold segment
  rw [← sum_fiberwise_of_maps_to (fun i _ => mem_univ (ringSite (a+i)))
    (fun i => f (ringSite (a+i)))]
  apply sum_congr rfl
  intro s _
  calc
    _ = ∑ _i ∈ (range n).filter (fun i => ringSite (a+i)=s), f s := by
      apply sum_congr rfl
      intro i h
      rw [(mem_filter.mp h).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul];rfl

#print axioms segmentAdvance
#print axioms sparseSegment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def gapTo (a : ℕ) (s : Site) := (s.val+2049-a%2049)%2049

theorem visitFormula (a n : ℕ) (s : Site) :
    visitCount a n s = n / 2049 + (if gapTo a s < n % 2049 then 1 else 0) := by
  have eq (i : ℕ) : ringSite (a+i) = s ↔ i%2049 = gapTo a s := by
    rw [Fin.ext_iff]
    unfold ringSite gapTo
    dsimp
    omega
  have lt : gapTo a s < 2049 := Nat.mod_lt _ (by decide)
  unfold visitCount
  rw [← card_range (n / 2049 + (if gapTo a s < n % 2049 then 1 else 0))]
  refine card_bij (fun i _ => i / 2049) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter,mem_range,eq] at hi
    rw [mem_range]
    split <;> omega
  · intro i hi l hl e
    rw [mem_filter,mem_range,eq] at hi hl
    omega
  · intro i hi
    rw [mem_range] at hi
    refine ⟨2049*i+gapTo a s,?_,by omega⟩
    rw [mem_filter,mem_range,eq]
    split at hi <;> omega

def targetsAt (A : Passage) (t : ℕ) (s : Site) :=
  ¬ A t s false ∨ ¬ A t s true

def weightAt (a n : ℕ) (s : Site) : ℚ :=
  ↑(n / 2049 + (if gapTo a s < n % 2049 then 1 else 0))

theorem jump (A : Passage) (m t a n : ℕ) (S : Finset Site)
    (cover : ∀ s, targetsAt A t s → s ∈ S) :
    2 * segment a n (propagate A (m+1) t) =
      segment (2*a) (2*n) (propagate A m (t+1)) -
       ∑ s ∈ S, weightAt a n s *
        (blockEdge A t s (propagate A m (t+1)) false +
          blockEdge A t s (propagate A m (t+1)) true) := by
  rw [segmentAdvance]
  congr 1
  simp only [weightAt,←visitFormula]
  apply sparseSegment
  intro s hs
  have f : A t s false := by by_contra l;exact hs (cover s (Or.inl l))
  have g : A t s true := by by_contra l;exact hs (cover s (Or.inr l))
  simp [blockEdge,f,g]

#print axioms jump
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
