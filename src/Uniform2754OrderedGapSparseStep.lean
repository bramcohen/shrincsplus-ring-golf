import Uniform2754OrderedGapGross
import Uniform2754OrderedGapSparse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {P : Policy} {X Y : ℕ} {I J L M : Bill}

def sparse (n X r : ℕ) (w : Paired.Window) (S : Finset (Port × ℕ)) : Bill :=
  fun F D =>
    (∑ j ∈ S, Directed.state (Book.rounded (amount w.k X r j.1 j.2) (2^129)) *
      F j.1.1 (Single.scatter w n (w.k+r) j.2 j.1.2)) +
    Directed.bill (gross w.k X r - ∑ j ∈ S, amount w.k X r j.1 j.2) *
      D (min n (w.k+r+w.x+w.y))

theorem Pending.sparse_step (x : Pending n u a m P w X I L) (y : Pending n u a m P w Y J M)
    (S : ℕ → Finset (Port × ℕ)) (hs : ∀ r < m, ∀ j ∈ S r, j.2 ≤ n)
    (lim : w.k+m ≤ 25) (pop : w.k+m ≤ n+1) :
    Step n u a P (fun F D => I F D + J F D)
      (fun F D => (∑ r ∈ range m, sparse n (X+Y) r w (S r) F D) + (L F D + M F D)) := by
  intro F D dn dm cap
  refine (x.advance.add y.advance F D dn dm cap).trans ?_
  dsimp only
  rw [add_add_add_comm]
  refine add_le_add ?_ le_rfl
  unfold delivered
  rw [←sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have h := mem_range.mp hr
  let T : Finset (Port × ℕ) := univ ×ˢ range (n+1)
  let v := fun j : Port × ℕ => amount w.k (X+Y) r j.1 j.2
  let f := fun j : Port × ℕ => F j.1.1 (Single.scatter w n (w.k+r) j.2 j.1.2)
  have sub : S r ⊆ T := by
    intro j hj
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (hs r h j hj))⟩
  have cf (j) (_ : j ∈ T) : 0 ≤ f j ∧ (v j ≠ 0 → f j ≤ D (min n (w.k+r+w.x+w.y))) := by
    refine ⟨(cap _ _).1,fun nz => (cap _ _).2.trans (dm ?_)⟩
    have hj : j.2 ≤ w.k+r := by
      by_contra e
      simp [v,amount,e] at nz
    simp only [Single.scatter,recentCount]
    omega
  have eq : ∀ z d, amount w.k (X+Y) r z d = amount w.k X r z d + amount w.k Y r z d := by
    intro z d
    unfold amount
    split
    · rename_i hd
      exact x.room.join y.room (Book.port_range w.k m r d z.1 z.2 h hd).1
    simp
  have paid := sparse_bound T (S r) sub v (fun j => Book.rounded (v j) (2^129)) f _
    cf (fun j _ => rounded_bound _)
  have total : (∑ j ∈ T, v j) = gross w.k (X+Y) r := by
    rw [gross_eq x.room y.room h lim pop]
    exact sum_product _ _ _
  rw [total] at paid
  refine le_trans (le_of_eq ?_) paid
  unfold T
  rw [sum_product]
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun d _ => ?_
  simp only [v,f,eq,Directed.bill,Nat.cast_add,add_div,add_mul]

#print axioms Pending.sparse_step

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
