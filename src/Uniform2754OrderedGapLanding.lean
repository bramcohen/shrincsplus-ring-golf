import Uniform2754OrderedGapTranspose
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {T : Finset Paired.Window} {t : Paired.Window → ℕ → ℕ}

def recover (v : Bool × Paired.Window) : Position Paired.Window Port :=
  ⟨{ v.2 with k := 0, x := v.2.x+v.2.k, tx := 0 },
    (v.1,decide (v.2.tx = 2)),v.2.k⟩

theorem recover_landed
    (normal : ∀ q ∈ T, q.k = 0 ∧ q.tx = 0)
    (j) (hj : j ∈ (landed T t).keys) :
    recover ((landed T t).label j) = j := by
  rcases j with ⟨⟨k,x,y,z,tx,ty,tz⟩,⟨seen,hit⟩,d⟩
  obtain ⟨hq,hd⟩ := mem_sigma.mp hj
  obtain ⟨a,b⟩ := normal _ hq
  change k = 0 at a
  change tx = 0 at b
  have e : d ≤ x := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hd).2)
  subst k tx
  cases hit <;> simp [recover,landed,arrive,Nat.sub_add_cancel e]

theorem landed_fits {α : Type} (Y : Sheet α) (f : Position Paired.Window Port → α)
    (normal : ∀ q ∈ T, q.k = 0 ∧ q.tx = 0)
    (lookup : ∀ j ∈ (landed T t).active, f j ∈ Y.keys ∧
      (landed T t).label j = Y.label (f j) ∧ (landed T t).count j ≤ Y.count (f j)) :
    Sheet.Fits (landed T t) Y f := by
  refine ⟨fun j hj => (lookup j hj).1,?_,fun j hj => (lookup j hj).2.1,
    fun j hj => (lookup j hj).2.2⟩
  intro j hj k hk h
  have e := (lookup j hj).2.1.trans ((congrArg Y.label h).trans (lookup k hk).2.1.symm)
  exact (recover_landed normal j (mem_filter.mp hj).1).symm.trans
    ((congrArg recover e).trans (recover_landed normal k (mem_filter.mp hk).1))

#print axioms landed_fits

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
