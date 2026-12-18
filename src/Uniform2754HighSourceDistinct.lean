import Uniform2754HighSourceCollapse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable (k : Fin 3) (x y : Ticket) {i : ℕ}

theorem depDiff (j : Fin i) (d : Bool) (m : track k x i (some (some (j,d))) y) :
    (Event.path k y).site (j.val+1) ≠ (Event.path k x).site (j.val+1) := by
  intro e
  have q := m.2
  rw [e] at q
  have h := (releaseFrame (Event.path k x) i (j.val+1)).zeroSite
  have s : ((if d then 1 else -1 : ℤ) % 2049) = (0:ℤ)%2049 := Eq.trans q.symm h
  cases d <;> norm_num at s

theorem sameOrigin (m : Mode i) (q : track k x i m y) (h : m≠none) :
    Event.owner k y=Event.owner k x := by
  apply Fin.ext
  rcases m with _|(_|⟨j,b⟩)
  · contradiction
  · exact congrArg (@Fin.val 2049) (q.1 0 (by omega))
  exact congrArg (@Fin.val 2049) (q.1 0 (by omega))

theorem trackUnique {l m : Mode i} (a : track k x i l y) (b : track k x i m y) : l=m := by
  by_cases u : l=none
  · subst l
    by_contra v
    exact a (sameOrigin k x y m b (Ne.symm v))
  by_cases v : m=none
  · subst m
    exact (b (sameOrigin k x y l a u)).elim
  rcases l with _|(_|⟨j,d⟩) <;> rcases m with _|(_|⟨z,e⟩) <;> try contradiction
  · rfl
  · exact (depDiff k x y z e b (a.1 _ (by omega))).elim
  · exact (depDiff k x y j d a (b.1 _ (by omega))).elim
  have eq : j=z := by
    rcases lt_trichotomy j.val z.val with l|l|l
    · exact (depDiff k x y j d a (b.1 _ (by omega))).elim
    · exact Fin.ext l
    exact (depDiff k x y z e b (a.1 _ (by omega))).elim
  subst z
  have s : ((if d then 1 else -1 : ℤ)%2049)=((if e then 1 else -1 : ℤ)%2049) :=
    Eq.trans a.2.symm b.2
  cases d <;> cases e <;> norm_num at s <;> rfl

def cutoff (i : ℕ) := i-i%4-(if i%4≥2 then 8 else 12)
theorem cutoffLe (i : ℕ) : cutoff i ≤ i := by unfold cutoff;split <;> omega

theorem feeBound (m : Mode i) (a : track k x i m y) :
    multiplier i m ≤ 1 + Masks.ind (follows k x y (cutoff i)) := by
  rcases m with _|(_|⟨j,b⟩)
  · simp [multiplier,Masks.ind]
    split <;> norm_num
  · have z : follows k x y (cutoff i) :=
      fun u h => a.1 u (h.trans ((cutoffLe i).trans (Nat.le_succ _)))
    norm_num [multiplier,Masks.ind,z]
  have p : priorFee (gap (some (some (j,b))))=1 := by cases b <;> simp [gap,priorFee]
  by_cases h : j.val+1≤cutoff i
  · have f : baseFee (i+1) (time (some (some (j,b))))=1 := by
      simp only [baseFee,time,Nat.add_sub_cancel]
      unfold cutoff at h
      split_ifs at * <;> omega
    simp [multiplier,p,f,Masks.ind]
    split <;> norm_num
  have z : follows k x y (cutoff i) := fun u l => a.1 u (by omega)
  have f : baseFee (i+1) (time (some (some (j,b))))≤2 := by
    unfold baseFee;dsimp;split <;> decide
  simp [multiplier,p,Masks.ind,z]
  exact_mod_cast f
#print axioms trackUnique
#print axioms feeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
