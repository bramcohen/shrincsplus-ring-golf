import Uniform2754OrdinaryHistoryInjection
import Uniform2754OrdinaryHistoryFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

def far (s : Fin 3) : ℕ := if s=0 then 0 else 1
def near (s : Fin 3) : ℕ := if s=1 then 0 else 1

theorem shapes (s : Fin 3) : valid (far s) (near s) := by
  fin_cases s <;> norm_num [far,near,valid]

abbrev Names (n : ℕ) := Fin 3 × (Fin 3 ↪ Fin n)

variable {j n : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}

def pins (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) (v : Names n) :=
  let f := firstFrame k r j
  let p := Event.tapes k a
  fullAt j k n a r ∧
    f.marker p (j+1) (far v.1) 0 (v.2 0) ∧
    f.marker p (j+1) 1 1 (v.2 1) ∧
    f.marker p (j+1) (near v.1) (size (near v.1)) (v.2 2)

theorem named (h : shape j 3 k n a r) : ∃ v : Names n,pins j k a r v := by
  obtain ⟨t,x,y,z,⟨l,b,c,u,m⟩,hx,hy,hz,e,f,g⟩ := triplePhysical h
  have sel : ∃ s, far s=x.i ∧ near s=z.i := by
    rcases m with ⟨i,d⟩|⟨i,d⟩|⟨i,d⟩
    · exact ⟨0,i.symm,d.symm⟩
    · exact ⟨1,i.symm,d.symm⟩
    exact ⟨2,i.symm,d.symm⟩
  obtain ⟨s,fs,ns⟩ := sel
  let w : Fin 3 → Fin n := ![x.key,y.key,z.key]
  have inj : Function.Injective w := by
    intro i l p
    fin_cases i <;> fin_cases l
    · rfl
    · exact False.elim (e p)
    · exact False.elim (f p)
    · exact False.elim (e p.symm)
    · rfl
    · exact False.elim (g p)
    · exact False.elim (f p.symm)
    · exact False.elim (g p.symm)
    rfl
  refine ⟨(s,⟨w,inj⟩),t,?_,?_,?_⟩
  · rw [l,←fs] at hx
    exact hx
  · rw [b,c] at hy
    exact hy
  · rw [u,←ns] at hz
    exact hz

theorem namedCost (j : ℕ) (k : Fin 3) (n : ℕ) :
    occurrenceCost (shape j 3) k n ≤
      ∑ v : Names n,avg fun a : Bucket n => Load.unitCap k *
        avg (fun r : Ticket => Masks.ind (pins j k a r v)) := by
  rw [←Partial.sumAvg8]
  apply avgMono
  intro a
  rw [←mul_sum,←Partial.sumAvg8]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro r
  have nn (v) (_ : v ∈ univ) : 0 ≤ Masks.ind (pins j k a r v) := by
    unfold Masks.ind
    split <;> norm_num
  unfold Masks.ind
  split
  · rename_i h
    obtain ⟨v,hv⟩ := named h
    exact le_trans (if_pos hv).symm.le (single_le_sum nn (mem_univ v))
  exact sum_nonneg nn

#print axioms namedCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
