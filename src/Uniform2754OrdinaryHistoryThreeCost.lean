import Uniform2754OrdinaryHistoryInjection
import Uniform2754OrdinaryHistoryPermanent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

section
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
def census : List (ℕ × ℕ × ℕ) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,0,3),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,3,0),(1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,2,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0)]

def row (a c lag : ℕ) : List ℕ :=
  census.map fun p => top a c (calendarSlots lag p.1 p.2.1 p.2.2)

theorem fees010 : row 0 1 0 = [1,4,10,12,8,18,24,48,48,128,8,18,24,48,48,128,48,48,128,128] := by decide +kernel
theorem fees011 : row 0 1 1 = [1,3,6,6,8,16,16,48,48,128,8,16,16,48,48,128,48,48,128,128] := by decide +kernel
theorem fees012 : row 0 1 2 = [1,3,6,6,8,16,16,48,48,128,8,16,16,48,48,128,48,48,128,128] := by decide +kernel
theorem fees013 : row 0 1 3 = [1,3,6,6,5,10,10,14,14,16,8,16,16,28,28,32,48,48,64,128] := by decide +kernel
theorem fees100 : row 1 0 0 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees101 : row 1 0 1 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees102 : row 1 0 2 = [1,3,6,6,8,16,16,32,32,128,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees103 : row 1 0 3 = [1,3,6,6,4,8,8,12,12,16,8,16,16,32,32,64,64,64,128,256] := by decide +kernel
theorem fees110 : row 1 1 0 = [1,4,10,12,8,24,32,64,64,256,8,24,32,64,64,256,64,64,256,256] := by decide +kernel
theorem fees111 : row 1 1 1 = [1,3,6,6,8,16,16,64,64,256,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees112 : row 1 1 2 = [1,3,6,6,8,16,16,32,32,128,8,16,16,64,64,256,64,64,256,256] := by decide +kernel
theorem fees113 : row 1 1 3 = [1,3,6,6,6,12,12,16,16,32,8,16,16,32,32,64,64,64,128,256] := by decide +kernel
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
