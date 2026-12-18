import Uniform2754ChainRepairGapHoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {f : FrameOf} {p : Tapes (Fin n)} {t h R : ℕ} {g a : ℤ}

def align (f : FrameOf) (h : ℕ) (a : ℤ) :=
  if e : ∃ y,f.atSite h y a then (⟨e.choose,f.reverse⟩:FrameOf) else f

theorem newRoots (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024)
    (free : freeRun f p t h R g a) (pos : 0<R) :
    Many.roots (align f h a) p (t+h) (46-(t+h)) R := by
  have get (z : ℤ) (l : 0 ≤ z) (u : z<(R:ℤ)) : f.openSite p t (46-t) h (a+z) := by
    have y := free.2.2 (show a+z∈Ico a (a+R) from mem_Ico.mpr ⟨by omega,by omega⟩)
    obtain ⟨hy,no⟩ := mem_filter.mp y
    obtain ⟨i,j⟩ := mem_Ico.mp hy
    exact (Many.frontier f p t g r h (by omega) (a+z) i j).resolve_left no
  obtain ⟨x,q,_⟩ := get 0 le_rfl (by omega)
  rw [add_zero] at q
  have m : ∃ y,f.atSite h y a := ⟨x,q⟩
  rw [align,dif_pos m]
  intro z l u
  obtain ⟨y,b,e,v⟩ := get z l u
  rw [show 46-(t+h)=46-t-h by omega]
  exact ⟨y,Many.origin f m.choose_spec b,e,v⟩

def subsequent (n R t h : ℕ) :=
  (slotsHere R h).powerset.filter (fun s => need n t h R ≤ ∑ z∈s, 2^(h-z.1))

theorem nextCover (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g)
    (time : t+h ≤ 46) (sites : g*size h ≤ 1024)
    (free : freeRun f p t h R g a) (pos : 0<R) {d : ℕ}
    (endTime : t+h+d ≤ 46) (space : (R:ℤ)*size d ≤ 1024) :
    ∃ S∈subsequent n R (t+h) d,licensed (align f h a) p (t+h) R S := by
  have y := newRoots r hg time sites free pos
  obtain ⟨S,s,e,v⟩ := constrained lo hi (by omega) y (by omega) endTime space
  refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,e.trans ?_⟩,v⟩
  apply sum_le_sum
  intro z m
  have lt := ((slotsMem _).mp (s m)).1
  rw [slotWeight,size,show d-z.1=(d-z.1-1)+1 by omega,pow_succ]
  have cv (i : ℕ) : ((2:ℤ)^i).toNat = (2:ℕ)^i := by exact_mod_cast Int.toNat_natCast ((2:ℕ)^i)
  simp only [size,Nat.add_sub_cancel,cv]
  split <;> omega
#print axioms nextCover
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

