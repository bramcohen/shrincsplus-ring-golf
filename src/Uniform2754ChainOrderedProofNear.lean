import Uniform2754ChainOrderedProofDirect
import Uniform2754ChainRepairPhysicalReduction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

theorem finish {h i : ℕ} {x : ℤ} (l : i < h) (r : R h i x = size h)
    (u : x ≤ size i) : x = size i := by
  have t : size h ≤ (2*x+1)*size (h-i-1) := by unfold R at r; omega
  have e : size h = (2*size i)*size (h-i-1) := by
    rw [←show size (i+1) = 2*size i by rw [size_add]; unfold size;ring,←size_add,
        show i+1+(h-i-1)=h by omega]
  rw [e] at t
  have := le_of_mul_le_mul_right t (show 0 < size (h-i-1) by have := size_pos (h-i-1);omega)
  omega

theorem lastRoute {h cap n : ℕ} {g : List Tile} {l r : ℤ} (_c : cap ≤ h) (hn : 0 < n)
    (a : g ∈ routes h cap n l r) :
    g.length=n ∧ ∃ y ∈ g, g.getLast? = some y ∧ y.1 < cap ∧ R h y.1 y.2 = size h := by
  induction n generalizing l r g with
  | zero => omega
  | succ n ih =>
    rw [routes,List.mem_flatMap] at a
    obtain ⟨i,hi,hs⟩ := a
    have z := List.mem_range.mp hi
    split at hs
    · obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hs
      by_cases he : n=0
      · subst n
        rw [routes] at ht
        split at ht
        · have q := List.mem_singleton.mp ht
          subst tail
          exact ⟨rfl,_,List.mem_cons_self,rfl,z,by assumption⟩
        simp at ht
      obtain ⟨u,y,hm,hy,lt,w⟩ := ih (by omega) ht
      refine ⟨by simp [u],y,List.mem_cons_of_mem _ hm,?_,lt,w⟩
      cases tail with
      | nil => simp at hm
      | cons x xs => exact hy
    simp at hs

def generation (g : List Tile) := (g.getLast?.getD (0,0)).1

theorem nearSlot {j : Fin 44} {m : Fin 9} {k : Fin 3} {n : ℕ} {g : List Tile}
    (a : g ∈ filtered k n j.val m) (h : m.val < 8) :
    g.length = m.val+3 ∧ generation g ≤ m.val+1 ∧
    g.getLast? = some (generation g, size (generation g)) := by
  obtain ⟨u,fit,_⟩ := mem_filter.mp a
  rw [OrbitLimits.Suffix.AnyCut.Forest.Physical.choices,if_pos h,Reentry.Uniform2754.HighSource.templates,List.mem_toFinset] at u
  obtain ⟨z,y,hm,hy,hl,hr⟩ := lastRoute (n:=m.val+3) (min_le_left ..) (by omega) u
  have l := (lt_min_iff.mp hl).1
  have p := finish l hr (fit _ hm).2.2
  have w : generation g = y.1 := by simp [generation,hy]
  exact ⟨z,by have := (fit _ hm).1;omega,by rw [w,←p]; exact hy⟩
#print axioms nearSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
