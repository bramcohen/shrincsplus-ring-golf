import Uniform2754ChainOrderedProofStop
import Uniform2754ChainRepairPhysicalReduction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.Return.OrbitBill

def stopHere (j : Fin 44) (m : Fin 9) :=
  (j.val = 32 ∧ m.val + 3 ≤ 8) ∨ (33 ≤ j.val ∧ j.val ≤ 35 ∧ m.val + 3 ≤ 6)

structure Row where
  m : Fin 9
  generation : ℕ
  depth : ℕ
  generationCap : generation ≤ 8
  fair : Ticket → ℚ

def Row.bits (a : Row) := min a.generation (a.depth+1)
def Row.lift (a : Row) (j : Fin 44) (r : Ticket) :=
  if stopHere j a.m then
    if pattern j.val a.depth a.bits r then (2:ℚ)^a.bits * a.fair r else 0
  else (2:ℚ)^a.generation * a.fair r

def Row.bill (a : Row) (j : Fin 44) :=
  (if stopHere j a.m then 1 else (2:ℚ)^a.generation) * avg a.fair

theorem Row.exactBill (a : Row) (j : Fin 44)
    (f : stopHere j a.m → Free j.val a.bits a.fair) :
    avg (a.lift j) = a.bill j := by
  by_cases h : stopHere j a.m
  · have t : j.val+1+a.bits ≤ 46 := by
      have := a.generationCap
      unfold stopHere at h
      unfold bits
      omega
    simp only [lift,bill,h,if_true,one_mul,avg]
    rw [←price j.val a.depth a.bits a.fair t (f h),keep,mul_sum]
    simp [mul_ite]
  unfold lift; simp only [bill,h,if_false,avgTimes]

def event (j : Fin 44) (k : Fin 3) (i : Fin 28) (r : Ticket) :=
  ∑ m : Fin 9, if ordered j m then
    avg (fun b : Bucket (i.val+1) => Masks.ind (completeClass j.val (span j.val)
      (span_le _) m k (i.val+1) b r)) else 0

theorem swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg fun a => f a b) := by
  simp only [avg,←sum_div]
  rw [sum_comm,div_right_comm]

theorem directEvent (j : Fin 44) (k : Fin 3) (i : Fin 28) :
    direct j k i = scale k i * (Load.unitCap k * avg (event j k i)) := by
  unfold direct event
  rw [avgSeries,mul_sum,mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases h : ordered j m
  · simp only [h,if_true,part,OrbitLimits.Suffix.AnyCut.Forest.Physical.piece,occurrenceCost,avgTimes]
    rw [swap]
  simp [h,avg]

theorem directUpper {α : Type} [Fintype α] (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (rows : α → Row)
    (f : ∀ a, stopHere j (rows a).m → Free j.val (rows a).bits (rows a).fair)
    (h : ∀ r, event j k i r ≤ ∑ a, (rows a).lift j r) :
    direct j k i ≤ scale k i * (Load.unitCap k * ∑ a, (rows a).bill j) := by
  rw [directEvent]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common; positivity)
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  simp_rw [←Row.exactBill _ j (f _)]
  rw [←avgSeries (fun r a => (rows a).lift j r)]
  exact div_le_div_of_nonneg_right (sum_le_sum fun r _ => h r) (Nat.cast_nonneg _)
end
noncomputable section
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
