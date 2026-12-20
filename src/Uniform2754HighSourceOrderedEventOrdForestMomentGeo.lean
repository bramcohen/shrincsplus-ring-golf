import Uniform2754HighSourceOrderedEventOrdForestMomentBackground
import Uniform2754HighSourceOrderedEventOrdForestMomentEmpty
import Uniform2754HighSourceOrderedEventOrdForestMomentChain
import Uniform2754HighSourceOrderedEventOrdForestSchedule

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
open Finset RunChain ForestCert ForestMass
open Input (K lam)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem bounds : ∀ i : Fin 15, 0 ≤ (row i).u ∧ (row i).u ≤ 17256/100000 ∧
    0 ≤ (row i).v ∧ (row i).v ≤ 3 ∧ 1 ≤ K i.succ ∧ K i.succ ≤ 6 ∧ 1 ≤ lam i.succ := by
  decide +kernel

theorem entry : K 0 ≤ kapF 20 ∧ K 0 ≤ 6 ∧ lam 0 ≤ 6 := by decide +kernel

variable (h : Bool) (path : ℕ → Site) (hp : ∀ s, path (s+1) = Short2755.Primary.RootGame.Alias29.step (path s) ((ForestCert.rows h).bits s))
local notation "b" => Rows.bits (ForestCert.rows h)

def center (t : ℕ) := cc (rt path b (t-1))
def zone (t : ℕ) := window (center h path t + 1023) 4

include hp in
theorem shift_zone {t : ℕ} (ht : 1 ≤ t) (y : Coord) (hy : y ∈ zone h path t) :
    y - cc (path t) ∈ window (winCC h t + 1023) 4 := by
  obtain ⟨i,hi,rfl⟩ := mem_window.mp hy
  refine mem_window.mpr ⟨i,hi,?_⟩
  unfold center winCC
  rw [← off_rt path b hp ht]
  unfold off cc
  ring

theorem root_image {s : ℕ} (lo : 1 ≤ s) (hi : s ≤ 45) :
    (kids (fullRoots path b s)).image cc ⊆ Date.pair (2*center h path s-2) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨y,hy,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos ⟨lo,hi⟩,mem_singleton] at hy
  rw [hy,cc_step]
  simp only [center,Date.pair,mem_insert,mem_singleton]
  cases j
  · right; simp
  · left; simp

private theorem geometry (z : Site) (r u : Bool) :
    Date.Aligned (2*cc (Short2755.Primary.RootGame.Alias29.step z (!r))-2) (cc (Short2755.Primary.RootGame.Alias29.step (Short2755.Primary.RootGame.Alias29.step z r) (!u))) := by
  simp only [Date.Aligned,cc_step]
  cases r <;> cases u <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,
    Bool.toNat_false,Nat.cast_one,Nat.cast_zero]
  · exact ⟨⟨1027,by decide,by decide,by push_cast; ring⟩,
      ⟨1028,by decide,by decide,by push_cast; ring⟩,
      ⟨1029,by decide,by decide,by push_cast; ring⟩,
      ⟨1030,by decide,by decide,by push_cast; ring⟩⟩
  · exact ⟨⟨1029,by decide,by decide,by push_cast; ring⟩,
      ⟨1030,by decide,by decide,by push_cast; ring⟩,
      ⟨1031,by decide,by decide,by push_cast; ring⟩,
      ⟨1032,by decide,by decide,by push_cast; ring⟩⟩
  · exact ⟨⟨1019,by decide,by decide,by push_cast; ring⟩,
      ⟨1020,by decide,by decide,by push_cast; ring⟩,
      ⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩⟩
  · exact ⟨⟨1021,by decide,by decide,by push_cast; ring⟩,
      ⟨1022,by decide,by decide,by push_cast; ring⟩,
      ⟨1023,by decide,by decide,by push_cast; ring⟩,
      ⟨1024,by decide,by decide,by push_cast; ring⟩⟩

include hp in
theorem alignment {s : ℕ} (lo : 1 ≤ s) :
    Date.Aligned (2*center h path s-2) (center h path (s+1)) := by
  obtain _|s := s
  · omega
  simp only [center,Nat.add_sub_cancel,rt]
  rw [hp s]
  exact geometry _ _ _

#print axioms alignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment
