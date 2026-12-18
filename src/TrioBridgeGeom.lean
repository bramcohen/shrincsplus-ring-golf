import TrioWindowTransfer
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
def supplies (x y : ℕ) := flippedEnd x = y%2049 ∨ flippedEnd x = flippedEnd y
def close (x y : ℕ) := x%2049=y%2049 ∨ x%2049=(y+1024)%2049 ∨ x%2049=(y+1025)%2049
def displacements : Finset ℕ := ({1,2,2047,2048} ×ˢ ({0,1024,1025}:Finset ℕ)).image
   fun v : ℕ × ℕ => (v.1+v.2)%2049
theorem few : displacements.card ≤ 12 := by decide +kernel
def nearby (u v : ℕ) := ∃ d ∈ displacements, u%2049=(v+d)%2049

private theorem offsetSmall (x y : ℕ) (h : supplies x y) (ne : x%2049 ≠ y%2049) :
    ∃ t ∈ ({1,2,2047,2048}:Finset ℕ), y%2049=(x+t)%2049 := by
  have flip (n : ℕ) : ∃ t ∈ ({1,2048}:Finset ℕ), flippedEnd n=(n+t)%2049 := by
    unfold flippedEnd
    rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
    · exact ⟨1,by simp,by omega⟩
    exact ⟨2048,by simp,by omega⟩
  obtain ⟨t,ht,et⟩ := flip x
  obtain ⟨w,hw,ew⟩ := flip y
  rcases h with h|h
  · exact ⟨t,by simp only [mem_insert,mem_singleton] at ht ⊢; tauto,h.symm.trans et⟩
  have wt : (t+(2049-w))%2049 ∈ ({0,1,2,2047,2048}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at ht hw
    rcases ht with rfl|rfl <;> rcases hw with rfl|rfl <;> decide
  have eq : y%2049=(x+(t+(2049-w))%2049)%2049 := by
    rw [Nat.add_mod_mod,←Nat.add_assoc,←Nat.mod_add_mod (x+t),←et,h,ew,Nat.mod_add_mod]
    have : w ≤ 2049 := by simp at hw; omega
    rw [Nat.add_assoc,Nat.add_sub_of_le this,Nat.add_mod_right]
  simp only [mem_insert] at wt
  rcases wt with z|rest
  · rw [z,Nat.add_zero] at eq
    exact absurd eq.symm ne
  exact ⟨_,by simpa only [mem_insert] using rest,eq⟩

theorem witnessNear (x u v : ℕ) (a : supplies x u) (h : x%2049≠u%2049) (b : close x v) :
    u%2049 ≠ v%2049 ∧ nearby u v := by
  obtain ⟨t,ht,e⟩ := offsetSmall x u a h
  have base : ∃ w ∈ ({0,1024,1025}:Finset ℕ), x%2049 = (v+w)%2049 := by
    rcases b with b|b|b
    · exact ⟨0,by simp,by simpa using b⟩
    · exact ⟨1024,by simp,b⟩
    exact ⟨1025,by simp,b⟩
  obtain ⟨w,hw,ew⟩ := base
  have ed : u%2049=(v+(t+w)%2049)%2049 := by
    rw [e,←Nat.mod_add_mod x 2049 t,ew,Nat.mod_add_mod,Nat.add_mod_mod]
    rw [show v+w+t=v+(t+w) by omega]
  have mem : (t+w)%2049 ∈ displacements := mem_image.mpr ⟨(t,w),mem_product.mpr ⟨ht,hw⟩,rfl⟩
  refine ⟨?_,⟨_,mem,ed⟩⟩
  have nz : (t+w)%2049 ≠ 0 := by
    intro zero
    exact (show 0 ∉ displacements by decide +kernel) (zero ▸ mem)
  intro hu
  have cancel (a z : ℕ) (hn : z<2049) (eq : a%2049=(a+z)%2049) : z=0 := by omega
  exact nz (cancel v _ (Nat.mod_lt _ (by decide)) (hu.symm.trans ed))

theorem successor (x y : ℕ) (h : supplies x y) : close (x/2) (y/2) := by
  let a := x/2%2049
  let b := y/2%2049
  have ha : a<2049 := Nat.mod_lt _ (by decide)
  have hb : b<2049 := Nat.mod_lt _ (by decide)
  have e (n : ℕ) (z : ℕ) : (2*(n%2049)+z)%2049=(2*n+z)%2049 := by
    rw [←Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
  have hit : (2*a+(1-x%2))%2049=2*b%2049 ∨ (2*a+(1-x%2))%2049=(2*b+1)%2049 := by
    unfold a b
    rw [e,e,Nat.mul_mod_mod]
    unfold supplies flippedEnd at h
    rcases h with h|h
    · rw [h]
      rcases (show y%2=0 ∨ y%2=1 by omega) with hy|hy
      · exact Or.inl (congrArg (fun n => n%2049) (show y=2*(y/2) by omega))
      exact Or.inr (congrArg (fun n => n%2049) (show y=2*(y/2)+1 by omega))
    rw [h]
    rcases (show y%2=0 ∨ y%2=1 by omega) with hy|hy <;> simp [hy]
  let t := 8*(x%2)
  have eq : t/8=x%2 := by unfold t; omega
  rw [←eq] at hit
  obtain ⟨k,hk,he⟩ := inWindow a b t ha hb (by unfold t; omega) hit
  have goal : a=b ∨ a=(b+1024)%2049 ∨ a=(b+1025)%2049 := by
    unfold decode at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> grind
  unfold close
  simpa only [a,b,Nat.mod_add_mod] using goal
#print axioms witnessNear
#print axioms successor
end Window
end
end Short2755.Primary.TrioCross
