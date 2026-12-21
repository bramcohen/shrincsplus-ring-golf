import Uniform2754HighSourceOrderedEventOrdEarlyRows
import Uniform2754HighSourceOrderedEventOrdEarlyRoutes

/-! A terminal occurrence has no active children. The local row
constraint therefore forces every used terminal to carry a flag. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint Choice Shape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Row

def final (a : Row) := a.pin.1 = 13 → a.left = false ∧ a.right = false

theorem final_rows {R : ℕ → Slice} {W : Finset Pin} {n t : ℕ} {x c : Site} {z : Shape}
    (ht : t+n ≤ 13) (hz : z ∈ trees n) :
    ∀ a ∈ rows R W n t x c z, final a := by
  induction n generalizing t x c z with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | h
      · intro he
        simp only [pin] at he
        have hn : n = 0 := by omega
        subst n
        cases z with
        | off => exact ⟨rfl,rfl⟩
        | on l r =>
          obtain ⟨hl,hr⟩ := on_mem.mp hz
          simp [trees] at hl hr
          subst l
          subst r
          exact ⟨rfl,rfl⟩
      have hs (b : Bool) : sub z b ∈ trees n := by
        cases z with
        | off => exact off_mem _
        | on l r =>
          obtain ⟨hl,hr⟩ := on_mem.mp hz
          cases b
          · exact hl
          exact hr
      have hn : t+1+n ≤ 13 := by omega
      rcases List.mem_append.mp h with hl | hr
      · exact ih hn (hs false) _ hl
      exact ih hn (hs true) _ hr
    · simp

theorem final_flag {R : ℕ → Slice} {A : Finset Pin} {a : Row}
    (hf : final a) (ho : a.ok R A) (ht : a.pin.1 = 13) (hu : a.used) : a.pin ∈ A := by
  obtain ⟨hl,hr⟩ := hf ht
  simpa [hl,hr,hu] using ho.1.mp hu

end Row
namespace Arm
theorem depth_bound {R : ℕ → Slice} {S : Slice} {a : Arm} (ha : a ∈ arms R S) :
    a.departure + a.depth ≤ 13 := by
  simp only [arms,row,List.mem_append,List.mem_flatMap,List.mem_map,
    mem_toList,mem_range] at ha
  rcases ha with ⟨y,_,rfl⟩ | ⟨j,hj,x,_,c,_,rfl⟩
  · exact le_rfl
  · dsimp; omega

#print axioms depth_bound
end Arm
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
