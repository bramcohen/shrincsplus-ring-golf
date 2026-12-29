import RetainRearProgram2752
import Uniform2754ChainRimStack
import Uniform2754LightMaskList

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
open Reentry.Partial.Flex
open RetainRearFields2752 (positions)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem test (v : ℕ) (d : Fin 4) : d ∈ LightMaskList.maskOf v ↔ v.testBit d.val = true := by
  simp [LightMaskList.maskOf]

theorem first_eq (v : ℕ) (xs : List (Fin 4)) :
    Wide.History2754.firstLoss (fun i => i ∈ LightMaskList.maskOf v) xs =
      (xs.filter (fun i => v.testBit i.val)).head? := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    rw [Wide.History2754.firstLoss,ih]
    cases h : v.testBit d.val <;> simp [test, h]

theorem slots_eq (v : ℕ) :
    menuSlots (fun i => i ∈ LightMaskList.maskOf v) = positions v := by
  unfold menuSlots positions
  apply congrArg (fun f => ([0,1,2,3] : List (Fin 4)).filter f)
  funext d
  simp [test]

theorem positions_mem (v : ℕ) (d : Fin 4) : d ∈ positions v ↔ d ∈ LightMaskList.maskOf v := by
  have full : d ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases d <;> simp
  rw [positions, List.mem_filter, test]
  simp only [full,true_and]

theorem positions_nodup (v : ℕ) : (positions v).Nodup := by
  exact List.Nodup.filter _ (by decide : ([0,1,2,3] : List (Fin 4)).Nodup)

def selectRows (q h v : ℕ) (F : ℕ → List (Fin 4) → Tickets) :=
  let m := LightMaskList.maskOf v
  let tail := F q (menuSlots (fun i => i ∈ m))
  match Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | some i => if 2 ≤ i.val ∧ (∀ j, j ∈ m → j=i) then F h [i] else tail
  | none => tail

theorem select_eq (q h v : ℕ) (F : ℕ → List (Fin 4) → Tickets) :
    selectRows q h v F = F (RetainRearFields2752.count q h (positions v)) (positions v) := by
  simp only [selectRows, slots_eq, first_eq]
  have mem := positions_mem v
  have nd := positions_nodup v
  change (match (positions v).head? with
    | some i => if 2 ≤ i.val ∧ (∀ j, j ∈ LightMaskList.maskOf v → j=i) then F h [i] else F q (positions v)
    | none => F q (positions v)) = _
  cases e : positions v with
  | nil => rfl
  | cons i xs =>
    rw [e] at nd
    simp only [e] at mem
    cases xs with
    | nil =>
      have all : ∀ j, j ∈ LightMaskList.maskOf v → j=i := by
        intro j hj
        simpa using (mem j).mpr hj
      by_cases hi : 2 ≤ i.val
      · simp [RetainRearFields2752.count, hi]
        intro k hk ne
        exact (ne (all k hk)).elim
      · simp [RetainRearFields2752.count, hi]
    | cons j ys =>
      have no : ¬ (∀ k, k ∈ LightMaskList.maskOf v → k=i) := by
        intro a
        have eq := a j ((mem j).mp (by simp))
        exact (List.nodup_cons.mp nd).1 (by simp [eq])
      simp [RetainRearFields2752.count, no]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow.MenuDP.RearCook2752
