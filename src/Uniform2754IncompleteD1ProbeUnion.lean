import Uniform2754IncompleteD1ProbeRoute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem routeUnion {m part : Marks} {h : ℕ} (mem : part ∈ partitionMarks m h)
    (phase k : ℕ) (test : Check) (all : test = .old → h = m.active.length) :
    let z := (routeMarks phase (min k 4) test m part).sort
    let y := m.update k (2^phase) test
    (z.active ++ z.retired).Perm (y.active ++ y.retired) := by
  obtain ⟨hp,len⟩ := List.mem_filter.mp mem
  obtain ⟨perm,full⟩ := splitClass hp
  let x := {part with retired := part.retired ++ m.retired}
  have p : (x.active ++ x.retired).Perm (m.active ++ m.retired) := by
    simpa only [x,List.append_assoc] using perm.append_right m.retired
  have up : let z := x.update k (2^phase) test
            let y := m.update k (2^phase) test
            (z.active ++ z.retired).Perm (y.active ++ y.retired) := by
    by_cases old : test = .old
    · have same : x = m := by
        have size := beq_iff_eq.mp len
        obtain ⟨ha,hr⟩ := full (by rw [←all old]; exact size.ge)
        simp [x,ha,hr]
      simp only [same,List.Perm.refl]
    exact updatePerm p old k (2^phase)
  dsimp only [Marks.sort,routeMarks]
  rw [←updateBucket]
  exact ((List.mergeSort_perm _ _).append (List.mergeSort_perm _ _)).trans up

theorem routeGeneric (r : Row) (t k h : ℕ) (test : Check) (m : Marks)
    (all : test = .old → h = m.active.length) (i : ℕ) (hi : i < 2) :
    routeProbe r t k h test m i =
      (partitionMarks m h).length * probePrice r (t+1) i (m.update k (2^(t%4)) test) := by
  unfold routeProbe pullPrice maskRoutes
  simp only [List.map_map,Function.comp_def]
  have eq := fun part (mem : part ∈ partitionMarks m h) =>
    probeUnion (routeUnion mem (t%4) k test all) r (t+1) i hi
  rw [List.map_congr_left eq]
  generalize partitionMarks m h = xs
  induction xs with
  | nil => simp
  | cons z zs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

#print axioms routeGeneric
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
