import Uniform2754IncompletePrefixStopCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {i : ℕ} {x : Ticket} {y b : Bucket q}

theorem releaseCenter (P : Stopped.Plan k i x b) (hi : i < 44)
    (hy : Uniform2754.HighSource.history P.box y) (a : Fin q) :
    a ∈ (P.incoming hi).C ↔ P.stop a = i+1 ∧
      (Event.path k (y a)).site (i+1) = (Event.path k x).site (i+1) := by
  constructor
  · intro h
    have eq : (Event.path k (b a)).site (i+1) = (Event.path k x).site (i+1) :=
      (mem_filter.mp h).2
    exact ⟨le_antisymm (P.bound a) (P.keeps (Or.inl ⟨i,le_rfl,rfl,Or.inl eq⟩)),
      (P.incoming hi).center a h _ (hy a)⟩
  rintro ⟨e,h⟩
  have v := hy a
  rw [Stopped.Plan.box,if_neg (by omega : P.stop a ≠ 0)] at v
  exact mem_filter.mpr ⟨mem_univ _,(v.1 _ e.ge).symm.trans h⟩

theorem releaseDelta (P : Stopped.Plan k i x b) (hi : i < 44)
    (hy : Uniform2754.HighSource.history P.box y) (a : Fin q) :
    if P.stop a = 0 then (P.incoming hi).d a = 0 else
      -4 ≤ (P.incoming hi).d a ∧ (P.incoming hi).d a ≤ 4 ∧
        Stopped.pin (Event.path k (y a)) (Event.path k x) i (P.stop a) ((P.incoming hi).d a) := by
  split
  · rename_i h
    simp [Stopped.Plan.incoming,h]
  rename_i h
  have v := hy a
  rw [Stopped.Plan.box,if_neg h] at v
  have spec : -4 ≤ (P.incoming hi).d a ∧ (P.incoming hi).d a ≤ 4 ∧
      Stopped.pin (Event.path k (b a)) (Event.path k x) i (P.stop a) ((P.incoming hi).d a) := by
    simp only [Stopped.Plan.incoming,dif_neg h]
    exact (P.near a h).choose_spec
  unfold Stopped.pin
  rw [v.1 _ le_rfl]
  exact spec

#print axioms releaseCenter
#print axioms releaseDelta
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
