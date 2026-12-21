import Uniform2754OrderedPartialTest
import Uniform2754OrderedContinuingCell
import Uniform2754OrderedContinuingSplice
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace PartialWord
open Reentry.Paired.Forest
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}
variable {B : ℕ}

variable {w : Path} {a : I → Path} {q r : Ranks I}
    {b : PhysicalRanks.Column} {c : I → PhysicalRanks.Column}

omit [Fintype I] [DecidableEq I] in
theorem firstIndex (le : s ≤ 4*B) (w : Path) (a : I → Path) (q : Ranks I) :
    ∃ t ∈ Icc s (4*B), firstStop s t B w a q := by
  let T := (Icc s (4*B)).filter fun t => t = 4*B ∨ ¬Paired.covered w a q t
  have ne : T.Nonempty := ⟨4*B,mem_filter.mpr ⟨mem_Icc.mpr ⟨le,le_rfl⟩,Or.inl rfl⟩⟩
  obtain ⟨inRange,no⟩ := mem_filter.mp (min'_mem T ne)
  refine ⟨_,inRange,?_,fun h => no.resolve_left (ne_of_lt h)⟩
  intro t lo hi
  by_contra bad
  exact hi.not_ge (min'_le T t (mem_filter.mpr
    ⟨mem_Icc.mpr ⟨lo,hi.le.trans (mem_Icc.mp inRange).2⟩,Or.inr bad⟩))

omit [Fintype I] [DecidableEq I] in
theorem uniqueIndex {t u : ℕ} (ht : t ≤ 4*B) (hu : u ≤ 4*B)
    (lt : s ≤ t) (lu : s ≤ u)
    (h : firstStop s t B w a q) (g : firstStop s u B w a q) : t = u := by
  rcases lt_trichotomy t u with d|d|d
  · exact False.elim (h.2 (d.trans_le hu) (g.1 t lt d))
  · exact d
  exact False.elim (g.2 (d.trans_le ht) (h.1 u lu d))

def tailAt (t B : ℕ) (w : Path) (a : I → Path) (q r : Ranks I)
    (b : PhysicalRanks.Column) (c : I → PhysicalRanks.Column) :=
  (t < 4*B → repairAt t w a b c) ∧
    checkFrom (if t < 4*B then t+1 else t) w a (Paired.Forest.clamp B q r) b c

omit [Fintype I] [DecidableEq I] in
theorem decomposeAt {t : ℕ} (top : 4*B ≤ 44) (lo : s ≤ t) (hi : t ≤ 4*B)
    (pick : firstStop s t B w a q) :
    checkFrom s w a (Paired.Forest.clamp B q r) b c ↔ tailAt t B w a q r b c := by
  constructor
  · intro h
    refine ⟨fun lt => ?_,fun u l e => h.1 u (by split at l <;> omega) e,h.2⟩
    have small := lt.trans_le top
    exact (h.1 t lo small).resolve_right (fun present =>
      pick.2 lt ((beforeBoundary q r small lt).mp present))
  intro h
  refine ⟨?_,h.2.2⟩
  intro u start last
  by_cases small : u < t
  · exact Or.inr ((beforeBoundary q r last (small.trans_le hi)).mpr (pick.1 u start small))
  by_cases strict : t < 4*B
  · by_cases eq : u=t
    · subst u
      exact Or.inl (h.1 strict)
    exact h.2.1 u (by rw [if_pos strict];omega) last
  exact h.2.1 u (by rw [if_neg strict];omega) last
#print axioms decomposeAt
end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
