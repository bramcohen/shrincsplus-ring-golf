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

def duplicate (i : I) (q : Ranks I) : Ranks (Option I) :=
  (fun t a => a.elim (q.1 t i) (q.1 t),q.2)

omit [Fintype I] in
theorem duplicateAt (i a : I) (q : Ranks I) (b : Fin 11) (old : Bool) :
    (duplicate i q).1 b (reroute i old (some a)) = q.1 b a := by
  by_cases h : a=i
  · subst a
    rw [routeSelf]
    cases old <;> rfl
  rw [routeOther h]
  rfl

omit [Fintype I] in
theorem matching (i a : I) (q : Ranks I) (old : Fin 11 → Bool)
    (u : Ranks I × Vector11) (t : ℕ) (h : t/4 < 11) :
    stripDigits (Paired.Forest.clamp B q u.1).1 a t =
    stripDigits (Paired.Forest.clamp B (duplicate i q)
      (rankEquiv (fun b => reroute i (old b)) u)).1
      (reroute i (old ⟨t/4,h⟩) (some a)) t := by
  by_cases l : t/4 < B
  · simp only [stripDigits,Paths.ordinary,dif_pos h,Paired.Forest.clamp,if_pos l,duplicateAt]
  simpa only [stripDigits,Paths.ordinary,dif_pos h,Paired.Forest.clamp,if_neg l] using
    rank_eq (fun b => reroute i (old b)) u a t h

def required (s B : ℕ) (w : Path) (a : I → Path) (q r : Ranks I) :=
  future s w a (Paired.Forest.clamp B q r)

#print axioms matching
end PartialWord
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
