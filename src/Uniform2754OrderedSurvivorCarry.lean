import Uniform2754OrderedSurvivors
import Uniform2754OrderedContinuingPacket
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

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

variable {H : Ticket → Prop}

theorem switchSparse (ex : Exposed k (p.val+1+g) H) :
    Sparse (carry k x p g) blank (batchOf H) (p.val+1+g) ((batchOf H).card:ℚ) := by
  intro V sub e
  apply sparsity ex V sub
  intro a ha b hb
  refine ⟨rfl,fun i lo hi => ?_⟩
  have eq := (e a ha b hb).2 i lo hi
  rw [carryDir _ _ _ _ _ lo,carryDir _ _ _ _ _ lo] at eq
  change Event.turn a i=Event.turn b i
  split at eq
  · simpa using eq
  exact eq

theorem sameSwitch (p : Fin 44) (g : ℕ) (k : Fin 3) (x a b : Ticket) :
    (carry k x p g a).site (p.val+1+g) = (carry k x p g b).site (p.val+1+g) := by
  have pos (y : Ticket) : (firstFrame k x p.val).atSite g
      ((carry k x p g y).site (p.val+1+g)) (size g - Bool.toNat false) :=
    walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
      (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) le_rfl
  exact samePoint (pos a) (pos b)

theorem switchAt {V : Finset Ticket}
    (ex : Exposed k (p.val+1+g) H) (sub : V ⊆ batchOf H)
    (hi : p.val+1+g ≤ 44) (top : p.val+1+l ≤ 44) (short : l ≤ 3)
    (on : ∀ a ∈ V, (carry k x p g a).site (p.val+1+l) = (Event.path k x).site (p.val+1+l)) :
    Sparse (carry k x p g) blank V (p.val+1+l)
      (((batchOf H).card:ℚ) * 2^(g-l) / 2^(l-g)) := by
  have sp := switchSparse (p:=p) (g:=g) (x:=x) ex
  rcases le_total g l with h|h
  · have eq : p.val+1+g+(l-g) = p.val+1+l := by omega
    have u := survivors (l:=l-g) _ sp sub (fun a _ b _ => sameSwitch _ _ _ _ a b)
      (fun a ha b hb => by rw [eq];exact (on a ha).trans (on b hb).symm)
      (by omega) (by omega)
    rw [eq] at u
    rwa [Nat.sub_eq_zero_of_le h,pow_zero,mul_one]
  rw [Nat.sub_eq_zero_of_le h,pow_zero,div_one]
  intro S ss e
  have b := sp S (ss.trans sub) (fun a ha b hb =>
    ⟨rfl,fun j lo last => (e a ha b hb).2 j (by omega) last⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (by positivity : (0:ℚ) ≤ 2^(g-l)))
  rw [mul_assoc,←pow_add,show 44-(p.val+1+g)+(g-l)=44-(p.val+1+l) by omega]
#print axioms switchAt
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
