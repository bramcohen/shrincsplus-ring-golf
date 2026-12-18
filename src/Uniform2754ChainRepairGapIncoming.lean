import Uniform2754HighSourceCoarse
import Uniform2754ChainRepairGapSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {A : Family n}

theorem floorRate (v : Incoming k n j x A) (a : Fin n) : 1 ≤ v.rate a := by
  unfold Incoming.rate baseRate baseFee priorFee
  dsimp only
  split_ifs <;> norm_num

def viaTagged (v : Incoming k n j r A) (d : Plan n k r j i y xs) (eq : d.A=A)
    {rates : Fin n → ℚ} (le : ∀ a,GapReceipt.tagRate j v.U v.C v.r v.d a ≤ rates a) : d.Source rates := by
  subst A
  have hj := d.early
  let R := (v.U∪v.C)ᶜ
  have notin : ∀ a∈R,a∉v.U∪v.C := fun _ h => mem_compl.mp h
  exact {
    R:=R,U:=v.U,C:=v.C,time:=v.r,offset:=v.d,inner:=v.inner,
    full:=by intro a;unfold R;simp only [mem_union,mem_compl];tauto,
    left:=disjoint_left.mpr fun a m t => notin a t (mem_union_left _ m),
    right:=disjoint_left.mpr fun a m e => (mem_union.mp e).elim
      (fun t => notin a t (mem_union_right _ m)) (disjoint_left.mp v.separate m),
    valid:=fun a t => v.valid a (notin a t),
    site:=fun a t => v.site a (notin a t),
    unique:=fun a t => v.unique a (notin a t),
    stable:=fun a t u l h => v.stable a (notin a t) u l (by omega),
    untouched:=by
      intro a m
      rw [v.untouched a m]
      exact GapReceipt.separateTrue _ _,
    center:=v.center,
    stay:=fun a t u l h => v.stay a t u l (by omega),
    priced:=le,positive:=fun a => (GapReceipt.tagPos _ _ _ _ _ _).trans (le a)}
def via (v : Incoming k n j r A) (d : Plan n k r j i y xs) (eq : d.A=A)
    {rates : Fin n → ℚ} (le : ∀ a,v.rate a ≤ rates a) : d.Source rates :=
  viaTagged v d eq fun a => (GapReceipt.tagLe _ _ _ _ _ _).trans (le a)
#print axioms via
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

