import Uniform2754ChainRepairGapIncoming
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
open Paths
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {A : Family n}

def includeRank (A : Ticket → Prop) (V : Vector11 → Prop) (x : Ticket) :=
  A x ∧ V (splitRanks x.2).1

theorem markStable {f : Ticket → Prop} {V : Vector11 → Prop} {p t : ℕ}
    (g : stableUntil k p t f) : stableUntil k p t (includeRank f V) := by
  intro x b u
  refine ⟨g x b u.1,?_⟩
  have e : (draw k (Window.rewriteBits k (t-min 11 (t-p)) x b)).2.1 = (draw k x).2.1 := by
    rw [Window.rewriteBits,Equiv.apply_symm_apply]
  change V ((draw k _).2.1)
  rw [e]
  exact u.2

def viaRank (v : Incoming k n j r A) (d : Plan n k r j i y xs) (V : Fin n → Vector11 → Prop) (eq : d.A=fun a => includeRank (A a) (V a))
    {rates : Fin n → ℚ} (le : ∀ a,GapReceipt.tagRate j v.U v.C v.r v.d a ≤ rates a) : d.Source rates := by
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
    site:=by rw [eq];exact fun a t x h => v.site a (notin a t) x h.1,
    unique:=fun a t => v.unique a (notin a t),
    stable:=by rw [eq];exact fun a t u l h => markStable (v.stable a (notin a t) u l (by omega)),
    untouched:=by
      intro a m
      rw [eq];dsimp only;rw [v.untouched a m]
      exact ⟨fun u => V a (splitRanks u).1,rfl⟩,
    center:=by rw [eq];exact fun a h x p => v.center a h x p.1,
    stay:=by rw [eq];exact fun a t u l h => markStable (v.stay a t u l (by omega)),
    priced:=le,positive:=fun a => (GapReceipt.tagPos _ _ _ _ _ _).trans (le a)}

#print axioms viaRank
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

