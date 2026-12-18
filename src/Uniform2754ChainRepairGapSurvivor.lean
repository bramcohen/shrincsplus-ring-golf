import Uniform2754ChainRepairGapFinishCore
import Uniform2754ChainRepairGapStage
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Paired.Forest
variable {k : Fin 3} {z x y : Core k} {b c : ℕ} {A S T : Finset (Core k)} {M : ℚ}
    {r : Choice} {g : Status}

def followsOn (b c : ℕ) (z x : Core k) :=
  (routeOf k x).site (4*b+c+1)=(routeOf k z).site (4*b+c+1)

def copied (b c : ℕ) (z x : Core k) := finishCore (4*b+c+1) (4*b+4) z x

def survives (b c : ℕ) (z x : Core k) (r : Choice) :=
  followsOn b c z x ∧ Choice.Matches (routeOf k (copied b c z x)) (routeOf k z) (4*b) r

def lifted (b c : ℕ) (z : Core k) (A : Finset (Core k)) (r : Choice) :=
  A.filter fun x => survives b c z x r

theorem survivesStable (h : Prefix (4*b+c+1) (routeOf k x) (routeOf k y))
    (p : survives b c z x r) : survives b c z y r := by
  refine ⟨(h.1 _ le_rfl).symm.trans p.1, sameRun p.2 ?_⟩
  have limit : r.shape.finalBit ≤ 4 := by
    by_cases d : r.shape=.dark
    · rw [d];exact le_rfl
    exact (Run.span (Choice.valid p.2) d).2.2
  have agree (i : ℕ) (hi : i<4*b+4) :
      (routeOf k (copied b c z x)).dir i=(routeOf k (copied b c z y)).dir i := by
    by_cases a : i<4*b+c+1
    · exact ((finishPrefix z x).2 i a).symm.trans ((h.2 i a).trans ((finishPrefix z y).2 i a))
    simp only [routeOf,copied,finishCore,patchCore,if_pos hi,if_neg a]
  refine ⟨?_,fun i hi => agree i (by omega)⟩
  intro i hi
  induction i with
  | zero => exact h.1 0 (by omega)
  | succ i ih => rw [Path.follows,Path.follows,ih (by omega),agree i (by omega)]

theorem liftBound (u : Package (routeOf k) Prod.fst (routeOf k z) S A b M g)
    (ne : T.Nonempty) (sub : T⊆S) (fit : ∀ x∈T,survives b c z x r)
    (l : (r.shape.atSlot 3).live=true)
    (hb : b<11) (mark : Bool) (ok : Available r.radius (r.shape.finalBit-1) mark) :
    let B := lifted b c z A r
    Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Slice k B
      (routeOf k z) (4*b+c) (M*cost g (Event.width k) b mark r * 2^(4*b+4-(4*b+c+1))) .centered := by
  let B := lifted b c z A r
  let D := B.image (copied b c z)
  have mem (y) (hy : y∈B) := mem_filter.mp hy
  have fits (y) (hy : y∈D) : Choice.Matches (routeOf k y) (routeOf k z) (4*b) r := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem x hx).2.2
  have subD : D⊆A := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact u.stable x (mem x hx).1 _
      ⟨fun i hi => (finishPrefix z x).1 i (hi.trans (u.carry.depth.trans (by omega))),
       fun i hi => (finishPrefix z x).2 i (hi.trans_le (u.carry.depth.trans (by omega)))⟩
  obtain ⟨x,hx⟩ := ne
  have h := fit x hx
  have alive : (r.shape.atSlot 0).central=true ↔ g.live=true := by
    rw [Choice.outset h.2,(current _ _ h.2.1).1.symm,←u.carry.2.1 x (sub hx)]
    rw [(finishPrefix (u:=4*b+c+1) (v:=4*b+4) z x).1 (4*b) (by omega)];rfl
  have old := u.carry.active subD (fun y hy => by
    rw [←alive,Choice.outset (fits y hy)];exact (current _ _ (fits y hy).1).1)
  have pre : (D.card:ℚ) ≤ M*cost g (Event.width k) b mark r := by
    have p := advance (widthOK k) (show ((routeOf k z).site 0).val<Event.width k from z.1.isLt)
      (fun y h => u.width y (subD h)) hb old (Subset.refl D)
      ((show B.Nonempty from ⟨x,mem_filter.mpr ⟨u.carry.1 (sub hx),h⟩⟩).image _) fits mark ok
    exact Paired.totalHistory (widthOK k) z.1.isLt p.2
  refine ⟨?_,?_,fun _ y hy => (mem y hy).2.1,by intro e;contradiction,by intros;contradiction⟩
  · intro x hx y p
    change Prefix (4*b+c+1) _ _ at p
    refine mem_filter.mpr ⟨u.stable x (mem x hx).1 y ?_,survivesStable p (mem x hx).2⟩
    have := u.carry.depth
    exact ⟨fun i hi => p.1 i (by omega),fun i hi => p.2 i (by omega)⟩
  simp only [Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,Nat.cast_one,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right pre (by positivity))
  exact_mod_cast tailCapture (u:=4*b+c+1) (v:=4*b+4) z B
#print axioms liftBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
