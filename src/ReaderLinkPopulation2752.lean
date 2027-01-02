import ReaderLinkInterval2752

/-! ReaderLinkChronology2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

namespace Schedule
variable (s : Schedule N) (two : Targets h2_2752) (three : Targets h3_2752)

def Inversion (t : Words N) : Prop :=
  (∃ i, s.First i t) ∨
  (∃ a b, b < a ∧ s.Link a b t ∧ s.Terminal two b t) ∨
  ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ (a < b ∧ b < c) ∧
    s.Link a b t ∧ s.Link b c t ∧ s.Terminal three c t

def triple (v u : Fin N) (j : Fin 3) (t : Words N) : Prop :=
  if j.val = 0 then s.Terminal three v t ∧ s.Link u v t
  else if j.val = 1 then s.Window three v (fun i => v < i ∧ i < u) t ∧ s.Link u v t
  else s.Link u v t ∧ s.Window three v (fun i => u < i) t

theorem tripleBound (v u : Fin N) (lt : v < u) (j : Fin 3) :
    InOrder (s.triple three v u j) h3_2752 := by
  by_cases z : j.val = 0
  · simpa only [triple,z,if_true] using s.backward three lt
  by_cases o : j.val = 1
  · simpa only [triple,if_neg z,if_pos o] using s.beforeLink three lt
  · simpa only [triple,if_neg z,if_neg o] using s.afterLink three lt

theorem cover (t : Words N) (bad : s.Inversion two three t) :
    (∃ i, s.First i t) ∨ ∃ v u, v < u ∧
      ((s.Terminal two v t ∧ s.Link u v t) ∨ ∃ j, s.triple three v u j t) := by
  rcases bad with first | ⟨a,b,lt,link,term⟩ | ⟨a,b,c,ab,bc,ac,order,left,right,term⟩
  · exact .inl first
  · exact .inr ⟨b,a,lt,.inl ⟨term,link⟩⟩
  right
  rcases lt_or_gt_of_ne bc with lt | lt
  · have ba : b < a := lt_of_le_of_ne (le_of_not_gt (fun h => order ⟨h,lt⟩)) ab.symm
    refine ⟨b,a,ba,.inr ?_⟩
    rcases lt_or_gt_of_ne ac with after | before
    · exact ⟨2,left,c,after,right,term⟩
    · exact ⟨1,⟨c,⟨lt,before⟩,right,term⟩,left⟩
  · exact ⟨c,b,lt,.inr ⟨0,term,right⟩⟩

def path (L : Tp N → Prop) (bad : ∀ d, L d → s.Inversion two three (words N d)) :
    Path L where
  first := s.First
  two := fun v u t => s.Terminal two v t ∧ s.Link u v t
  three := s.triple three
  cover := fun d h => s.cover two three _ (bad d h)
  single := s.firstRead
  double := fun _ _ lt => s.backward two lt
  triple := s.tripleBound three

#print axioms tripleBound
#print axioms cover
end Schedule

open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
structure Experiments (X : Type) (N : ℕ) where
  reads : X → Half → Half → Schedule N
  double : X → Half → Half → Targets h2_2752
  triple : X → Half → Half → Targets h3_2752

namespace Experiments
variable {E : Type} [Fintype E] {D : Finset Query}
    (x : Experiments (E × Tables D) N) (Us : LocalPool E D N → Prop)

def event (ω : LocalPool E D N) (i j : Half) : Prop :=
  let e := (ω.1,ω.2.1)
  Us ω ∧ (x.reads e i j).Inversion (x.double e i j) (x.triple e i j) (words N ω.2.2)

theorem off (ω : LocalPool E D N) (i j : Half) (no : ¬ Us ω) : ¬ x.event Us ω i j :=
  fun h => no h.1

def paths : Paths Us (x.event Us) :=
  fun e i j => (x.reads e.val i j).path (x.double e.val i j) (x.triple e.val i j) _
    (fun _ h => h.2)

theorem bound (cap : N ≤ 2^127) :
    (∑ ω, ∑ i, ∑ j, ind (x.event Us ω i j)) ≤
      ((Fintype.card (LocalPool E D N) : ℚ) * (2 ^ 128 * 2 ^ 128)) *
        (6 * (N : ℚ) * floorQ ^ 2) :=
  linkPopulation Us (x.event Us) cap (x.off Us) (x.paths Us)

#print axioms off
#print axioms bound
end Experiments
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
