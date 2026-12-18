import Uniform2754OrdinaryHistoryProbeRimPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcPaidProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def readDir (u : StampKey w) (z : Pattern u.val) (i : ℕ) :=
  if h : i-stamp u < 8-u.val.1.val then z.2 ⟨i-stamp u,h⟩ else false

theorem patternDir (z : Pattern u.val) (h : report (entire w) a z.1=some ⟨u,z⟩)
    (lo : stamp u ≤ i) (hi : i < 44) :
    (completePath a z.1).dir i=readDir u z i := by
  unfold stamp at lo
  have g : tailBits a u.val.1.val=z.2 := (active h).2.2
  have k := congrFun g (⟨i-(36+u.val.1.val),by omega⟩ : Fin (8-u.val.1.val))
  simp only [tailBits,Nat.add_sub_of_le lo] at k
  rw [readDir,dif_pos (show i-stamp u < 8-u.val.1.val by unfold stamp;omega)]
  simp only [completePath,if_pos hi]
  exact k

omit [Fintype J] in
theorem recordedPoint {b : Bool} (hi : stamp u < 44)
    (p : pt u=incoming (w.site (stamp u)) b) (z : Pattern u.val) (j : J)
    {q : Probe} (g : future (stamp u) q) :
    q ∈ recorded w ranks Seam.Tree.full (some ⟨u,z⟩,j) ↔
      required q ∧ atPoint ranks w (stamp u) b (readDir u z) (z.1,j) q := by
  by_cases h : required q
  · obtain ⟨a,k,f⟩ := reportExist u z
    have seen := present f
    have e : (completePath a z.1).site (stamp u)=pt u := seen.2
    have v : frontier w u.val.1.val ((completePath a z.1).site (36+u.val.1.val)) := by
      rw [←show stamp u=36+u.val.1.val from rfl,e]
      exact seen.1
    rw [←f,exactRecord k ((fullNeed _).mpr h),and_iff_right h]
    exact pointIff ranks (z.1,j) v rfl hi (e.trans p) (fun i => patternDir (i:=i) z f) rfl rfl h g
  simp only [recorded,mem_filter,fullNeed,h,false_and]
#print axioms recordedPoint
def returnSite (u : StampKey w) (c : PhysicalRanks.Column) :=
  if stamp u=44 then pt u else (previous (pt u) c.1).choose

def atGuard (w : Path) (u : StampKey w) (c : PhysicalRanks.Column) : Probe → Prop
  | .last i => Masks.supplies ⟨returnSite u c,c.1,c.2.1,ranks.column c⟩ (endAt w ranks.last) i
  | _ => False

theorem returnEq (lo : 44 ≤ stamp u) (z : Pattern u.val)
    (h : report (entire w) a z.1=some ⟨u,z⟩) :
    (completePath a z.1).site 44=returnSite u z.1 := by
  have g : (completePath a z.1).site (stamp u)=pt u := (present h).2
  rw [returnSite]
  split
  · rename_i e
    rwa [e] at g
  have p := stampLimit u
  have r : stamp u=44+1 := by omega
  rw [r,Path.follows] at g
  apply singleStep (b:=z.1.1)
  exact g.trans (previous (pt u) z.1.1).choose_spec.symm

omit [Fintype J] in
theorem recordedGuard (lo : 44 ≤ stamp u) (z : Pattern u.val) (j : J)
    {q : Probe} (g : future 44 q) :
    q ∈ recorded w ranks Seam.Tree.full (some ⟨u,z⟩,j) ↔ atGuard ranks w u z.1 q := by
  by_cases h : required q
  · obtain ⟨a,k,f⟩ := reportExist u z
    rw [←f,exactRecord k ((fullNeed _).mpr h)]
    cases q with
    | early | cover => exact False.elim h
    | later t ys => exact False.elim ((Nat.not_le_of_lt h.2.1) g)
    | last i =>
      rw [serves,endAt,returnEq lo z f]
      rfl
  simp only [recorded,mem_filter,fullNeed,h,false_and]
  cases q with
  | last => exact False.elim (h trivial)
  | _ => simp [atGuard]
#print axioms recordedGuard
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
