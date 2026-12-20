import Uniform2754IncompleteEndWord
import Uniform2754IncompleteRankSplit
import Uniform2754HighSourceOrbitFirstRoleBeam
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}

def repair (k : Fin 3) (r : Ticket) (b : Bucket n) (j : ℕ) (xs : List (Mark (Fin n))) :=
  half (Partial.frame (Event.path k r) j) (Event.tapes k b) (j+1) (44-j) xs

def passes (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  (∀ a : Fin 4, ∃ i ∈ s, probe k B r (b i) (.last a)) ∧
  ∀ j, B ≤ j → j < 44 → (∃ i ∈ s, directBit k r (b i) j) ∨
    ∃ xs, repair k r b j xs ∧ ∀ m ∈ xs, m.key ∈ s

def needed (B : ℕ) (k : Fin 3) (r : Ticket) (b : Bucket n) (s : Finset (Fin n)) :=
  passes B k r b s ∧ ∀ i ∈ s, ¬passes B k r b (s.erase i)

def liftMark (s : Finset (Fin n)) (m : Mark s) : Mark (Fin n) := ⟨m.i,m.x,m.key.val⟩

theorem liftTrail {xs : List (Mark s)} {l d : ℤ}
    (p : ((profile f (Event.tapes k (fun i : s => b i.val)) t (h+1)).clip (size h)).Trail
      0 (size h) l d xs) :
    ((profile f (Event.tapes k b) t (h+1)).clip (size h)).Trail
      0 (size h) l d (xs.map (liftMark s)) := by
  induction p with
  | done => exact .done
  | take a c _ ih => exact .take a c ih

theorem localBranch (i : s) (ys : List Bool) (j : ℕ) (x : Site) :
    branchHit (solo k (b i.val)) () ys j x ↔
      branchHit (Event.tapes k (fun i : s => b i.val)) i ys j x := by
  induction ys generalizing j x with
  | nil => simp [branchHit]
  | cons a ys ih => rw [branchHit,branchHit,ih];rfl

theorem ofClaims (all : claims B k r b s) : passes B k r b s := by
  refine ⟨fun a => all (.last a) trivial,?_⟩
  intro j lo hi
  by_cases direct : ∃ i ∈ s, directBit k r (b i) j
  · exact Or.inl direct
  right
  let p := Event.tapes k (fun i : s => b i.val)
  let w := Event.path k r
  have join : Joined p (44-j+1) (j+1) (Sibling w j) := by
    rw [branchAll]
    intro ys len
    obtain ⟨i,m,_,_,_,ok⟩ := all (.later j ys) ⟨lo,hi,by omega⟩
    exact ⟨⟨i,m⟩,(localBranch (b:=b) (k:=k) (s:=s) ⟨i,m⟩ ys _ _).mp
      (ok.resolve_left (fun e => direct ⟨i,m,e⟩))⟩
  have miss : ¬Visited p (j+1) (Sibling w j) := by
    rintro ⟨i,e⟩
    exact direct ⟨i.val,i.property,Or.inl ⟨(),e⟩⟩
  obtain ⟨xs,hx⟩ := halfExists (f:=Partial.frame w j) join miss
  refine ⟨xs.map (liftMark s),liftTrail hx,?_⟩
  intro m hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact a.key.property

theorem select (stop : B ≤ 44) (ok : Event.regular k b r) :
    ∃ s : Finset (Fin n), s.Nonempty ∧ needed B k r b s ∧
      ∀ i ∈ s, ∃ v, firstContact k B r (b i) v := by
  obtain ⟨S,v,_,essential,contacts⟩ := roles stop ok
  let C := S.powerset.filter (passes B k r b)
  have ne : C.Nonempty :=
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ofClaims essential.1⟩⟩
  obtain ⟨s,hs,least⟩ := exists_min_image C Finset.card ne
  obtain ⟨sub,good⟩ := mem_filter.mp hs
  have inc := mem_powerset.mp sub
  obtain ⟨i,m,_⟩ := good.1 0
  refine ⟨s,⟨i,m⟩,⟨good,?_⟩,fun i hi => chooseFirst (v:=v i) (contacts i (inc hi))⟩
  intro a ha bad
  exact (not_le.mpr (card_erase_lt_of_mem ha)) (least _
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans inc),bad⟩))

#print axioms select
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
