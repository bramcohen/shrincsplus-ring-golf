import Uniform2754HighSourceOrderedEventOrdEarlyExactReach
import Uniform2754HighSourceOrderedEventOrdEarlySeeds
import Uniform2754HighSourceOrderedEventOrdEarlyFrames
import Uniform2754HighSourceOrderedEventOrdEarlyRefs
import Uniform2754HighSourceOrderedEventOrdEarlyTerminal

/-! Match numerical frames to the retained row references in order. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def frame (path : ℕ → Site) (a : Ref) : Skeleton.Frame :=
  ⟨a.arm,a.path,a.t+1,(pos path (a.t+1) a.child).val⟩

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

include hp hb in
theorem tree_order {t n : ℕ} (hl : 7 ≤ t) (hu : t+n ≤ 13) (i : ℕ)
    (x c : Site) (p : List Bool) :
    (tree Q W i n t x c p).map (frame path) =
      Skeleton.tree b i n (t+1) (pos path (t+1) c).val p := by
  induction n generalizing t x c p with
  | zero => rfl
  | succ n ih =>
    rw [tree,Skeleton.tree]
    have he := exact_reach hp hb hl hu c
    split
    next hr =>
      have hne := he.mpr hr
      have hf : (Skeleton.paths b (n+1) (t+1) (pos path (t+1) c).val).isEmpty ≠ true := by
        simpa using hne
      rw [if_neg hf,List.map_cons,List.map_append]
      have hchild (d : Bool) :
          (tree Q W i n (t+1) c (step c d) (p ++ [d])).map (frame path) =
            Skeleton.tree b i n (t+1+1) (Skeleton.next b (t+1) (pos path (t+1) c).val d)
              (p ++ [d]) := by
        rw [ih (by omega) (by omega),pos_step path bit hp,next_val]
        by_cases h : n = 0
        · subst n; rfl
        simp only [Skeleton.next,hb (t+1) (by omega) (by omega)]
      rw [hchild,hchild]; rfl
    next hr =>
      have hz : Skeleton.paths b (n+1) (t+1) (pos path (t+1) c).val = [] :=
        Classical.byContradiction (fun h => hr (he.mp h))
      simp [hz]

include hp hb in
theorem forest_order (l : List Arm) (i : ℕ)
    (hd : ∀ a ∈ l, 7 ≤ a.departure ∧ a.departure + a.depth ≤ 13) :
    (refs Q W i l).map (frame path) = Skeleton.forest b i (l.map (Arm.seed path)) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hl,hu⟩ := hd a (List.mem_cons_self ..)
    rw [refs,List.map_append,List.map_cons,Skeleton.forest,tree_order hp hb hl hu,
      ih (i+1) (fun y hy => hd y (List.mem_cons_of_mem _ hy))]
    rfl

include hp hh hb in
theorem frame_order : (refs Q W 0 L).map (frame path) = Skeleton.frames b := by
  rw [Skeleton.frames,← Arm.seed_values hp hh hb]
  apply forest_order hp hb
  intro a ha
  refine ⟨?_,Arm.depth_bound ((Arm.ordered_perm path bit hp).mem_iff.mp ha)⟩
  simp only [Arm.ordered,Arm.pairAt,List.mem_append,List.mem_map,List.mem_flatMap] at ha
  rcases ha with ⟨y,_,rfl⟩ | ⟨j,_,d,_,rfl⟩ <;> dsimp <;> omega

#print axioms frame_order
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Ref
