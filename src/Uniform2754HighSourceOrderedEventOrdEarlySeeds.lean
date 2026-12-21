import Uniform2754HighSourceOrderedEventOrdEarlyResidues
import Uniform2754HighSourceOrderedEventOrdEarlyOrder

/-! The numerical checker's ordered seeds are the actual arms in walk
coordinates. The path bits outside the pattern are immaterial. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
open Finset ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def seed (path : ℕ → Site) (a : Arm) : Skeleton.Seed :=
  ⟨a.depth,a.departure+1,(pos path (a.departure+1) a.child).val⟩

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)

include hh hb in
theorem start_values :
    (startList bit).map (fun x => x.val) =
      ((List.range 319).map (fun i => (2049 + 2*(64*high b+63) - 2*i) % 2049)).filter
        (fun x => x != 0 && x != Skeleton.root b 8) := by
  have hr : (rootPos bit 8).val = Skeleton.root b 8 := by
    rw [root_val,Skeleton.root,Skeleton.root,hb 7 (by decide) (by decide)]
  have hf (l : List Position) :
      (l.filter fun x => x != 0 && x != rootPos bit 8).map (fun x => x.val) =
        (l.map fun x => x.val).filter (fun x => x != 0 && x != Skeleton.root b 8) := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      have he : z.val = Skeleton.root b 8 ↔ z = rootPos bit 8 := by
        rw [← hr]
        exact position_inj.eq_iff
      simp only [List.map_cons,List.filter_cons,Bool.and_eq_true,bne_iff_ne,ne_eq,he,
        ZMod.val_eq_zero]
      split <;> simp [ih]
  rw [startList,hf,List.map_map]
  apply congrArg (List.filter _)
  refine List.map_congr_left fun i hi => ?_
  rw [Function.comp_apply,start_val _ _ (List.mem_range.mp hi),hh]

include hp hb in
theorem pair_values (j : ℕ) (hj : j ∈ List.range 5) :
    (pairAt path bit (8+j)).map (seed path) =
      [false,true].map (fun d => (⟨5-j,9+j,
        Skeleton.next b (8+j) (Skeleton.root b (8+j)) d⟩ : Skeleton.Seed)) := by
  have hu := List.mem_range.mp hj
  have hr : pos path (8+j) (rt path bit (8+j-1)) = rootPos bit (8+j) :=
    (pos_root path bit hp (by omega) (by omega) _).mp (by
      rw [fullRoots,if_pos (by omega)]; exact mem_singleton_self _)
  rw [pairAt,List.map_map]
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply,seed,pos_step path bit hp,hr,next_val,root_val,
    Skeleton.next,Skeleton.root,hb (8+j) (by omega) (by omega),hb (8+j-1) (by omega) (by omega)]
  congr 1 <;> omega

include hp hh hb in
theorem seed_values : (ordered path bit).map (seed path) = Skeleton.initial b := by
  rw [ordered,List.map_append,Skeleton.initial]
  apply congrArg₂ List.append
  · change _ = List.map _ (((List.range 319).map
      (fun i => (2049 + 2*(64*high b+63) - 2*i) % 2049)).filter
        (fun x => x != 0 && x != Skeleton.root b 8))
    rw [← start_values hh hb,first]
    simp only [List.map_map,Function.comp_def,seed,point_pos]
  rw [List.flatMap_def,List.flatMap_def,List.map_flatten,List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  exact pair_values hp hb

#print axioms seed_values
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Arm
