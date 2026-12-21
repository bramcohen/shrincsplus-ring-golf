import Uniform2754HighSourceOrderedEventOrdEarlySpanWalk
import Uniform2754HighSourceOrderedEventOrdEarlyExactReach

/-! On each span all sites before its endpoint lie outside the
window. The endpoint of the last span is the forbidden root. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def gapSites (x : Site) (s : Skeleton.Span) := (walk (sh^[s.start] x) s.gap).map sh

theorem span_sites (x : Site) (s : Skeleton.Span) :
    spanSites x s = gapSites x s ++ [sh^[s.stop] x] := by
  rw [spanSites,gapSites,walk_join,List.map_append]
  have he : sh^[s.stop] x = sh (sh^[s.gap] (sh^[s.start] x)) := by
    rw [Skeleton.Span.stop,Function.iterate_succ_apply',Nat.add_comm s.start s.gap,
      Function.iterate_add_apply]
  rw [he]
  rfl

theorem pos_iterate (path : ℕ → Site) (t : ℕ) (x : Site) (j : ℕ) :
    pos path t (sh^[j] x) = pos path t x + (j : Position) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pos_shift,ih,Nat.cast_succ,add_assoc]

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {t : ℕ} (hl : 11 ≤ t) (hu : t ≤ 13) {s : Skeleton.Span}
local notation "root" => rt path bit (t-1)

include hp hb hl hu in
theorem pos_offset (j : ℕ) :
    (pos path t (sh^[j] root)).val = Skeleton.site b t j := by
  have he : pos path t root = rootPos bit t :=
    (pos_root path bit hp (by omega) (by omega) _).mp
      (by rw [fullRoots,if_pos (by omega)]; exact mem_singleton_self _)
  have hr : Skeleton.root bit t = Skeleton.root b t := by
    rw [Skeleton.root,Skeleton.root,hb (t-1) (by omega) (by omega)]
  rw [pos_iterate,he,Skeleton.site,← hr,← root_val,← ZMod.val_natCast,Nat.cast_add,
    ZMod.natCast_zmod_val]

include hp hb hl hu in
theorem gap_empty (hs : Skeleton.clear b t s) :
    ∀ y ∈ gapSites root s, (t,y) ∉ window path bit := by
  intro y hy
  unfold gapSites walk at hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  have hn := List.all_eq_true.mp hs j.val (List.mem_range.mpr j.isLt)
  have he : sh (sh^[j.val] (sh^[s.start] root)) = sh^[s.start+j.val+1] root := by
    rw [Function.iterate_succ_apply',Nat.add_comm s.start j.val,Function.iterate_add_apply]
  rw [he,← match_mark hb (by omega) hu,pos_offset hp hb hl hu]
  simpa using hn

#print axioms gap_empty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
