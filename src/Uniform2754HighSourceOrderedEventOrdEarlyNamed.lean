import Uniform2754HighSourceOrderedEventOrdEarlyTerminal
import Uniform2754HighSourceOrderedEventOrdEarlySlots
import Uniform2754HighSourceOrderedEventOrdEarlyDecode
import Uniform2754HighSourceOrderedEventOrdEarlySeeds
import Uniform2754HighSourceOrderedEventOrdEarlyReach

/-! The checked numerical labels suffice for every path with the
given high bits and the specified bits at dates seven through twelve. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {xs : List _root_.Uniform2754.EarlyReplay.Label}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

include hp hh hb in
theorem node_label (h : Skeleton.check b xs) (i : ℕ) (p : List Bool)
    (hk : Arm.kept Q W L i p) : _root_.Uniform2754.EarlyReplay.Label.node i p ∈ xs := by
  unfold Arm.kept at hk
  cases hi : L[i]? with
  | none => simp [hi] at hk
  | some a =>
    have hm : a ∈ L := List.mem_iff_getElem?.mpr ⟨i,hi⟩
    have hu := Arm.depth_bound ((Arm.ordered_perm path bit hp).mem_iff.mp hm)
    have hl : 7 ≤ a.departure := by
      simp only [Arm.ordered,Arm.pairAt,List.mem_append,List.mem_map,List.mem_flatMap] at hm
      rcases hm with ⟨y,_,rfl⟩ | ⟨j,_,d,_,rfl⟩ <;> dsimp <;> omega
    have hv : (Skeleton.initial b)[i]? = some (Arm.seed path a) := by
      rw [← Arm.seed_values hp hh hb,List.getElem?_map,hi]; rfl
    apply Skeleton.covers h hv
    simp only [hi] at hk
    exact reach_path hp hb hl hu _ p hk

include hp hh hb in
theorem named_window (B : Blocks Q) (width : ∀ i, B.n i = Skeleton.width i.val.val)
    {a : Expr} (ha : _root_.Uniform2754.EarlyReplay.Label.agrees xs a)
    (hn : Skeleton.check b xs) (hc : Skeleton.complete b xs) :
    B.Names L W a (B.decodeAll path xs) := by
  refine B.from_labels path ha ?_ (node_label hp hh hb hn) ?_
  · rintro ⟨t,x⟩ h
    have hm := (mem_window path bit t x).mp h
    have hz := (marked_val bit t (pos path t x)).mpr hm
    have he : Skeleton.root bit t = Skeleton.root b t := by
      rw [Skeleton.root,Skeleton.root,hb (t-1) (by omega) (by omega)]
    unfold Skeleton.marked at hz
    rw [he] at hz
    exact Skeleton.flag_mem hc (ZMod.val_lt _) hz
  · intro i j
    obtain ⟨hl,hu⟩ := (mem_filter.mp i.property).2
    exact Skeleton.state_mem hc hl hu (by rw [← width i]; exact j.isLt)

#print axioms named_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
