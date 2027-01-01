import SignLogOwnerFits2752

/-! Change the output representation after a node. The inverse law is
needed only on actual decoder values. See SignLogOwnerModel2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Uniform2754.Shortage (profile)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

variable {Q V W : Type} {s : Shape}

theorem narrow {A B : Type} {xs : List A} (f : A → B) (g : B → A)
    (back : ∀ x ∈ xs, g (f x) = x) (nd : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ nd
  intro a b ha hb ne e
  exact ne ((back a ha).symm.trans ((congrArg g e).trans (back b hb)))

variable (M : TreeModel Q V) (f : V → W) (g : W → V)
    (back : ∀ a, g (f (M.outDec a)) = M.outDec a)

def recode (M : TreeModel Q V) (f : V → W) (g : W → V)
    (back : ∀ a, g (f (M.outDec a)) = M.outDec a) : TreeModel Q W where
  T := M.T
  oldCap := M.oldCap
  newCap := M.newCap
  old_le_new := M.old_le_new
  region := M.region
  evalPhys z := (M.evalPhys z).map (List.map f)
  evalSlot ω := (M.evalSlot ω).map (List.map f)
  ask := M.ask
  outSlot := M.outSlot
  outDec a := f (M.outDec a)
  low119 a b e := M.low119 a b ((back a).symm.trans ((congrArg g e).trans (back b)))
  causal := M.causal
  in_region := M.in_region
  always_fresh := M.always_fresh
  coupled_eq z ω agree := congrArg (Option.map (List.map f)) (M.coupled_eq z ω agree)
  slot_spec ω ys eq := by
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨nd,lo,hi⟩ := M.slot_spec ω xs h
    rw [List.length_map]
    refine ⟨narrow f g ?_ nd,lo,hi⟩
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [M.slot_entry ω xs k hk h]
    exact back _
  slot_entry ω ys k hk eq := by
    obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [List.getElem_map]
    exact congrArg f (M.slot_entry ω xs k (by simpa using hk) h)
  oldShort := M.oldShort
  repPairs := M.repPairs
  rep_sep := M.rep_sep
  fail_cover ω noneSeen := M.fail_cover ω (Option.map_eq_none_iff.mp noneSeen)

theorem recode_fits (ok : Fits M s) : Fits (recode M f g back) s where
  slots := ok.slots
  old := ok.old
  cap := ok.cap
  base e := ok.base e
  extra e := by
    have eq : (fun ω => ∃ xs, (recode M f g back).evalSlot (ω ∘ e) = some xs ∧
        xs.length < s.cap) =
        (fun ω => ∃ xs, M.evalSlot (ω ∘ e) = some xs ∧ xs.length < s.cap) := by
      funext ω
      apply propext
      constructor
      · rintro ⟨ys,he,lt⟩
        change (M.evalSlot (ω ∘ e)).map (List.map f) = some ys at he
        obtain ⟨xs,h,rfl⟩ := Option.map_eq_some_iff.mp he
        exact ⟨xs,h,by simpa using lt⟩
      · rintro ⟨xs,h,lt⟩
        exact ⟨xs.map f,Option.map_eq_some_iff.mpr ⟨xs,h,rfl⟩,by simpa using lt⟩
    rw [eq]
    exact ok.extra e

#print axioms narrow
#print axioms recode
#print axioms recode_fits
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
