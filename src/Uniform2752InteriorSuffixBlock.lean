import Uniform2752InteriorSuffix

namespace Uniform2752InteriorBandTargets
open Uniform2752InteriorBandValue
set_option autoImplicit false
set_option maxHeartbeats 1600000

abbrev FlagBound :=
  ∀ {V : QFlags} {W : Flags} {Z : QChanges} {T : Changes},
    FlagsLE V W → ChangesLE Z T → ∀ (d f : ℕ) (first : Bool) (fi : FlagIn),
      let p := qflagStep d f V Z first fi
      let t := flagStep d f W T first fi
      VecLE p.1 t.1 ∧ FlagsLE p.2 t.2

private theorem keys_cat {α β : Type} {R : α → β → Prop}
    {xs ys : List (ℕ × α)} {us vs : List (ℕ × β)}
    (h : KeysLE R xs us) (k : KeysLE R ys vs) : KeysLE R (xs ++ ys) (us ++ vs) := by
  induction h with
  | nil => exact k
  | cons p _ ih => exact .cons p ih

theorem add_le_changes {Z : QChanges} {T : Changes} (h : ChangesLE Z T)
    (a f : ℕ) {v : QVec} {w : Vec} (hv : VecLE v w) :
    ChangesLE (qaddChange Z a f v) (addChange T a f w) := by
  have present : (Z.find? (fun p => p.1 == a)).isSome =
      (T.find? (fun p => p.1 == a)).isSome := by
    induction h with
    | nil => rfl
    | cons p _ ih =>
      simp only [List.find?_cons, p.1]
      split
      · rename_i test
        simp only [test]
        rfl
      · rename_i test
        simp only [test]
        exact ih
  have one : FlagsLE [(f,v)] [(f,w)] := .cons ⟨rfl,hv⟩ .nil
  have mapped : ChangesLE
      (Z.map fun p => if p.1 == a then (p.1,p.2 ++ [(f,v)]) else p)
      (T.map fun p => if p.1 == a then (p.1,p.2 ++ [(f,w)]) else p) := by
    clear present
    induction h with
    | nil => exact .nil
    | cons p _ ih =>
      simp only [List.map_cons]
      refine .cons ?_ ih
      simp only [p.1]
      split
      · exact ⟨rfl,keys_cat p.2 one⟩
      · exact p
  unfold qaddChange addChange
  cases hz : Z.find? (fun p => p.1 == a) <;>
    cases ht : T.find? (fun p => p.1 == a)
  · exact keys_cat h (.cons ⟨rfl,one⟩ .nil)
  · simp [hz,ht] at present
  · simp [hz,ht] at present
  · exact mapped

private theorem carry_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (f : ℕ)
    {Z : QChanges} {T : Changes} (k : ChangesLE Z T) :
    ChangesLE (V.foldl (fun z p => qaddChange z p.1 f p.2) Z)
      (W.foldl (fun t p => addChange t p.1 f p.2) T) := by
  induction h generalizing Z T with
  | nil => exact k
  | cons p _ ih =>
    rw [List.foldl_cons, List.foldl_cons, p.1]
    exact ih (add_le_changes k _ f p.2)

private theorem state_fold {α : Type} (xs : List α)
    (F : QFlags × QChanges → α → QFlags × QChanges)
    (G : Flags × Changes → α → Flags × Changes)
    (step : ∀ s t, StateLE s t → ∀ x, StateLE (F s x) (G t x))
    {s : QFlags × QChanges} {t : Flags × Changes} (h : StateLE s t) :
    StateLE (xs.foldl F s) (xs.foldl G t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x xs ih => exact ih (step s t h x)

theorem block_le (flag_le : FlagBound) {s : QFlags × QChanges} {t : Flags × Changes}
    (h : StateLE s t) (d f : ℕ) (B : BlockIn) :
    StateLE (qblockStep d f s B) (blockStep d f t B) := by
  unfold qblockStep blockStep
  refine state_fold B.flags _ _ ?_ ⟨.nil,.nil⟩
  intro u v acc fi
  have pair := flag_le h.1 h.2 d f B.first fi
  exact ⟨keys_cat acc.1 (.cons ⟨rfl,pair.1⟩ .nil),carry_le pair.2 fi.f acc.2⟩

theorem suffix_le (flag_le : FlagBound) (d f : ℕ) (x y : Vec) (bs : List BlockIn) :
    StateLE (bs.foldl (qblockStep d f) ([(0,qvec x),(4,qvec y)],[]))
      (bs.foldl (blockStep d f) ([(0,x),(4,y)],[])) := by
  have start (v : Vec) : VecLE (qvec v) v := by
    induction v with
    | nil => exact .nil
    | cons p _ ih => exact .cons ⟨le_rfl,le_rfl⟩ ih
  exact state_fold bs (qblockStep d f) (blockStep d f)
    (fun _ _ h B => block_le flag_le h d f B)
    ⟨.cons ⟨rfl,start x⟩ (.cons ⟨rfl,start y⟩ .nil),.nil⟩

#print axioms keys_cat
#print axioms add_le_changes
#print axioms carry_le
#print axioms state_fold
#print axioms block_le
#print axioms suffix_le
end Uniform2752InteriorBandTargets
