import Uniform2754LatePrefixFold

/-! Separate the transition list of a source state from its incoming
integer weight. Rounding occurs only after multiplication by this weight. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def scaleMove (w : Nat) (v : Move) := {v with weight := w * v.weight}

theorem scale_activate (r : Row) (t : Nat) (s : State) (i next w b : Nat) (a : Bool) :
    activate r t s i next (w*b) a = (activate r t s i next b a).map (scaleMove w) := by
  unfold activate
  dsimp only
  split
  · rfl
  generalize (if t < r.start then t else t - r.start) = age
  rw [List.map_append]
  congr 1
  · split <;> simp [scaleMove,Nat.mul_assoc]
  · split
    · rw [List.map_flatMap]
      apply congrArg (fun f => List.flatMap f [false,true])
      funext c
      split <;> simp [scaleMove,Nat.mul_assoc]
    · rfl

theorem scale_moves (r : Row) (t : Nat) (s : State) (i w b mode : Nat) :
    moves r t s i (w*b) mode = (moves r t s i b mode).map (scaleMove w) := by
  unfold moves
  dsimp only
  rw [Nat.mul_assoc]
  split
  · split <;> rfl
  rw [List.map_append]
  congr 1
  · split <;> rfl
  · rw [List.map_flatMap]
    apply congrArg (fun f => List.flatMap f [false,true])
    funext c
    exact scale_activate _ _ _ _ _ _ _ _

abbrev Transition := Marks × Move

def expand (r : Row) (t : Nat) (source : State) : List Transition :=
  let s := source.reset r t
  let anon := s.center - s.marks.active.length
  (splitMarks s.marks.active).flatMap fun split =>
    let m := { split with retired := split.retired ++ s.marks.retired }
    (List.range (anon+1)).flatMap fun a =>
      let i := a + m.active.length
      if t == r.last && i != s.center then [] else
      (List.range (if s.pending then 3 else 1)).flatMap fun mode =>
        (moves r t s i (choose anon a) mode).map (fun v => (m,v))

def applyTransition (price : Price) (r : Row) (t : Nat) (source : State) (w : Nat)
    (d : Transition) := emit price r t (source.reset r t) d.1 (scaleMove w d.2)

theorem edges_expand (price : Price) (r : Row) (t : Nat) (s : State) (w : Nat) :
    edges price r t (s,w) = (expand r t s).flatMap (applyTransition price r t s w) := by
  unfold edges expand
  dsimp only
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f _)
  funext m
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f _)
  funext a
  split
  · rfl
  rw [List.flatMap_assoc]
  apply congrArg (fun f => List.flatMap f _)
  funext mode
  rw [scale_moves, List.flatMap_map, List.flatMap_map]
  rfl

#print axioms edges_expand
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
