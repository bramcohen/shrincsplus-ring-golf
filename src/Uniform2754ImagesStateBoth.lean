import Uniform2754ImagesStatePull
namespace Uniform2754.Calls.Stream
variable {V S T : Type}
def alternate (l : S → Option (V × S)) (u : T → Option (V × T)) (d : ℕ × S × T) :=
  if d.1 % 2 = 0 then (l d.2.1).map (fun z => (z.1,d.1+1,z.2,d.2.2))
  else (u d.2.2).map (fun z => (z.1,d.1+1,d.2.1,z.2))

def both {xs ys : List V} {l : S → Option (V × S)} {u : T → Option (V × T)}
    (a : Provides l (fun i => xs[i]?)) (b : Provides u (fun i => ys[i]?)) :
    Provides (alternate l u) (pull xs ys) where
  atIndex d i := d.1 = i ∧ a.atIndex d.2.1 ((i+1)/2) ∧ b.atIndex d.2.2 (i/2)
  step := by
    rintro ⟨j,s,t⟩ i v ⟨g,h,k⟩ e
    change j = i at g
    subst j
    unfold pull at e
    split at e
    · rename_i p
      rw [show (i+1)/2 = i/2 by omega] at h
      obtain ⟨y,d,z⟩ := a.step s _ v h e
      refine ⟨(i+1,y,t),by simp [alternate,p,d],rfl,?_,?_⟩
      · rwa [show (i+1+1)/2 = i/2+1 by omega]
      · rwa [show (i+1)/2 = i/2 by omega]
    · rename_i p
      obtain ⟨y,d,z⟩ := b.step t _ v k e
      refine ⟨(i+1,s,y),by simp [alternate,p,d],rfl,?_,?_⟩
      · rwa [show (i+1+1)/2 = (i+1)/2 by omega]
      · rwa [show (i+1)/2 = i/2+1 by omega]
#print axioms both
end Uniform2754.Calls.Stream
