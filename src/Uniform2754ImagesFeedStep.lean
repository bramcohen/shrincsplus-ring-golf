import Uniform2754ImagesStreamLocal
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool)
structure Buffer (V : Type) where
  left : List V
  right : List V

def push (buf : Buffer V) (s : ℕ) (v : V) : Buffer V :=
  if s % 2 = 0 then ⟨buf.left ++ [v],buf.right⟩ else ⟨buf.left,buf.right ++ [v]⟩
def loaded (l u : List V) (s : ℕ) : Buffer V :=
  ⟨l.take ((s+1)/2),u.take (s/2)⟩
def pull (l u : List V) (s : ℕ) : Option V :=
  if s % 2 = 0 then l[s/2]? else u[s/2]?

theorem pull_ok (l u : List V) (s : ℕ) (e : l.length = u.length) (h : s < l.length+u.length) :
    ∃ v,pull l u s = some v ∧ push (loaded l u s) s v = loaded l u (s+1) := by
  unfold pull push loaded
  split
  · have z : s/2 < l.length := by omega
    refine ⟨l[s/2],List.getElem?_eq_getElem z,?_⟩
    rw [show (s+1)/2 = s/2 by omega,show (s+1+1)/2 = s/2+1 by omega,List.take_succ_eq_append_getElem z]
  · have z : s/2 < u.length := by omega
    refine ⟨u[s/2],List.getElem?_eq_getElem z,?_⟩
    rw [show (s+1+1)/2 = (s+1)/2 by omega,show (s+1)/2 = s/2+1 by omega,List.take_succ_eq_append_getElem z]
#print axioms pull_ok
end Uniform2754.Calls.Stream
