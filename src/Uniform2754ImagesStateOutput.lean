import Uniform2754ImagesStateAppend
import Uniform2754ImagesStateDriveBack
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V W S : Type} (r : V → V → Bool) (next : S → Option (V × S)) (f : V × V → W)
set_option maxHeartbeats 1100000
def outputTrack {l u : List V} {cap : ℕ} (m : ℕ)
    (hl : l.length ≤ cap) (hu : u.length ≤ cap) (P : Tracks next (pull l u) (cap+cap)) :
    Tracks (emitOne r next f)
      (fun i => (((disc r l u (l.length+u.length)).take m).map f)[i]?) m where
  atIndex z i := (∃ a : List (V × V), a.length = i ∧
    resumeCursor r (pull l u) (startCursor cap) i = some (a,z.1)) ∧ P.atIndex z.2 z.1.position
  step := by
    rintro ⟨d,s⟩ i v z ⟨⟨a,len,h⟩,b⟩ le e
    change resumeCursor _ _ _ _ = some (a,d) at h
    have j : d.position + d.fuel = cap+cap :=
      (progress r (pull l u) _ _ _ _ _ _ h).2.1.trans (Nat.zero_add _)
    simp only [emitOne] at e
    cases k : drive r next d.fuel d.position 1 d.buffer d.pending s with
    | none => simp [k] at e
    | some w =>
      obtain ⟨⟨xs,c⟩,t⟩ := w
      obtain ⟨q,p⟩ := driveBack r next _ _ P _ _ _ _ _ _ _ _ b j.le k
      cases xs with
      | nil => simp [k] at e
      | cons x xs =>
        cases xs with
        | cons => simp [k] at e
        | nil =>
          obtain ⟨y,g⟩ := appendPair r l u hl hu d c a x len h q
          simp [k] at e
          obtain ⟨rfl,rfl⟩ := e
          exact ⟨by rw [List.getElem?_map,List.getElem?_take,if_pos le,g];rfl,
            ⟨a++[x],by simp [len],y⟩,p⟩
#print axioms outputTrack
end Uniform2754.Calls.Stream
