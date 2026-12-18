import Uniform2754ImagesStateCost
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match
variable {V S T : Type}
structure Tracks (next : S → Option (V × S)) (get : ℕ → Option V) (n : ℕ) where
  atIndex : S → ℕ → Prop
  step : ∀ s i v t, atIndex s i → i < n → next s = some (v,t) →
    get i = some v ∧ atIndex t (i+1)

def traced (m : Machine V) (xs : List V) (n : ℕ) (a : m.State → ℕ) (L : ℕ → ℕ) :=
  ∃ P : Tracks m.next (fun i => xs[i]?) n, P.atIndex m.start 0 ∧
    ∀ s i, P.atIndex s i → i ≤ n → a s = L i

theorem tracedFull {m : Machine V} {xs : List V} {n : ℕ} {a : m.State → ℕ} {L : ℕ → ℕ}
    (h : priced m xs a L) (e : xs.length = n) : traced m xs n a L := by
  subst n
  obtain ⟨P,b,q⟩ := h
  refine ⟨⟨P.atIndex,?_⟩,b,q⟩
  intro s i v t j k d
  obtain ⟨u,g,p⟩ := P.step s i _ j (List.getElem?_eq_getElem k)
  rw [d] at g
  cases g
  exact ⟨List.getElem?_eq_getElem k,p⟩

def interleaveTrack {xs ys : List V} {n : ℕ}
    {l : S → Option (V × S)} {u : T → Option (V × T)}
    (a : Tracks l (fun i => xs[i]?) n) (b : Tracks u (fun i => ys[i]?) n) :
    Tracks (alternate l u) (pull xs ys) (n+n) where
  atIndex d i := d.1 = i ∧ a.atIndex d.2.1 ((i+1)/2) ∧ b.atIndex d.2.2 (i/2)
  step := by
    rintro ⟨j,s,t⟩ i v z ⟨g,h,k⟩ le e
    change j = i at g
    subst j
    simp only [alternate] at e
    unfold pull
    by_cases d : i%2 = 0
    · rw [if_pos d] at e ⊢
      obtain ⟨⟨x,y⟩,q,p⟩ := Option.map_eq_some_iff.mp e
      cases p
      rw [show (i+1)/2 = i/2 by omega] at h
      obtain ⟨c,f⟩ := a.step s _ _ _ h (by omega) q
      refine ⟨c,rfl,?_,?_⟩
      · rwa [show (i+1+1)/2 = i/2+1 by omega]
      · rwa [show (i+1)/2 = i/2 by omega]
    · rw [if_neg d] at e ⊢
      obtain ⟨⟨x,y⟩,q,p⟩ := Option.map_eq_some_iff.mp e
      cases p
      obtain ⟨c,f⟩ := b.step t _ _ _ k (by omega) q
      refine ⟨c,rfl,?_,?_⟩
      · rwa [show (i+1+1)/2 = (i+1)/2 by omega]
      · rwa [show (i+1)/2 = i/2+1 by omega]
#print axioms interleaveTrack
end Uniform2754.Calls.Stream
