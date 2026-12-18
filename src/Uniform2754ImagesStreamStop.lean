import Uniform2754ImagesStreamLocal
namespace Uniform2754.Calls.Stream
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
variable {V : Type} (r : V → V → Bool) (l u : List V)
theorem stopped (k s t : ℕ) :
    ∃ d, scan r l u k s t = s+d ∧
      readPairs r l u d s t = readPairs r l u k s t := by
  induction k generalizing s t with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ k ih =>
    by_cases h : t = 0
    · exact ⟨0,by rw [scan,if_pos h,Nat.add_zero],by rw [readPairs,readPairs,if_pos h]⟩
    · obtain ⟨d,e,f⟩ := ih (s+1) (t-(newp r l u s).length)
      refine ⟨d+1,by rw [scan,if_neg h,e];omega,?_⟩
      rw [readPairs,readPairs,if_neg h,if_neg h]
      simp only [f]

theorem trim (k t : ℕ) :
    readPairs r l u (scan r l u k 0 t) 0 t = readPairs r l u k 0 t := by
  obtain ⟨d,e,f⟩ := stopped r l u k 0 t
  rwa [e,zero_add]
#print axioms trim
end Uniform2754.Calls.Stream
