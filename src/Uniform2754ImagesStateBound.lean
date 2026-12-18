import Uniform2754ImagesStateSafe
namespace Uniform2754.Calls.Stream
variable {V W : Type}
def bounded (m : Machine V) (g : m.State → ℕ) (cap : ℕ) :=
  ∃ I : m.State → Prop, I m.start ∧ preserves m.next I ∧ ∀ z, I z → g z ≤ cap

theorem freeBound (m : Machine V) : bounded m (fun _ => 0) 0 :=
  ⟨fun _ => True,trivial,fun _ _ _ _ _ => trivial,fun _ _ => le_rfl⟩

theorem pairBound (r : V → V → Bool) (f : V × V → W) (n w : ℕ)
    {l u : Machine V} {a : l.State → ℕ} {b : u.State → ℕ} {A B K : ℕ}
    (x : bounded l a A) (y : bounded u b B) (k : w*(n+n)+A+B ≤ K) :
    bounded (mapFeed r f n (weave l u)) (pairedCost r f n w l u a b) K := by
  obtain ⟨I,g,h,p⟩ := x
  obtain ⟨J,d,e,q⟩ := y
  refine ⟨_,⟨Nat.zero_add _,g,d⟩,emitInv r f n (alternatingInv h e),?_⟩
  rintro ⟨c,i,s,t⟩ ⟨m,hs,ht⟩
  have le : c.position ≤ n+n := (Nat.le_add_right _ _).trans_eq m
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w le) (p _ hs)) (q _ ht)) k
#print axioms pairBound
end Uniform2754.Calls.Stream
