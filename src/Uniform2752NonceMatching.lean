import Uniform2752NonceDirectLaw

/-! NonceGenuineSwap2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

structure Matching (Q I : Type) where
  rel : Q → I → Prop
  index : ∀ {q i j}, rel q i → rel q j → i = j
  query : ∀ {q r i}, rel q i → rel r i → q = r

namespace Matching
variable {Q I V : Type} (R : Matching Q I)

def read (v : I → V) (h : Q → V) (q : Q) : V :=
  if e : ∃ i, R.rel q i then v e.choose else h q

def flip : Matching I Q where
  rel i q := R.rel q i
  index := fun a b => R.query a b
  query := fun a b => R.index a b

theorem hit (v : I → V) (h : Q → V) {q : Q} {i : I} (e : R.rel q i) :
    R.read v h q = v i := by
  have ok : ∃ j, R.rel q j := ⟨i,e⟩
  rw [read,dif_pos ok,R.index ok.choose_spec e]

theorem miss (v : I → V) (h : Q → V) {q : Q} (e : ¬ ∃ i, R.rel q i) :
    R.read v h q = h q := dif_neg e

theorem twice (v : I → V) (h : Q → V) :
    R.read (R.flip.read h v) (R.read v h) = h := by
  funext q
  by_cases ex : ∃ i, R.rel q i
  · obtain ⟨i,e⟩ := ex
    exact (R.hit _ _ e).trans (R.flip.hit h v (q := i) (i := q) e)
  · rw [R.miss _ _ ex,R.miss _ _ ex]

def perm : Equiv.Perm ((I → V) × (Q → V)) where
  toFun w := (R.flip.read w.2 w.1,R.read w.1 w.2)
  invFun w := (R.flip.read w.2 w.1,R.read w.1 w.2)
  left_inv w := Prod.ext (R.flip.twice w.2 w.1) (R.twice w.1 w.2)
  right_inv w := Prod.ext (R.flip.twice w.2 w.1) (R.twice w.1 w.2)

theorem commute (A : Q → Prop) (off : ∀ q i, R.rel q i → ¬ A q)
    (v : I → V) (h z : Q → V) :
    R.read v (overlay A h z) = overlay A (R.read v h) z := by
  funext q
  by_cases ex : ∃ i, R.rel q i
  · obtain ⟨i,e⟩ := ex
    simp only [overlay,if_neg (off q i e),R.hit _ _ e]
  · simp only [overlay,R.miss _ _ ex]

#print axioms hit
#print axioms miss
#print axioms twice
#print axioms perm
#print axioms commute
end Matching
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
