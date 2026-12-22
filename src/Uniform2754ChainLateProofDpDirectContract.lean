import Uniform2754ChainLateProofDpDirectSupport
import Uniform2754ChainPrefixProofSparse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Grouped
open Finset

/-- One product per total degree. Coefficients at early split e occupy
digit e in the output. -/
def line (s : ℕ) (A : Deck) (N k d : ℕ) (i : Bool) (S : Slots) : Cell :=
  _root_.Uniform2754.DirectKernel.checked s (d+1) ((k+d+1)*6)
    (fun h => _root_.Alias29.PairLite.flat (atCell A N k h (d-h) i)) (cellAt S)

def entry (s e : ℕ) (v : Cell) : Cell := v.map (_root_.Uniform2754.DirectKernel.slice s e)

theorem lineOK (s : ℕ) (A : Deck) (N bits k d : ℕ) (i : Bool) (S : Slots) (G : Gain)
    (h : ∀ o t r, Sound (S o t r) (G o t r)) (e : ℕ) (he : e ≤ d) :
    Sound (entry s e (line s A N k d i S)) (applyPacked A bits N k d i G e) := by
  intro t ht
  unfold entry at ht
  cases hv : line s A N k d i S with
  | none => simp [hv] at ht
  | some z =>
    simp only [hv, Option.map_some, Option.some.injEq] at ht
    rw [← ht, applyPacked, _root_.Alias29.PairLite.dotEq _ _ _ _ _ _ (by omega)]
    exact (_root_.Uniform2754.DirectKernel.checked_eq (by omega : 0 < (k+d+1)*6)
      (v := _root_.Alias29.PairLite.flat G) (fun j => h _ _ _) hv e (by omega)).symm

def contract (s : ℕ) (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) : Cell :=
  entry s e (line s A N k (e+l) i S)

theorem contractOK (s : ℕ) (A : Deck) (N bits k e l : ℕ) (i : Bool) (S : Slots) (G : Gain)
    (h : ∀ o t r, Sound (S o t r) (G o t r)) :
    Sound (contract s A N k e l i S) (applyPacked A bits N k (e+l) i G e) :=
  lineOK s A N bits k (e+l) i S G h e (by omega)

#print axioms contractOK
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Grouped
