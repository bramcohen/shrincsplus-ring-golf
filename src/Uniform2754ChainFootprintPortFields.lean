import Uniform2754ChainFootprintPort
import Uniform2754ChainFootprintGatherSource

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Port
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def physical (N u b : ℕ) : Deck := fun e l i o t =>
  let a : Fin 3 := ⟨t%3, Nat.mod_lt _ (by decide)⟩
  (radixFor u b e l (N-(e+l)) i o a, slab u b e l (N-(e+l)) i o a)

def prefixDeck (A : Deck) (N u b stop : ℕ) : Deck := fun e l i o t =>
  if e+l < stop then A e l i o t else physical N u b e l i o t

def Before (A : Deck) (N u b stop : ℕ) :=
  ∀ e l, e+l ≤ N → e+l < stop → ∀ i o (a : Fin 3),
    A e l i o a.val = (radixFor u b e l (N-(e+l)) i o a, slab u b e l (N-(e+l)) i o a)

theorem prefix_agrees {A : Deck} {N u b stop : ℕ} (h : Before A N u b stop) :
    Agrees (prefixDeck A N u b stop) N u b := by
  intro e l le i o a
  rw [prefixDeck]
  split
  · rename_i lt
    exact h e l le lt i o a
  · simp only [physical,Nat.mod_eq_of_lt a.isLt,Fin.eta]

theorem before_of_agrees {A : Deck} {N u b : ℕ} (h : Agrees A N u b) (stop : ℕ) :
    Before A N u b stop := fun e l le _ => h e l le

def rates (N u b d : ℕ) (i o : Bool) : Coefficients :=
  let p := Gather.boundPair u b N d i o
  grid N p.1 p.2

def Prices (A : Deck) (N u b : ℕ) :=
  ∀ d i o, Hits A N d i o (rates N u b d i o)

theorem Prices.hit {A : Deck} {N u b d : ℕ} {i o : Bool} {g : Coefficients}
    (p : Prices A N u b)
    (f : ∀ k : Fin (N-d+1), ∀ s : Fin (k.val+d+1),
      rates N u b d i o k.val s.val = g k.val s.val) :
    Hits A N d i o g :=
  (p d i o).change f

theorem physical_agrees (N u b : ℕ) : Agrees (physical N u b) N u b := by
  intro e l _ i o a
  simp only [physical,Nat.mod_eq_of_lt a.isLt,Fin.eta]

#print axioms physical_agrees

theorem prices {A : Deck} {N u b : ℕ} (h : Agrees A N u b) : Prices A N u b := by
  intro d i o k s hk hs
  exact Gather.combined i o h hk hs

#print axioms prices

#print axioms prefix_agrees
#print axioms Prices.hit

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Port

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
open Sparse
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def image (N u b d w : ℕ) (i o : Bool) :=
  let R := 2^w
  fast u b d R (R^(N+1)) (N-d) i o

theorem flat_read (N k s w Z : ℕ) (hs : s ≤ N) :
    read N k s (2^w) Z = Index.digit w Z (k*(N+1)+s) := by
  simp only [read,Index.digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
  have cut (y : ℕ) : y % (2^w)^(N+1) / (2^w)^s % (2^w) = y / (2^w)^s % (2^w) := by
    have shape : (2^w)^(N+1) = (2^w)^s * ((2^w)*(2^w)^(N-s)) := by
      rw [←pow_succ',←pow_add,show s+(N-s+1)=N+1 by omega]
    rw [shape,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
  rw [cut,Nat.div_div_eq_div_mul,←pow_mul,←pow_add,←pow_mul]
  rw [show w*((N+1)*k+s)=(k*(N+1)+s)*w by ring]

theorem image_eq (A : Deck) (N u b d w k s : ℕ) (i o : Bool)
    (rows : Rows A N u b)
    (lifted : ∀ R T, Lifted u b R T (N-d)) (thin : ∀ R T, Thin u b R T (N-d))
    (covered : Covered u b (N-d))
    (lim : budget u b d (N-d) i < 2^w) (hk : k+d ≤ N) (hs : s ≤ k+d) :
    Port.fields N w (image N u b d w i o) k s = Blend.combine A N k d i o s := by
  have conv (R T) := pooled_grid A N u b d R T i o rows (by omega) (lifted R T) (thin R T)
  have bound := lt_of_le_of_lt (bounded u b d (N-d) i o covered (lifted 1 1)) lim
  rw [conv] at bound
  rw [Port.fields,← flat_read _ _ _ _ _ (by omega),image,fast_eq _ _ _ _ _ _ _ _ (lifted _ _),conv]
  exact grid_read N d (fun k s => Blend.combine A N k d i o s) k s _ hk hs bound

def Images (A : Deck) (N u b : ℕ) :=
  ∀ d w i o, budget u b d (N-d) i < 2^w →
    Port.Hits A N d i o (Port.fields N w (image N u b d w i o))

theorem Images.hit {A : Deck} {N u b d w : ℕ} {i o : Bool} {Z : ℕ}
    (h : Images A N u b) (lim : budget u b d (N-d) i < 2^w)
    (ok : image N u b d w i o = Z) : Port.Hits A N d i o (Port.fields N w Z) := by
  rw [←ok]
  exact h d w i o lim

theorem images {A : Deck} {N u b : ℕ} (h : Agrees A N u b) : Images A N u b := by
  intro d w i o bound k s hk hs
  exact image_eq A N u b d w k s i o (rows h) (fun R T => lifted u b R T _)
    (fun R T => thin u b R T _) (covered u b _) bound hk hs

#print axioms images

#print axioms image_eq
#print axioms Images.hit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
