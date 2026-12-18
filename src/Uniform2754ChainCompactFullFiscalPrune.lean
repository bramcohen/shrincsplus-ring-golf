import Uniform2754ChainCompactFullFiscal
namespace Uniform2754.ChainCompact.Full.Fiscal
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option exponentiation.threshold 220000

def pruned (p d N n w cap : ℕ) (v : ℕ → ℕ) :=
  canon (n-w) fun z =>
    End.sumN (min w cap) fun a =>
      End.sumN (min z (cap-a)) fun b =>
        canon (a+b) fun m =>
          if v m = 0 then 0 else
            w.choose a * 2^a * z.choose b * p^b * d^(N-b) * v m

theorem pruned_eq (p d N n w cap : ℕ) (v : ℕ → ℕ) :
    pruned p d N n w cap v = Clip.short p d 2 N n w cap v := by
  simp only [pruned,Clip.short,canon_eq]
  apply congrArg (End.sumN _)
  funext a
  apply congrArg (End.sumN _)
  funext b
  split
  · rename_i h;rw [h,mul_zero]
  rfl

def fast (book : Book) (c : Selection.Rates) (q u b k x y h w : ℕ) :=
  (canon (c.h+w) fun z =>
    payment c.p c.d c.N z (factor u b k (2*(x+y)+h)) (high book q u b k)) +
    End.sumN (min c.h (8-k)) (fun l =>
      c.h.choose l * pruned c.p c.d c.N c.n w (8-k-l) (spill book q u b k x y h l))

theorem fast_eq (book : Book) (c : Selection.Rates) (q u b k x y h w : ℕ) :
    fast book c q u b k x y h w = Panel.fixedCost c q u b k x y h w := by
  rw [←fixed_eq book]
  simp only [fast,fixed,Clip.clipped,pruned_eq]

#print axioms fast_eq
end Uniform2754.ChainCompact.Full.Fiscal
