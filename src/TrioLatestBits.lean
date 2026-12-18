import TrioWindowMarked
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace Window.Latest

def slack (g : Gaps) := 43-latePoint g
def outgoing (v : Wire) (t : ℕ) : Fin 2 :=
  ⟨prefixNum v (t+1)%2,Nat.mod_lt _ (by decide)⟩

theorem advance (x y : Wire) (t : ℕ) (h : t<44)
    (e : coord x t=coord y t) (u : outgoing x t=outgoing y t) :
    coord x (t+1)=coord y (t+1) := by
  have recu (v : Wire) : prefixNum v (t+1)/2=prefixNum v t := by
    unfold prefixNum
    rw [Nat.div_div_eq_div_mul,←pow_succ,show 44-(t+1)+1=44-t by omega]
  have a := recu x
  have b := recu y
  simp only [outgoing,coord,Fin.mk.injEq] at e u ⊢
  omega

theorem reconstruct {u v n : ℕ} (a : u/2^n%2=v/2^n%2) (b : u%2^n=v%2^n) :
    u%2^(n+1)=v%2^(n+1) := by
  have step (z : ℕ) : z%2^(n+1)=2^n*(z/2^n%2)+z%2^n := by
    have h := Nat.div_add_mod (z%(2^n*2)) (2^n)
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at h
    rw [pow_succ,h]
  rw [step,step,a,b]

theorem takeOne (v : Wire) (t n : ℕ) (h : t+11+n≤44) :
    prefixNum v (t+11+n)/2048/2^(n-1)%2=(outgoing v t).val ∨ n=0 := by
  by_cases e : n=0
  · exact .inr e
  left
  simp only [outgoing,prefixNum]
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,show 2048=(2:ℕ)^11 by decide,
    ←pow_add,←pow_add,show 44-(t+11+n)+(11+(n-1))=44-(t+1) by omega]

abbrev Thin (g : Gaps) := Fin (2^g.1.val) × Fin (2^(g.2.1.val-1)) × Fin (2^(g.2.2.val-1)) ×
    Fin (2^(leftover g - min (slack g) 1))
def thin (g : Gaps) (v : Wire) : Thin g :=
  ((extra g v).1,⟨prefixNum v (midPoint g)/2048%2^(g.2.1.val-1),Nat.mod_lt _ (by positivity)⟩,
    ⟨prefixNum v (latePoint g)/2048%2^(g.2.2.val-1),Nat.mod_lt _ (by positivity)⟩,
    ⟨v.val%2^(leftover g - min (slack g) 1),Nat.mod_lt _ (by positivity)⟩)

def slots (g : Gaps) := min g.2.1.val 1 + min g.2.2.val 1 + min (slack g) 1
theorem count (g : Gaps) (h : validGap g) : Fintype.card (Thin g)*2^(slots g)=2^15 := by
  simp only [Thin,Fintype.card_prod,Fintype.card_fin,←pow_add]
  congr 1
  unfold validGap latePoint midPoint checkpoints at h
  unfold slots slack leftover latePoint midPoint checkpoints
  omega

theorem recover (x y : Wire) (t n : ℕ) (h : t+11+n ≤ 44)
    (a : n>0 → outgoing x t=outgoing y t)
    (b : prefixNum x (t+11+n)/2048%2^(n-1)=prefixNum y (t+11+n)/2048%2^(n-1)) :
    prefixNum x (t+11+n)/2048%2^n=prefixNum y (t+11+n)/2048%2^n := by
  by_cases e : n=0
  · simp [e,Nat.mod_one]
  have f := reconstruct ((((takeOne x t n h).resolve_right e).trans
    (congrArg Fin.val (a (by omega)))).trans ((takeOne y t n h).resolve_right e).symm) b
  rwa [show n-1+1=n by omega] at f

theorem thinInj (g : Gaps) (h : validGap g) (x y : Wire)
    (e : triple g x=triple g y)
    (a : g.2.1.val>0 → outgoing x (checkpoints g)=outgoing y (checkpoints g))
    (b : g.2.2.val>0 → outgoing x (midPoint g)=outgoing y (midPoint g))
    (c : slack g>0 → outgoing x (latePoint g)=outgoing y (latePoint g))
    (f : thin g x=thin g y) : x=y := by
  simp only [thin,Prod.mk.injEq,Fin.mk.injEq] at f
  have ht : latePoint g≤43 := h
  have hm : midPoint g≤44 := by unfold latePoint at ht; omega
  apply tripleInj g h x y e
  refine Prod.ext f.1 (Prod.ext (Fin.ext (recover x y _ _ hm a f.2.1))
    (Prod.ext (Fin.ext (recover x y _ _ (show latePoint g≤44 by omega) b f.2.2.1)) (Fin.ext ?_)))
  change x.val%2^leftover g=y.val%2^leftover g
  by_cases u : slack g=0
  · simpa [u] using f.2.2.2
  have q := congrArg Fin.val (c (by omega))
  change x.val/2^(44-(latePoint g+1))%2=y.val/2^(44-(latePoint g+1))%2 at q
  have l := f.2.2.2
  rw [show leftover g-min (slack g) 1=44-(latePoint g+1) by unfold leftover;omega] at l
  rw [show leftover g=44-(latePoint g+1)+1 by unfold leftover;omega]
  exact reconstruct q l

#print axioms thinInj
end Window.Latest
end
end Short2755.Primary.TrioCross
