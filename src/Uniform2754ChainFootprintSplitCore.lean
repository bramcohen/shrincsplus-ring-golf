import Uniform2754ChainFootprintPortProposal

/-! Keep the original split and both output flags. Replace the full four-way
    scan by the same sum over the support of the stored histogram. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Split
open _root_.Alias29
set_option maxHeartbeats 2200000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

abbrev Cell := ℕ × ℕ
abbrev Line := Cell × Cell × Cell × Cell

def get (z : Line) (i : Bool) (t : ℕ) : Cell :=
  if i then if t=2 then z.2.2.2 else (1,0)
  else if t=0 then z.1 else if t=1 then z.2.1 else z.2.2.1

def soft (u b : ℕ) (n : Bool → ℕ) (v : Bool) (R T L : ℕ)
    (m d : PairLite.Mask) :=
  if PairLite.freeAt u b 0 n v R m = 0 then 0 else
  (wrap (fun x y z w =>
    let a := PairLite.calcOrient b d x y z w
    if a = 0 then 0 else
      a * (PairLite.calcTerm u b 0 n v R m x y z w *
        geom (T*PairLite.center b R x y z w) L : ℕ)) (points b)).toNat

theorem soft_eq : soft = PairLite.gathered := by
  funext u b n v R T L m d
  simp only [soft,geom_eq,wrap_ok,PairLite.gathered,PairLite.summed]

def rate (u b e l R T L : ℕ) (i o : Bool) (tag : ℕ) :=
  let n := fun j : Bool => if j then l else e
  eight fun a c r =>
    let g := fun v => soft u b n v R T L (first i a c r) (first a c r o)
    if i || a || c || r then (if tag=2 then g false else 0)
    else if tag=0 then 4*g true else if tag=1 then 2*(g false-g true) else 0

theorem rate_eq : rate = Kernel.matrix := by
  unfold rate
  rw [soft_eq]
  rfl

def row (N u b e l : ℕ) (i o : Bool) (t : ℕ) : Cell :=
  let L := N-(e+l)
  let R := rate u b e l 1 1 L i o t + 1
  (R, rate u b e l R (R^(L+e+l+1)) L i o t)

theorem row_eq (N u b e l : ℕ) (i o : Bool) (t : Fin 3) :
    row N u b e l i o t.val =
      (radixFor u b e l (N-(e+l)) i o t, slab u b e l (N-(e+l)) i o t) := by
  unfold row
  rw [rate_eq]
  rfl

abbrev Check (N u b e l : ℕ) (o : Bool) (z : Line) :=
  ∀ (i : Bool) (t : Fin 3), get z i t.val = row N u b e l i o t.val

#print axioms row_eq

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Split
