import Alias29PairRows
namespace Alias29.SearchCost
def tab2 : List ℕ := ShrinkPairRows2752.search 2
def tab3 : List ℕ := ShrinkPairRows2752.search 3
def tab4 : List ℕ := ShrinkPairRows2752.search 4
def tab : ℕ → List ℕ
  | 2 => tab2 | 3 => tab3 | 4 => tab4 | _ => []
def ent (r T : ℕ) : ℕ := r / (2 ^ 21) ^ T % 2 ^ 21
noncomputable def fn {β : Type} (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k m) (Nat.add n 1)
theorem fn_eq {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := rfl

def S : ℕ := 18446744073709551616
def W : ℕ := 4294967296

/-- Points: key of a length (product or sum of the two lists), cost there. -/
inductive Pl
  | nil
  | cons (p g : ℕ) (t : Pl)

/-- Product over `S`, rounded up. -/
def up (a b : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul a b) S)

/-- Costs at `2 j, 2 j + 1, ...` entries; `a = A j`, then `B j, ...` and `A (j + 1), ...`; `x` bounds `z ^ (2 j)`. -/
noncomputable def pts (key : ℕ → ℕ → ℕ) (z : ℕ) (Bs : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Pl :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → Pl) (fun _ _ _ _ => .nil)
    (fun b _ ih j x a As => fn (up (up x a) b) fun g => fn (key j j) fun p => .cons p g
      (List.rec (motive := fun _ => Pl) .nil (fun a' as _ => fn (up x z) fun x => fn (up (up x a') b) fun g =>
        fn (key (Nat.succ j) j) fun p => .cons p g (fn (up x z) fun x => fn (Nat.succ j) fun j => ih j x a' as)) As)) Bs

/-- Keep the points number `n` from a sparse set; `s` is the number of the first one. -/
noncomputable def thin (D : ℕ) (l : Pl) : ℕ → ℕ → Pl :=
  Pl.rec (motive := fun _ => ℕ → ℕ → Pl) (fun _ _ => .nil)
    (fun p g _ ih s n => fn (Nat.succ s) fun s' => cond (Nat.beq s n)
      (.cons p g (fn (Nat.add s' (Nat.div s D)) fun n => ih s' n)) (ih s' n)) l

/-- Drop the points with key at most `X`. -/
noncomputable def dropP (X : ℕ) (l : Pl) : Pl :=
  Pl.rec (motive := fun _ => Pl) .nil (fun p g t ih => cond (Nat.ble p X) ih (.cons p g t)) l

noncomputable def lastG (l : Pl) : ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ) (fun d => d) (fun _ g _ ih _ => ih g) l

noncomputable def headP (l : Pl) : ℕ := Pl.rec (motive := fun _ => ℕ) S (fun p _ _ _ => p) l

/-- One point. -/
noncomputable def one (v g q acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  fn v fun v => cond (Nat.blt v q) (fn (Nat.add acc (Nat.mul g (Nat.sub q v))) fun acc => k v acc) (k q acc)

/-- Mean cost over all points of a list. -/
noncomputable def run (u : ℕ → ℕ) (gE : ℕ) (l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun q acc => Nat.add acc (Nat.mul q gE)) (fun p g _ ih q acc => one (u p) g q acc ih) l

/-- The same over `l` up to the key `pc`, then over `cs`. -/
noncomputable def run1 (u : ℕ → ℕ) (gE pc : ℕ) (cs l : Pl) : ℕ → ℕ → ℕ :=
  Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
    (fun p g _ ih q acc => cond (Nat.blt p pc) (one (u p) g q acc ih) (run u gE cs q acc)) l

/-- The same with rows of the pair table. -/
noncomputable def run0 (u : ℕ → ℕ) (gE pc T : ℕ) (cs : Pl) (rs : List ℕ) : Pl → ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => Pl → ℕ → ℕ → ℕ) (run1 u gE pc cs)
    (fun r _ ih l => Pl.rec (motive := fun _ => ℕ → ℕ → ℕ) (run u gE cs)
      (fun p g t _ q acc => cond (Nat.blt p pc)
        (one (u p) g q acc fun q acc => one (Nat.mul (ent r T) 4096) g q acc (ih t)) (run u gE cs q acc)) l) rs

/-- One-sided Chebyshev bound, `X = (T - 1) c`, `c1 = c - 1`. -/
noncomputable def cheb (X c1 p : ℕ) : ℕ := cond (Nat.ble p X) W
  (fn (Nat.mul p c1) fun v => fn (Nat.sub p X) fun d => Nat.succ (Nat.div (Nat.mul v W) (Nat.add v (Nat.mul d d))))

/-- Check the bounds `vs` for `T, ...`; each holds back to the one before. -/
noncomputable def cells (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl → Pl → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Pl → Pl → Bool) (fun _ _ _ _ => true)
    (fun v _ ih T pv l cs => fn (Nat.mul (Nat.pred T) c) fun X => fn (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
      (fun (l cs : Pl) => fn (headP cs) fun pc =>
        cond (Nat.ble pv v) (cond (Nat.ble
          (cond (Nat.ble T 80) (run0 (cheb X (Nat.pred c)) gE pc (Nat.pred T) cs rs G W 0) (run1 (cheb X (Nat.pred c)) gE pc cs l W 0))
          (Nat.mul v W)) (fn (Nat.add T (cond (Nat.blt T D) 1 (Nat.div T D))) fun T => ih T v l cs) false) false)
        (dropP X l) (dropP thr cs)) vs

/-- Expand: one entry for each `j`. `T` is the last index of the next cell, `k` copies of the value go up to it. -/
def expd (D : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | v :: vs, T, k => List.replicate k v ++ expd D vs (T + (if T < D then 1 else T / D)) (if T < D then 1 else T / D)

/-- Table from its cells: `j = 0`, then `1, 2, ...`. -/
def full (D : ℕ) (vs : List ℕ) : List ℕ := S :: expd D vs 1 1

/-- Rows of the pair table from two entries on. -/
def prow (b : ℕ) : List ℕ := (tab b).tail.tail

/-- Points from two entries on, for lists of at most `C`. -/
noncomputable def grid (key : ℕ → ℕ → ℕ) (z C : ℕ) (A B : List ℕ) : Pl :=
  pts key z (B.tail.take C) 1 (up z z) (A.getD 1 0) (A.tail.tail.take (C - 1))

/-- One level: matched bits `b`, tables `A`, `B` of the children with lists of at most `C`, cells `vs`. -/
noncomputable def lev (z b C : ℕ) (A B vs : List ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => fn (lastG G 0) fun gE => cells (2 ^ b) gE 200 (match b with | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
      (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)

noncomputable def pwU (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (ih (Nat.div n 2)) fun r => cond (Nat.beq (Nat.mod n 2) 1) (up (up r r) x) (up r r)) f

def dn (a b : ℕ) : ℕ := Nat.div (Nat.mul a b) S
noncomputable def pwL (x f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => S)
    (fun _ ih n => fn (ih (Nat.div n 2)) fun r => cond (Nat.beq (Nat.mod n 2) 1) (dn (dn r r) x) (dn r r)) f
noncomputable def ur (c s : ℕ) : ℕ := fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.ble n (Nat.min c 8191))
  (Nat.succ (Nat.div (pwU (S - S * ((2 * c * m - m * m) * (c - n)) / (2 * c * c * c)) 13 n) W)) W
noncomputable def rt (z b C : ℕ) (A B : List ℕ) (R : ℕ) : Bool :=
  Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
    (fun G => Nat.ble (run (ur (2 ^ b)) (lastG G 0) (thin 400 G 2 2) W 0) (R * W)) (grid Nat.add z C A B)
def fa (σ K r m : ℕ) : ℕ := σ + (K - σ) * (r + m - 1) / (r * m) + 1

/-- Chance, over `W`, of no accepted pair after `s` entries, with `r` residues. `E0` bounds `exp (-y / r)`, `E1` bounds `exp (y ^ 2 / (2 r))`, both over `S`. -/
noncomputable def uv (r E0 E1 s : ℕ) : ℕ := fn ((s + 1) / 2) fun n => fn (s / 2) fun m => cond (Nat.blt 0 m && Nat.ble n 8191)
  (fn (pwU E1 39 (n * (m * m))) fun K => fn (fa S K r m) fun F => up (pwU E0 26 (n * m)) F / W + 1) W
structure Jn where
  (b C B yn yu E0 E1 R0 R : ℕ)

/-- `1` over the scale of the accepted share. -/
def Tt : ℕ := 2 ^ 144

/-- The rate lies between `za` and `zn`. -/
noncomputable def Jn.ok (J : Jn) (za zn : ℕ) : Bool :=
  Nat.ble J.B Tt && (Nat.blt 0 J.yn && (Nat.ble (J.yn * Tt + (Tt - J.B) * zn) (S * Tt) && (Nat.ble (S * Tt) (J.yu * Tt + (Tt - J.B) * za) &&
  (Nat.ble J.yu S && (Nat.ble (2 ^ J.b * 2 ^ J.b * S * S + J.yn * J.yn) (2 ^ J.b * 2 ^ J.b * J.E0 * S + 2 ^ J.b * S * J.yn) &&
  (Nat.ble (S * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S) + (2 * 2 ^ J.b * S * S) * (J.yu * J.yu) + (J.yu * J.yu) * (J.yu * J.yu)))
    (J.E1 * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S))) &&
  Nat.ble (J.B * zn * J.R0) (J.R * Tt * J.yn)))))))
noncomputable def rtU (za zn : ℕ) (J : Jn) (A D : List ℕ) : Bool :=
  J.ok za zn && (Nat.blt J.C A.length && Nat.blt J.C D.length && Nat.blt 0 J.C &&
    (fun G => Nat.ble (run (uv (2 ^ J.b) J.E0 J.E1) (lastG G 0) (thin 400 G 2 2) W 0) (J.R0 * W)) (grid Nat.add zn J.C A D))
#print axioms fn_eq
end Alias29.SearchCost
