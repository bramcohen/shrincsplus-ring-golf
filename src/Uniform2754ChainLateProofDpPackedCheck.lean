import Mathlib.Tactic.Eval
import Uniform2754ChainLateProofDpPacked
import Uniform2754ChainLateProofDpCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open _root_.Uniform2754.ProfileFit.Packed
noncomputable section

def packedCost (j : Fin 44) (n : ℕ) (p : Profile) : ℕ :=
  let x := poly p n
  let h := span j.val
  ∑ l : Fin 9, if 40 ≤ j.val ∨ l.val+3 ≤ (if j.val ≤ 35 then min 10 (43-j.val) else 10)
    then 0 else ∑ m ∈ tableSizes n h l,
      let d := tableDegree h m
      shapeCount h m * (_root_.Uniform2754.ProfileFit.Packed.digit x d * fact d) * 2048^(n-d)

def packedTest (j : Fin 44) (n u h z top bot : ℕ) :=
  (List.range (n+1)).all fun a => (List.range 4).all fun b => (List.range 2).all fun c =>
    if b+c > a then true else
    decide (packedCost j n ⟨a,b,c⟩ * bot * 4096^(a+b+c) ≤ top * u^a * h^b * z^c)

def packedScale (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℚ :=
  scale k i * 2 * leafFactor (i.val+1) (j.val+1) * Load.unitCap k / 2048^(i.val+1)

def packedPrice (j : Fin 44) (k : Fin 3) (i : Fin 28) (top bot : ℕ) :=
  packedScale j k i * ((top : ℚ) / bot)

def packedReceipt (j : Fin 44) (k : Fin 3) (i : Fin 28) (u h z top bot cap ticks : ℕ) :=
  packedTest j (i.val+1) u h z top bot && decide (0 < bot) &&
    decide (degreeScale k.val (j.val+1) = 1) &&
    decide (packedPrice j k i top bot * ((cap:ℚ)/2^256) ≤ (ticks:ℚ))

theorem packedTest_spec {j : Fin 44} {n u h z top bot : ℕ}
    (ck : packedTest j n u h z top bot = true) {p : Profile} (hp : p ∈ grid n)
    (valid : p.high+p.mid ≤ p.recent) :
    packedCost j n p * bot * 4096^(p.recent+p.high+p.mid) ≤
      top * u^p.recent * h^p.high * z^p.mid := by
  rcases Finset.mem_image.mp hp with ⟨⟨a,b,c⟩,hg,rfl⟩
  simp only [mem_product,mem_range] at hg
  simp only [packedTest,List.all_eq_true,List.mem_range] at ck
  change b+c ≤ a at valid
  have test := ck a hg.1 b hg.2.1 c hg.2.2
  rw [if_neg (not_lt_of_ge valid)] at test
  exact of_decide_eq_true test

#print axioms packedTest_spec
end

def d90 (s : String) : ℕ :=
  s.toList.foldl (fun acc ch =>
    let v := ch.toNat
    let d := if v < 44 then v - 35 else if v < 92 then v - 37 else v - 38
    acc * 89 + d) 0

inductive ETree where
  | leaf (i u h z top bot : ℕ)
  | node (l r : ETree)

def eTreeToExpr : ETree → Lean.Expr
  | .leaf i u h z top bot =>
    Lean.mkApp6 (Lean.mkConst ``ETree.leaf)
      (Lean.mkRawNatLit i) (Lean.mkRawNatLit u) (Lean.mkRawNatLit h)
      (Lean.mkRawNatLit z) (Lean.mkRawNatLit top) (Lean.mkRawNatLit bot)
  | .node l r => Lean.mkApp2 (Lean.mkConst ``ETree.node) (eTreeToExpr l) (eTreeToExpr r)

instance : Lean.ToExpr ETree where
  toExpr := eTreeToExpr
  toTypeExpr := Lean.mkConst ``ETree

def ETree.get : ℕ → ETree → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | _, .leaf i u h z top bot, _ => (i, u, h, z, top, bot)
  | 0, _, _ => (0, 0, 0, 0, 0, 0)
  | d + 1, .node l r, idx => if idx % 2 == 0 then l.get d (idx / 2) else r.get d (idx / 2)

def buildETreePairs : List ETree → List ETree × List ETree
  | [] => ([], [])
  | [x] => ([x], [.leaf 0 0 0 0 0 0])
  | x :: y :: rest =>
    let p := buildETreePairs rest
    (x :: p.1, y :: p.2)

def buildETree6 : ℕ → List ETree → ETree
  | 0, x :: _ => x
  | _, [] => .leaf 0 0 0 0 0 0
  | d + 1, xs =>
    let p := buildETreePairs xs
    .node (buildETree6 d p.1) (buildETree6 d p.2)

def decEnvGo (u0 h0 z0 : ℕ) : List String → List ETree
  | [] => []
  | item :: rest =>
    match (item.splitOn ",").map d90 with
    | [i, top, bot] => .leaf i u0 h0 z0 top bot :: decEnvGo u0 h0 z0 rest
    | [i, u, h, z, top, bot] => .leaf i u h z top bot :: decEnvGo u h z rest
    | _ => decEnvGo u0 h0 z0 rest

def decEnv (s : String) : ETree :=
  buildETree6 5 (decEnvGo 0 0 0 (s.splitOn "!"))

def checkEnv (j : Fin 44) (n : ℕ) (tr : ETree) : Bool :=
  (List.range n).all fun m =>
    let r := tr.get 5 m
    packedTest j (r.1 + 1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 &&
      decide (0 < r.2.2.2.2.2)

theorem checkEnv_get {j : Fin 44} {n : ℕ} {tr : ETree}
    (ok : checkEnv j n tr = true) {m : ℕ} (hm : m < n) :
    packedTest j ((tr.get 5 m).1 + 1) (tr.get 5 m).2.1 (tr.get 5 m).2.2.1
      (tr.get 5 m).2.2.2.1 (tr.get 5 m).2.2.2.2.1 (tr.get 5 m).2.2.2.2.2 = true ∧
      0 < (tr.get 5 m).2.2.2.2.2 := by
  simp only [checkEnv, List.all_eq_true, List.mem_range] at ok
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using ok m hm

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
