import Uniform2752ReuseGeo
import Uniform2752ReusePrefixFee
import Uniform2752SaltQuote
import Uniform2752ChainServiceNewPrice
set_option autoImplicit false
/-! 2,752 port of `Uniform2754ChainServiceNewOrdinary`. Statement-identical: `Table`, `tips`, `stepEq`, `classic`,
`linear`, `root` are all stated for an arbitrary rate `z` with `1 <= z`, `z*S <= zn` and arbitrary tables; no 2,753
numeral occurs. Only the namespace and the imports change (Geo and Price are the 2,752 ports by the other agent and
by `Uniform2752ChainServiceNewPrice` here). Uses `Uniform2752.Trees.Shape` (main). NOT compiled.
API assumed from the other agent's ports (read from their drafts, not compiled): `Uniform2752.Trees.Shape`
(`leaf n`, `join m C n a b` = modulus, child width, output width); `Uniform2752.Salt.{Levels, Last, step, G, Tape}`
(`Uniform2752SaltQuote`); `Uniform2752.Reuse.{fits, Line, Row, rowsOK, expand, Charge, sheet, Mon}` with the scale `S`
as an EXPLICIT first argument (`fits S m C k d`, `rowsOK S ls m d extra n p y rs`, `Charge S ls m d extra T y`)
(`Uniform2752ReusePrefixFee`, `Uniform2752ReuseLines`); `Uniform2752.Reuse.Ordinary.{prefixBound, discrete}`
(`Uniform2752ReuseGeo`).  Names the originals take from `Uniform2754ChainServiceNewGeo`/`Price` that those drafts do not
export (`ordinate`, `Tb`, `approved`, `grid`, `envelope`, `chargeBound`, `finalBill`, `Line.majorant`) are still assumed
under the same names (risk R4). -/

namespace Uniform2752.Service.Fee.Ordinary
open Uniform2752.Trees Uniform2752.Salt Uniform2752.Reuse Uniform2752.Reuse.Ordinary Alias29.SearchCost ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

def Table (z : ℝ) (wt : ℕ) (s : Shape) (A : List ℕ) : Prop :=
  Tb A ∧ Levels z wt s (ordinate A)

variable {z : ℝ} {zn wt C n : ℕ} {l r : Uniform2752.Trees.Shape} {A B : List ℕ}

theorem tips (hz : 1 ≤ z) (hn : z*S ≤ zn) (h : Tb A)
    (paid : ∀ t ≤ n, zn^((wt-1)*t) * S ≤ A.getD t 0 * S^((wt-1)*t)) :
    Table z wt (.leaf n) A := by
  refine ⟨h,.tip ?_⟩
  intro t ht
  have s := S_pos
  have a := (le_div_iff₀ s).mpr hn
  refine (pow_le_pow_left₀ (zero_le_one.trans hz) a _).trans ?_
  rw [ordinate,div_pow,div_le_div_iff₀ (pow_pos s _) s]
  exact_mod_cast paid t ht

theorem stepEq {m : ℕ} [NeZero m] (t : ℕ) :
    step z m C (ordinate A) (ordinate B) t =
      𝔼 h : Tape C (Fin m), cost z A B (reach h t) := by
  cases m with
  | zero => exact (NeZero.ne (0:ℕ) rfl).elim
  | succ => rfl

theorem classic (hz : 1 ≤ z) (hn : z*S ≤ zn) {b : ℕ} {vs : List ℕ}
    (a : Table z wt l A) (c : Table z wt r B)
    (ok : lev zn b C A B vs = true) (len : n < (full 200 vs).length) :
    Table z wt (.join (2^b) C n l r) (full 200 vs) := by
  obtain ⟨⟨ca,cb⟩,mon,g,f⟩ := full_ok hz hn a.1.1 c.1.1 a.1.2 c.1.2 ok
  refine ⟨⟨mon,g⟩,.join a.2 c.2 ?_⟩
  intro j hj
  rw [stepEq]
  exact (discrete (R:=Fin (2^b)) z A B j (cost_mono hz a.1.1 c.1.1 ca cb)).trans
    (f j (hj.trans_lt len))

theorem linear (hz : 1 ≤ z) (hn : z*S ≤ zn) {m d k : ℕ} {ls : List Line} {rs : List Row}
    (a : Table z wt l A) (c : Table z wt r B)
    (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
    (fit : fits S m C k d = true)
    (app : approved (grid Nat.mul zn C A B) ls = true)
    (rows : rowsOK S ls m d 0 n 0 S rs = true) :
    Table z wt (.join m C n l r) (S :: expand 0 rs) := by
  obtain ⟨mon,h⟩ := sheet rows
  refine ⟨⟨mon,rfl⟩,.join a.2 c.2 ?_⟩
  intro j hj
  letI : NeZero m := ⟨hm.ne'⟩
  rw [stepEq]
  rcases Nat.eq_zero_or_pos j with e|ht
  · subst j
    have zero (u : Tape C (Fin m)) : reach u 0 = 0 := by
      apply Nat.eq_zero_of_not_pos
      unfold reach
      rw [lt_tauH]
      simp
    simp [zero,cost,ordinate,a.1.2,c.1.2,S_pos.ne']
  exact chargeBound hz hn hc ha hb hm ht fit app (h j ht hj)

theorem root (hz : 1 ≤ z) (hn : z*S ≤ zn) {za : ℕ} (ha : za ≤ z*S)
    (a : Table z wt l A) (c : Table z wt r B)
    (J : Bill) (ok : checkBill za zn J A B = true) {p price : ℝ}
    (hit : p = (J.B:ℝ)/Tt) (final : (J.R:ℝ)/S ≤ price) :
    Last z wt p price (.join (J.b+1) J.C n l r) := by
  subst p
  exact .root a.2 c.2 ((finalBill n ok hz ha hn a.1.1 c.1.1).trans final)

#print axioms classic
#print axioms linear
#print axioms root
end
end Uniform2752.Service.Fee.Ordinary
