import Uniform2752ChainServiceNewOrdinary
import Uniform2752ChainServiceNewJoint
import Alias29SearchRates
set_option autoImplicit false

/-! Parametric core shared by `Uniform2752ChainServiceNewLow0`, `Low1`, `Low2`.

The 2,753 modules `Low0/1/2` are 250 to 480 KB because they spell out, for each of 9 to 14 tree levels, the cells
`raw_k` (checked by `lev ... = true := by decide +kernel`), the line tables `ls_k`, the rows `rows_k` and a final
`Bill`.  Their proofs are all one of four steps (`tips`, `classic`, `linear`, `root` of `Uniform2752ChainServiceNewOrdinary`).
`Certified` is the inductive proposition "this tree shape has this table", with one constructor per step; its
hypotheses are exactly the `decide +kernel` facts of the originals, so a Low module is now a `Certified` term whose
data (`raw`, `ls`, `rows`, `bill`) is produced by the generator, never typed in Lean.  Trees that are not chains
(`Low1` reuses `s1` in `s10`) are covered because the children are arbitrary `Certified` terms.

No numeral of the 2,753 signature occurs here.  `Shape` is `Uniform2752.Trees.Shape`.  NOT compiled (no toolchain).
API assumed from the other agent's ports (read from their drafts, not compiled): `Uniform2752.Trees.Shape`
(`leaf n`, `join m C n a b` = modulus, child width, output width); `Uniform2752.Salt.{Levels, Last, step, G, Tape}`
(`Uniform2752SaltQuote`); `Uniform2752.Reuse.{fits, Line, Row, rowsOK, expand, Charge, sheet, Mon}` with the scale `S`
as an EXPLICIT first argument (`fits S m C k d`, `rowsOK S ls m d extra n p y rs`, `Charge S ls m d extra T y`)
(`Uniform2752ReusePrefixFee`, `Uniform2752ReuseLines`); `Uniform2752.Reuse.Ordinary.{prefixBound, discrete}`
(`Uniform2752ReuseGeo`).  Names the originals take from `Uniform2754ChainServiceNewGeo`/`Price` that those drafts do not
export (`ordinate`, `Tb`, `approved`, `grid`, `envelope`, `chargeBound`, `finalBill`, `Line.majorant`) are still assumed
under the same names (risk R4). -/
namespace Uniform2752.Service.Fee.Ordinary
open Uniform2752.Trees Uniform2752.Salt Uniform2752.Reuse Alias29.SearchCost ShrincsGolfCandidate.Match Finset BigOperators
open scoped Classical
noncomputable section

inductive Certified (z : ℝ) (zn wt : ℕ) : Shape → List ℕ → Prop where
  | leaf {n : ℕ} {A : List ℕ} (tb : Tb A)
      (paid : ∀ t ≤ n, zn^((wt-1)*t) * S ≤ A.getD t 0 * S^((wt-1)*t)) :
      Certified z zn wt (.leaf n) A
  | classic {l r : Shape} {A B vs : List ℕ} {b C n : ℕ}
      (left : Certified z zn wt l A) (right : Certified z zn wt r B)
      (ok : lev zn b C A B vs = true) (len : n < (full 200 vs).length) :
      Certified z zn wt (.join (2^b) C n l r) (full 200 vs)
  | linear {l r : Shape} {A B : List ℕ} {ls : List Line} {rs : List Row} {m d k C n : ℕ}
      (left : Certified z zn wt l A) (right : Certified z zn wt r B)
      (hc : 0 < C) (ha : C < A.length) (hb : C < B.length) (hm : 0 < m)
      (fit : fits S m C k d = true)
      (app : approved (grid Nat.mul zn C A B) ls = true)
      (rows : rowsOK S ls m d 0 n 0 S rs = true) :
      Certified z zn wt (.join m C n l r) (S :: expand 0 rs)

theorem Certified.table {z : ℝ} {zn wt : ℕ} (hz : 1 ≤ z) (hn : z * S ≤ zn) {s : Shape} {A : List ℕ}
    (h : Certified z zn wt s A) : Table z wt s A := by
  induction h with
  | leaf tb paid => exact _root_.Uniform2752.Service.Fee.Ordinary.tips hz hn tb paid
  | classic _ _ ok len ihl ihr =>
      exact _root_.Uniform2752.Service.Fee.Ordinary.classic hz hn ihl ihr ok len
  | linear _ _ hc ha hb hm fit app rows ihl ihr =>
      exact _root_.Uniform2752.Service.Fee.Ordinary.linear hz hn ihl ihr hc ha hb hm fit app rows

/-- The final bill: the root of a certified tree priced by a `Bill` (`checkBill`), as in `Low_i.price`. -/
theorem price_of_cert {z : ℝ} {zn za wt n : ℕ} (hz : 1 ≤ z) (hn : z * S ≤ zn) (ha : za ≤ z * S)
    {s : Shape} {A : List ℕ} (cert : Certified z zn wt s A) (J : Bill)
    (ok : checkBill za zn J A A = true) {p : ℝ} (hit : p = (J.B : ℝ) / Tt) :
    Last z wt p ((J.R : ℝ) / S) (.join (J.b + 1) J.C n s s) :=
  _root_.Uniform2752.Service.Fee.Ordinary.root hz hn ha (cert.table hz hn) (cert.table hz hn) J ok hit le_rfl

#print axioms Certified.table
#print axioms price_of_cert
end
end Uniform2752.Service.Fee.Ordinary
