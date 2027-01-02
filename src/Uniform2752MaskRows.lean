import Uniform2752MaskAverage
import Uniform2752MaskScan
/-!
# LocalRows §5: the row and its cover

docs/reduction/Uniform2754WorkerThreeLocalRows.md §5. At fixed ρ, sk, address i and old table x, the
replaced block J(i) splits as (2) into a non-draw prefix and a draw table of size 2^256. The row uses:
the prefix as `Prefix`; `short` the §2 event; addresses = the first u indices on `short`, else the u
root pairs; `State = Unit`, `request` constantly the carry t, `wide` false.

* `DrawSplit J`: `J ≃ N ⊕ Fin (2^256)` (the fixed reindexing of (2)) and `DrawSplit.equiv`.
* `unitPolicy ℓ t`: the §5 policy.
* `FirstPass ℓ J B`: the §2 construction (`short`, `pairs` off `short`, the carry) and the two premises:
  `first` (premises 1–2 via §4's prefix claim and the DrawJudge identification: off `short`, B v
  implies exhaustion of the unit policy on the root pairs) and `loss` (§§3.3–3.4: `pr short ≤ loss ℓ`).
* `FirstPass.row`, `FirstPass.toLocal`: the Row and (3) `B v → short v ∨ stops v`, pointwise, proved.
* `FirstPasses L W`, `.bounds : Bounds L W`; `nuBounds`; `law_rows : Laws (avgKeys nu (original D))
  (productFail L W)` from first passes at every ρ in the support of ν.

NAMED INPUTS: `FirstPass` per row, sk, address and old table (its fields `sp`, `short`, `pairs`,
`carry`, `first`, `loss`), and, through `law_rows`, `L` and `W`.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match (pr)
open Uniform2752.CarryPath (Policy Table)
open Uniform2752.CountScreen (data newCT)
open Alias29.SignRetry (exhausted)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000

theorem offers_lt (ℓ : ℕ) : (data ℓ).offers < 2 ^ 256 := by
  rcases ℓ with _ | _ | _ | ℓ <;> simp [Uniform2752.CountScreen.data] <;> norm_num

/-- (2): the block as non-draw cells plus the `2^256` draw packets. -/
structure DrawSplit (J : Type) where
  N : Type
  [fN : Fintype N]
  [dN : DecidableEq N]
  cells : J ≃ N ⊕ Fin (2 ^ 256)

attribute [instance] DrawSplit.fN DrawSplit.dN

def DrawSplit.equiv {J : Type} (sp : DrawSplit J) : (J → Ans) ≃ (sp.N → Ans) × Table (2 ^ 256) :=
  (Equiv.arrowCongr sp.cells (Equiv.refl Ans)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) Scan.word)))

/-- §5: `State = Unit`, `request` constantly `t`, `wide` false. -/
def unitPolicy (ℓ : ℕ) (t : Fin (newCT ℓ)) : Policy ℓ Unit :=
  ⟨fun _ _ _ => t, fun _ _ _ => false, fun _ _ _ _ => ()⟩

/-- NAMED INPUT (one per row, sk, address and old table): the §2 construction and the two
first-pass premises. -/
structure FirstPass (ℓ : ℕ) (J : Type) [Fintype J] [DecidableEq J] (B : (J → Ans) → Prop) where
  sp : DrawSplit J
  short : (sp.N → Ans) → Prop
  pairs : ∀ p, ¬ short p → (Fin (data ℓ).offers ↪ Fin (2 ^ 256))
  carry : Fin (newCT ℓ)
  first : ∀ v (h : ¬ short (sp.equiv v).1), B v →
    exhausted (unitPolicy ℓ carry).step (data ℓ).offers 14 ()
      (fun t => BitVec.ofFin ((sp.equiv v).2 (pairs _ h t))) = true
  loss : pr (fun v : J → Ans => short (sp.equiv v).1) ≤ (Uniform2753.CountScreen.Rates.loss ℓ : ℝ)

namespace FirstPass
variable {ℓ : ℕ} {J : Type} [Fintype J] [DecidableEq J] {B : (J → Ans) → Prop} (fp : FirstPass ℓ J B)

/-- The first u indices on `short`, else the root pairs. -/
def address (p : fp.sp.N → Ans) : Fin (data ℓ).offers ↪ Fin (2 ^ 256) :=
  if h : fp.short p then Fin.castLEEmb (offers_lt ℓ).le else fp.pairs p h

def row : Uniform2752.FreshRetry.Row (J → Ans) ℓ where
  Prefix := fp.sp.N → Ans
  finite := inferInstance
  inhabited := ⟨fun _ => 0⟩
  size := 2 ^ 256
  split := fp.sp.equiv
  State := Unit
  address := fp.address
  policy _ := unitPolicy ℓ fp.carry
  init _ _ := ()
  short v := fp.short (fp.sp.equiv v).1

/-- (3), pointwise. -/
theorem covers (v : J → Ans) (hB : B v) : fp.row.fails v := by
  by_cases h : fp.short (fp.sp.equiv v).1
  · exact Or.inl h
  · right
    unfold Uniform2752.FreshRetry.Row.stops Uniform2752.CarryPath.stops
    have ha : fp.address (fp.sp.equiv v).1 = fp.pairs _ h := dif_neg h
    show exhausted (unitPolicy ℓ fp.carry).step (data ℓ).offers 14 ()
      (fun t => BitVec.ofFin ((fp.sp.equiv v).2 (fp.address (fp.sp.equiv v).1 t))) = true
    rw [ha]
    exact fp.first v h hB

def toLocal : Local ℓ J B where
  row := fp.row
  covers := fp.covers
  short := fp.loss

end FirstPass

variable {D : Finset Query}

/-- NAMED INPUT. One `FirstPass` for every row, sk, address and old table. -/
structure FirstPasses (L : SecretKey → Layout D) (W : SecretKey → Witness D) where
  leaf : ∀ sk p x, FirstPass 0 ((L sk).leaf.J p)
    (fun v => p ∈ leafField (L sk) (W sk) (((L sk).leaf.place p).install x v))
  branch : ∀ sk b x, FirstPass 1 ((L sk).branch.J b)
    (fun v => b ∈ field (L sk).branch.F (W sk).branch (((L sk).branch.place b).install x v))
  suffix : ∀ sk s x, FirstPass 2 ((L sk).suffix.J s)
    (fun v => s ∈ field (L sk).suffix.F (W sk).suffix (((L sk).suffix.place s).install x v))
  top : ∀ sk t x, FirstPass 3 ((L sk).top.J t)
    (fun v => t ∈ field (L sk).top.F (W sk).top (((L sk).top.place t).install x v))

def FirstPasses.bounds {L : SecretKey → Layout D} {W : SecretKey → Witness D}
    (fp : FirstPasses L W) : Bounds L W :=
  ⟨fun sk p x => (fp.leaf sk p x).toLocal, fun sk b x => (fp.branch sk b x).toLocal,
   fun sk s x => (fp.suffix sk s x).toLocal, fun sk t x => (fp.top sk t x).toLocal⟩

/-- §5 then §5.1 at any ν: the seven moments at the product key from the first passes. -/
theorem law_rows_at {R : Type} (ν : ProbComp R) (L : SecretKey → Layout D)
    (W : R → SecretKey → Witness D) (h : ∀ ρ ∈ support ν, FirstPasses L (W ρ)) :
    Laws (avgKeys ν (original D)) (productFail L W) :=
  law_product ν L W fun ρ hρ => (h ρ hρ).bounds

/-- At §5.1's ν. -/
theorem law_rows (L : SecretKey → Layout D)
    (W : Alias29.U2754.Images.RawTable → SecretKey → Witness D)
    (h : ∀ ρ ∈ support nu, FirstPasses L (W ρ)) :
    Laws (avgKeys nu (original D)) (productFail L W) :=
  law_rows_at nu L W h

end
end Uniform2752.Reuse.Mask
