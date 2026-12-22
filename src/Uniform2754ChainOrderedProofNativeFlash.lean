import Uniform2754ChainOrderedProofNativeFlat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
open Contacts Paths Finset Batch
open _root_.Alias29 _root_.Alias29.CDF RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def combine (rows : ℕ → List Atom) : ℕ → List Atom
  | 0 => []
  | n+1 => combine rows n ++ rows n

theorem combineSum (rows : ℕ → List Atom) (n : ℕ) (pay : Atom → ℤ)
    (f : ℕ → ℤ) (w : ℤ) (h : ∀ a, f a = w * ((rows a).map pay).sum) :
    FastRows.total f n = w * ((combine rows n).map pay).sum := by
  induction n with
  | zero => simp [FastRows.total,combine]
  | succ n ih =>
    rw [FastRows.total,ih,h,combine,List.map_append,List.sum_append,mul_add]

def atoms (i a j neg : Bool) : List Atom :=
  combine (fun x => combine (fun y => combine (point i a j neg x y) 10) 10) 10

def compact (i a j : Bool) (e l R T L : ℕ) (v : List Atom) :=
  let c := coeff i a j e l
  if c=0 then 0 else ( (c:ℤ) * (v.map (bill (e-(power i+power a)) (l-power j) R T L)).sum).toNat

theorem compactEq (i a j neg : Bool) (e l R T L : ℕ) :
    part 8 (fun t => if t then l else e) R T L neg i a j =
      compact i a j e l R T L (atoms i a j neg) := by
  let pay := bill (e-(power i+power a)) (l-power j) R T L
  let p := fun t : Bool => if t then l else e
  let f := row 8 p R T L neg ![i,a,j,false] ![a,j,false,false]
  let w : ℤ := coeff i a j e l
  have h :
      FastRows.total (fun x => FastRows.total (fun y => FastRows.total (f x y) 10) 10) 10 =
      w * ((atoms i a j neg).map pay).sum := by
    unfold atoms
    refine combineSum _ _ _ _ _ (fun x => ?_)
    refine combineSum _ _ _ _ _ (fun y => ?_)
    exact combineSum _ _ _ _ _ (fun z => rowPrice i a j neg x y z e l R T L)
  change (FastRows.total (fun x => FastRows.total (fun y => FastRows.total (f x y) 10) 10) 10).toNat = _
  rw [h,compact]
  split
  · rename_i z; simp [w,z]
  rfl

abbrev Bank := Bool → Bool → Bool → Bool → List Atom
def rapid (B : Bank) (L : ℕ) (neg : Bool) (e l R T : ℕ) (i flag : Bool) :=
  let term := fun a j => compact i a j e l R T L (B i a j neg)
  (if flag then term true true + term true false + term false true else 0) +
  (if i=flag then term false false else 0)

def cell (B : Bank) (L : ℕ) (neg : Bool) (e l : ℕ) (i flag : Bool) :=
  let X := rapid B L neg e l 1 1 i flag + 1
  (X,rapid B L neg e l X (X^(L+e+l+1)) i flag)

theorem cellEq {B : Bank} (h : B=atoms) (L : ℕ) (neg : Bool) (e l : ℕ) (i flag : Bool) :
    cell B L neg e l i flag = record 8 L neg e l i flag := by
  simp only [cell,record,rapid,run,h,compactEq]

#print axioms cellEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
