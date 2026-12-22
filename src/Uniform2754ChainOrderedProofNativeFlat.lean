import Uniform2754ChainOrderedProofNativeThirdBank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
open Contacts Paths Finset Batch
open _root_.Alias29 _root_.Alias29.CDF RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

abbrev Coeff := ℕ × ℕ
abbrev Atom := ℤ × Coeff × Coeff × Coeff × Coeff × Coeff × Coeff

def join (p q : Coeff) : Coeff := (p.1+q.1,p.2+q.2)
def asked (v : Bool) (p : Coeff) : Coeff :=
  if v then (32400+p.1,p.2) else (1,0)
def point (i a j neg : Bool) (x y z : ℕ) : List Atom :=
  let d : Masks.Mask := ![a,j,false,false]
  let fee := sideWeight neg (signProduct (clipWord 2 d) (markSlot 8 ![x,y,z,0]))
  let w := marg3 8 x y z * (fee:ℤ)
  if w=0 then [] else
    let s := seat 8 x y z
    [(w,s.core,join (s.offers 0) (s.offers 1),join (s.offers 2) (s.offers 3),
      asked i (s.offers 0),asked a (s.offers 1),asked j (s.offers 2))]
def bill (e l R T L : ℕ) : Atom → ℤ :=
  fun (w,s,A,B,u,v,h) =>
    w * ((atRadix R A ^ e * atRadix R B ^ l *
      (atRadix R u * atRadix R v * atRadix R h) * PairLite.series (T*atRadix R s) L : ℕ):ℤ)
def power (t : Bool) := if t then 2 else 0
def factor (t : Bool) := if t then 259200 else 2
def coeff (i a j : Bool) (e l : ℕ) :=
  (if i || a || j then 1 else 4) * (l.descFactorial (power j) *
    e.descFactorial (power i+power a)) * (factor i * (factor a * (factor j * 2)))

theorem addEq (R : ℕ) (u v : Coeff) :
    atRadix R (join u v) = atRadix R u + atRadix R v := by
  simp only [join,atRadix]
  ring

theorem askEq (v : Bool) (R : ℕ) (p : Coeff) :
    (if v then 128*radix 8*(16*radix 8+atRadix R p) else 2) =
      factor v * atRadix R (asked v p) := by
  cases v
  · simp [factor,atRadix,asked]
  change 259200*(32400+atRadix R p) = 259200*atRadix R (32400+p.1,p.2)
  rw [atRadix,atRadix,add_assoc]

theorem rowPrice (i a j neg : Bool) (x y z e l R T L : ℕ) :
    row 8 (fun t => if t then l else e) R T L neg ![i,a,j,false] ![a,j,false,false] x y z =
    (coeff i a j e l:ℤ) * ((point i a j neg x y z).map
      (bill (e-(power i+power a)) (l-power j) R T L)).sum := by
  let off := (seat 8 x y z).offers
  let wt := sideWeight neg (signProduct (clipWord 2 ![a,j,false,false]) (markSlot 8 ![x,y,z,0]))
  let m : Masks.Mask := ![i,a,j,false]
  have price :
      (if flagWord m then 1 else 4)*priceMask 8 (fun t => if t then l else e) R m (seat 8 x y z) =
      coeff i a j e l *
       ((atRadix R (join (off 0) (off 1)))^(e-(power i+power a)) *
       (atRadix R (join (off 2) (off 3)))^(l-power j) *
       (atRadix R (asked i (off 0)) * atRadix R (asked a (off 1)) * atRadix R (asked j (off 2)))) := by
    have eq : roleCount m true = power j := by change power j + 0 = _; rfl
    have eq' : roleCount m false = power i+power a := rfl
    have eqf : flagWord m = (i || a || j) := by change ((i || a || j) || false)=_;simp
    simp only [priceMask,eq,eq',eqf,if_true,Bool.false_eq_true,if_false,addEq,coeff,
      show m 0 = i from rfl,show m 1 = a from rfl,show m 2 = j from rfl,show m 3 = false from rfl,
      show (8 : Fin 11).val=8 from rfl,askEq,off]
    ring
  have h8 : (8 : Fin 11).val=8 := rfl
  simp only [row,point,calcCol,h8]
  by_cases hw : marg3 8 x y z = 0
  · simp [hw]
  by_cases hs : wt = 0
  · simp [hw,show sideWeight neg (signProduct (clipWord 2 ![a,j,false,false]) (markSlot 8 ![x,y,z,0]))=0 from hs]
  have ht : (wt:ℤ) ≠ 0 := by exact_mod_cast hs
  have hn := mul_ne_zero hw ht
  unfold wt at hs hn
  unfold m off at price
  simp only [if_neg hw,if_neg hs,if_neg hn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,bill,price]
  push_cast
  ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
