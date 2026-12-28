import LateDirectAtoms
import Uniform2754ChainPrefixProofAffine

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
open Contacts Paths Finset Batch
open _root_.Alias29 _root_.Alias29.CDF RapidRank
open _root_.Uniform2754.LateProduct.Fast.Bank
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

def payload (u : ℕ) (s : Seat) : Atoms.Atom :=
  (u,s.core,s.offers 0,s.offers 1,s.offers 2)

def fee (c : ℕ) (a j neg : Bool) (x y z : ℕ) :=
  sideWeight neg (signProduct (clipWord c ![a,j,false,false]) (markSlot 8 ![x,y,z,0]))

def point (c : ℕ) (a j neg : Bool) (x y z : ℕ) (v : ℤ) : List Atoms.Atom :=
  let u := v.toNat * fee c a j neg x y z
  if u = 0 then [] else
    [payload u (archive 8 c (clipped 8 c ![x,y,z,0]))]

def value (i a j : Bool) (e l R T L : ℕ) (v : List Atoms.Atom) :=
  Atoms.factor i a j e l * (v.map (Atoms.pay i a j (e-(Atoms.twice i+Atoms.twice a)) (l-Atoms.twice j) R T L)).sum

theorem price (i a j : Bool) (e l R T L u : ℕ) (s : Seat) (h : s.offers 3 = (0,0)) :
    value i a j e l R T L [payload u s] =
      u * ((if flagWord ![i,a,j,false] then 1 else 4) *
        priceMask 8 (fun t => if t then l else e) R ![i,a,j,false] s) *
        PairLite.series (T*atRadix R s.core) L := by
  have q : atRadix R (s.offers 3) = 0 := by simp [h,atRadix]
  have f : flagWord ![i,a,j,false] = (i || a || j) := by simp [flagWord]
  have r : roleCount ![i,a,j,false] true = Atoms.twice j := rfl
  have p : roleCount ![i,a,j,false] false = Atoms.twice i + Atoms.twice a := rfl
  have dia : radix 8 = 2025 := rfl
  simp only [value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    payload,Atoms.pay,Atoms.factor,priceMask,q,r,p,f,Bool.false_eq_true,if_false,if_true,
    show (![i,a,j,false] : Masks.Mask) 0 = i from rfl,
    show (![i,a,j,false] : Masks.Mask) 1 = a from rfl,
    show (![i,a,j,false] : Masks.Mask) 2 = j from rfl,
    show (![i,a,j,false] : Masks.Mask) 3 = false from rfl,
    show (8 : Fin 11).val = 8 from rfl,dia,Atoms.ask,show (128:ℕ)*2025 = 259200 by decide,show (16:ℕ)*2025 = 32400 by decide]
  simp only [Atoms.line,atRadix]
  ring

theorem at_point {c : ℕ} (hc : c < 3) (i a j neg : Bool) (x y z e l R T L : ℕ)
    (v : ℤ) (hv : 0 ≤ v) :
    v * seenCol 8 c (fun t => if t then l else e) R T L neg
        ![i,a,j,false] ![a,j,false,false] x y z 0 =
      (value i a j e l R T L (point c a j neg x y z v) : ℤ) := by
  let s := archive 8 c (clipped 8 c ![x,y,z,0])
  have off : s.offers 3 = (0,0) := by
    have hl : ¬ (3 : Fin 4).val ≤ c := by change ¬ 3 ≤ c; omega
    simp [s,archive,endpoints,shortOff,hl,show ¬ 3 ≤ c by omega]
  simp only [calcColEq,calcCol,point,show (8 : Fin 11).val = 8 from rfl]
  by_cases f : fee c a j neg x y z = 0
  · unfold fee at f
    simp [fee,f,value]
  by_cases h : v = 0
  · simp [h,value]
  have w : v.toNat * fee c a j neg x y z ≠ 0 := Nat.mul_ne_zero (by omega) f
  rw [if_neg w,price _ _ _ _ _ _ _ _ _ _ off]
  unfold fee at f ⊢
  rw [if_neg f]
  simp only [s,Nat.cast_mul,Int.toNat_of_nonneg hv]
  ring

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
