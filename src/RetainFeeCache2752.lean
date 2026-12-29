import RetainProfiles2752
import RetainPriceCache2752

namespace RetainPacked2752.ColdJoin
open PriceCache RetainBatch2752
set_option autoImplicit false
set_option synthInstance.maxSize 1024

abbrev Request := Fin 4 × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def rate (fee : Tariff) : Request → Nat
  | (d,m,r,b,s,p,y,h,D) => fee d m r b s p y h D

def tariff (fee : Tariff) (data : Batch Request) : Tariff :=
  fun d m r b s p y h D => PriceCache.lookup (rate fee) (d,m,r,b,s,p,y,h,D) data

theorem tariff_eq (fee : Tariff) (data : Batch Request) (h : Valid (rate fee) data) :
    tariff fee data = fee := by
  funext d m r b s p y recent D
  rw [tariff, PriceCache.lookup_eq _ _ _ h]
  rfl

theorem check (u q : Nat) (fee : Tariff) (data : Batch Request) (h : Valid (rate fee) data)
    (k E L : Nat) (i f : Bool) (x tx : Nat) (ys : Batch Selection.Key) (zs : Batch Key)
    (sel : Selection.entries u q k E L i f = ys)
    (computed : joined q (tariff fee data) (k+E+L) x tx ys = zs) :
    original u q fee (k,E,L,i,f,x,tx) = zs := by
  rw [tariff_eq fee data h] at computed
  rw [original, sel]
  exact computed

end RetainPacked2752.ColdJoin
