import Uniform2754ImagesBlocks
namespace Alias29.U2754.Images.Format
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 24000

abbrev Low := Fin 133 → Fin (2^120)
abbrev Bits := Fin 133 → Fin 2
abbrev High := Fin 135 × (Fin 132 → Fin 131)
abbrev Remainders := Fin 79 × Fin 78 × Fin 79 × Fin 78
abbrev Nonces := Fin 10 × Fin 9 × Fin 10 × Fin 12 × Fin 5
abbrev Side := Fin 36 → Fin 131
abbrev RemLow := Fin 4 → Fin (2^104)
structure Prefix where
  lo : Low
  stream : Fin (2^4112)
  saltHi : Fin 16
  extra : Fin 16
  rem : RemLow
  top : Fin (2^80)
  salt : Fin (2^88)
  last : Fin (2^128)
structure Suffix where
  trials : Nonces
  top : Fin 557
  rem : Remainders
  bit : Fin 2
  hi : High
  side : Side

def prefixFields := [2^4112,16,2^4] ++ List.replicate 4 (2^104) ++ [2^80,2^88,2^128]
def prefixList := List.replicate 133 (2^120) ++ prefixFields
def prefixParts : Codec Prefix (Low × Digits prefixFields) where
  put p := (p.lo,p.stream,p.saltHi,p.extra,p.rem 0,p.rem 1,p.rem 2,p.rem 3,p.top,p.salt,p.last,())
  get x := let (l,b,c,d,u,v,w,z,t,y,a,_) := x
           ⟨l,b,c,d,(fun i => if i = 0 then u else if i = 1 then v else if i = 2 then w else z),t,y,a⟩
  read p := by
    have h : (fun i : Fin 4 => if i = 0 then p.rem 0 else if i = 1 then p.rem 1 else
        if i = 2 then p.rem 2 else p.rem 3) = p.rem := by
      funext i
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> rfl
    exact congrArg (fun r => Prefix.mk p.lo p.stream p.saltHi p.extra r p.top p.salt p.last) h
  write _ := by rfl

def suffixFields := [1,1,1,1,10,9,10,12,5,557,79,78,79,78,2,1,135]
def suffixList := suffixFields ++ (List.replicate 132 131 ++ List.replicate 36 131)
def suffixParts : Codec Suffix (Digits suffixFields × (Fin 132 → Fin 131) × Side) where
  put p :=
    let (a,b,c,d,e) := p.trials
    let (i,j,k,l) := p.rem
    ((0,0,0,0,a,b,c,d,e,p.top,i,j,k,l,p.bit,0,p.hi.1,()),p.hi.2,p.side)
  get x :=
    let ((_,_,_,_,a,b,c,d,e,t,i,j,k,l,u,_,h,_),z,s) := x
    ⟨(a,b,c,d,e),t,(i,j,k,l),u,(h,z),s⟩
  read _ := by rfl
  write x := by
    rcases x with ⟨⟨r,s,t,u,a,b,c,d,e,y,i,j,k,l,v,w,h,_⟩,z,q⟩
    have zero (n : Fin 1) : n = 0 := Fin.ext (by omega)
    rw [zero r,zero s,zero t,zero u,zero w]
    rfl
#print axioms prefixParts
#print axioms suffixParts
end Alias29.U2754.Images.Format
