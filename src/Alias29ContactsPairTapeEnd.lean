import Alias29ContactsPairTape
namespace Alias29.PairLite.Tape
def cellDen : Nat := 2080800*1020^3*6120^3
def cellInt (k : Nat) (i : Bool) (r : Nat) :=
  if k≥4 ∨ r≥4 then cellDen else
  match k,r with
  | 0,0 => if i then 0 else 0
  | 0,1 => if i then 1475197939055322316800000 else 0
  | 0,2 => if i then 10562043746993618488320000 else 491732646351774105600000
  | 0,3 => if i then 27828002517009637458816000 else 9113357480005931719680000
  | 1,0 => if i then 16060774828595797094400000 else 1128685023083151360000000
  | 1,1 => if i then 34895002686342018393600000 else 11235267328391909683200000
  | 1,2 => if i then 58823295236928055082304000 else 30306162154893275266560000
  | 1,3 => if i then 85283925078839635875960000 else 55059093771484365099072000
  | 2,0 => if i then 68787805256937154851840000 else 37556360736351388876800000
  | 2,1 => if i then 94259189880906883588224000 else 63268853435663896396800000
  | 2,2 => if i then 120122281361318819998550400 else 90496522304201890203264000
  | 2,3 => if i then 145203856607125337766086160 else 117555765772388439936585600
  | 3,0 => if i then 128482031924011788367104000 else 100718410487809819299840000
  | 3,1 => if i then 151887498281855163535161600 else 125766593856135903193344000
  | 3,2 => if i then 174272760574934336379180000 else 150104330465083766554809600
  | 3,3 => if i then 195227457095728205351568724 else 173089117291586055653416800
  | _,_ => cellDen
def broadList : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,t => (if t=0 then 4 else 8)::broadList n (t-1)
def broadRates (n : Nat) := if n≤1 then List.replicate n 16 else 16::broadList n 2
def endRates (n y z : Nat) :=
  List.replicate (if tag y=2 then 1 else 0) 16 ++
  List.replicate (size z-min (tag z) (size z)) 4 ++
  List.replicate (min (tag z) (size z)) 8 ++
  List.replicate (n-size y-size z) (if size z=4 then 4 else 1)
def chargeInt (k : Nat) (i : Bool) : List Nat → Nat → Nat
  | [],r => cellInt k i r
  | j::L,r => (2048-6*j)*chargeInt k i L r + 6*j*chargeInt k i L (min 4 (r+1))
def mass (n y z p : Nat) :=
  let part := fun t r a =>
    let u := min t r
    let o := if t=2 then 1 else 0
    (r-u)*enter a 0 1 ^ p + ((u-o)*enter a 0 2 ^ p + o*enter a 0 4 ^ p)
  part (tag y) (size y) 2 + part (tag z) (size z) 3 +
    (n-size y-size z)*(if size z=4 then 2 else 1)^p
def finish (q : Nat) : Rates := fun w f k x y z =>
  let n := q-k-size x
  let L := if w then broadRates (q-k) else endRates n y z
  let g := if f=2 then (if w then 64*(q-k)*(q-k-1) else mass n y z 1 ^ 2 - mass n y z 2)
    else if f=1 then 2048^2 else 0
  roundUp (g*chargeInt k (decide (f=2)) L 0*2^192) (2048^2*(2048^L.length * cellDen))
end Alias29.PairLite.Tape
