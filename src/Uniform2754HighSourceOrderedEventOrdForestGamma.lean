import Uniform2754HighSourceOrderedEventOrdForestChecks

/-! Integer transfer product for the empty slice. We charge the extra
window factor at every occupied window site and round each division
upward. Both boundary states are bounded by the same initial triple. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert

def G : Nat := 10^12
def up (x y : Nat) := x / y + 1

def Rows.actN (a : Rows) (t c : Nat) :=
  let i := (1024*c)%2049
  let orphan := up (a.num t i * a.inc t i * a.partner t * a.kap t) (a.den t i * D^2)
  let kid := if c == a.X t || c == (a.X t + 2)%2049 then a.kap t else 0
  let flag := if (c + 4098 - (a.T t + 1023))%2049 < 4 then 6 else 1
  (orphan + kid) * flag

def sweep (a : Nat → Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (G,G,G)
  | n+1, i =>
    let b := sweep a n (i+1)
    let v := up (a i * b.2.2) G
    (b.1 + up (8628 * a i * b.2.1) (100000*G), v, b.1 + v)

def gammaN (h : Bool) (t : Nat) :=
  let a := (rows h).actN t
  let b := sweep (fun i => a ((512+i)%2049)) 2048 0
  b.1 + up (a 511 * b.2.2) G

def gammaProd (h : Bool) : Nat → Nat
  | 0 => 1
  | n+1 => gammaProd h n * gammaN h (11+n)

def gammaCap (h : Bool) : Nat := if h then 102269 else 103633

def limit (h : Bool) (t : Nat) : Nat :=
  match t with
  | 11 => if h then 1022293111166 else 1035785956816
  | 12 => if h then 1000374835745 else 1000501433098
  | 13 => if h then 1000009729192 else 1000013985219
  | 14 => 1000000385518
  | 15 => 1000000012550
  | _ => 1000000003000

def limitProd (h : Bool) : Nat → Nat
  | 0 => 1
  | n+1 => limitProd h n * limit h (11+n)

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
