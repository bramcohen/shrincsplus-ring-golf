import Uniform2754HighSourceOrderedEventOrdRecurData
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
variable (a : Input)

def be (j : Bool) : ℚ := if j then 1 / min a.E.1 a.H.1 else 1
def bo (j : Bool) : ℚ :=
  if j then max ((8628/100000)*a.be true)
    (max (1 / min a.E.2.1 a.H.2.1) (1 / min a.E.2.2 a.H.2.2))
  else 1 / a.o

def low : ℚ := if a.met || a.busy then 102/100 else 1003/1000
def high : ℚ :=
  if a.met then (a.be true*a.H.1 + a.cap*a.bo true*a.H.2.2)/(a.rate*a.q)
  else max (a.be true + a.cap*a.bo true*a.Q.2.2)
    (a.be true * max a.E.1 a.H.1 + a.cap*a.bo true*max a.E.2.2 a.H.2.2) / a.rate

def forced (j n : Bool) : ℚ :=
  if j || a.busy then 100 else
  if a.met then (if n then 10 else 3)/1000 else
  if a.date.val != 0 then 25/100000 else
  if a.hill then (if n then 350 else 136)/100000 else 225/100000

def quiet := a.low + 5 * (3 * a.forced false false + a.forced false true)

def price (l r : Bool) :=
  let L := if l then a.small true else a.big true
  let R := if r then a.small false else a.big false
  L * R * (↑⌈a.q^2049 * 1000000000000⌉ / 1000000000000) * a.extra^2 * (a.k/6)

def passes : Bool :=
  if a.met then
    if a.busy then
      decide (a.price true true * a.low ≤ 1) &&
      decide (a.price true false * a.low * a.eta^900 ≤ 1) &&
      decide (a.price false true * a.low * a.eta^900 ≤ 1) &&
      decide (a.price false false * max a.low a.high * a.eta^1800 ≤ 1)
    else decide (a.price true false * a.quiet ≤ 6) &&
      decide (a.price false false * a.quiet * a.eta^900 ≤ 6)
  else
    let B := a.price false false
    decide (B * 6 * max a.low a.high * a.eta^1800 ≤ 1) &&
    if a.busy then
      decide (B * 6 * a.low * a.eta^900 ≤ 1) &&
      decide (B * 6 * a.low * a.eta^450 * a.disc ≤ 1) &&
      decide (B * a.k * a.low * a.disc ≤ 1) &&
      decide (B * 6 * a.low * a.disc^2 * (a.rate/a.extra)^2 ≤ 1)
    else decide (B * a.quiet ≤ 1)

def prices (i : Fin 31) (hill : Bool) : Bool :=
  passes ⟨i,hill,false,0⟩ && passes ⟨i,hill,false,6⟩ &&
  passes ⟨i,hill,true,0⟩ && passes ⟨i,hill,true,6⟩ &&
  passes ⟨i,hill,true,7⟩ && passes ⟨i,hill,true,8⟩ && passes ⟨i,hill,true,9⟩

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Recur.Input
