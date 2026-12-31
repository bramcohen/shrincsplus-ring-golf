import RetainPackedWalk2752

namespace RetainPacked2752
set_option autoImplicit false

def permits (tag v : Nat) :=
  let t := eraseThree tag
  decide (v ≤ 2 * (if t=0 then 1 else if t=1 then 2 else 4) ∧ (tag=3 → v≠4))

def allowed (q : Nat) (d : Fin 4) (w : State) (i j a b c e : Bool) :=
  let hot := i.toNat+j.toNat
  let warm := a.toNat+b.toNat
  let cold := c.toNat+e.toNat
  decide ((hot ≤ w.x ∧ warm ≤ w.y ∧ cold ≤ w.z ∧ w.k+0+0+w.x+warm+cold ≤ q ∧
    (i → permits w.tx 4) ∧ (j → permits w.tx 8) ∧
    (a → permits w.ty 4) ∧ (b → permits w.ty 8) ∧
    (c → permits w.tz 4) ∧ (e → permits w.tz 8)) ∧
    cold ≤ (if d.val ≤ 1 then w.z else 0))

def factor (left right n : Nat) :=
  let R := 2^128
  (left * R^1 + (right * R^29 + 1))^n

def coldPack (q : Nat) (d : Fin 4) (w : State) (a b c e : Bool) :=
  let N := q-w.k-0-0-w.x
  let Y := min w.y (N-c.toNat-e.toNat)
  let Z := min (if d.val ≤ 1 then w.z else 0) (N-Y)
  [factor 1 1 (N-Y-Z), factor 1 2 (Z-c.toNat-e.toNat), factor 1 4 c.toNat,
    factor 1 8 e.toNat, factor 2 2 (Y-a.toNat-b.toNat), factor 4 4 a.toNat,
    factor 8 8 b.toNat].prod

def hotPack (w : State) (i j quiet : Bool) :=
  [factor 2 2 (w.x-i.toNat-j.toNat), factor 4 4 i.toNat,
    factor (if quiet then 0 else 8) 8 j.toNat].prod

def coeff (P x y : Nat) := P / (2^128)^(29*y+x) % (2^128)

def both (f : Bool → Nat) := max (f false) (f true)

def cold (q : Nat) (d : Fin 4) (w : State) (x y : Nat) :=
  both fun a => both fun b => both fun c => both fun e =>
    if allowed q d w false false a b c e then coeff (coldPack q d w a b c e) x y else 0

def hot (q : Nat) (d : Fin 4) (w : State) (quiet : Bool) (x y : Nat) :=
  both fun i => both fun j =>
    if allowed q d w i j false false false false then
      let v := coeff (hotPack w i j true) x y
      if quiet then v else coeff (hotPack w i j false) x y - v
    else 0

end RetainPacked2752
