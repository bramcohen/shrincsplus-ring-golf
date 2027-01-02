# From the handed bottom stage to the paired first seeks

The physical side starts at u, the HT0 reveal PC. Keep the history at
the ring cut s. On the isolated side jump once before the row computation.
The following statement retains both first seeks and charges. The two
search lengths are independent.

```lean
def model (x : Paid) (y : ℕ) := ownerStart x.v x.r x.a x.p y

structure Front (x : Paid) (d w : MachineState) (y : ℕ) (u s a b : MachineState) : Prop where
  pre : Prefix image x.h ownerStop u s 359
  frame : LowerFrame u s
  table : HasCounts s
  ring : Ring retryExtra x.old d x.p x.n x.k s
  target : readTarget s = y
  trail : ∃ pr : PathWire.Prior x.p d s, pr.call2 = w ∧ pr.ring = s ∧
    HeadTrail pr ∧ HeadTrail.Inputs pr ∧
    ∀ l, ∀ j, j < Attached.count l →
      (OwnerCodec.bytes (markValue l (pr.first (lower l)) j)).toNat < 2^121 * 131
  salt : SaltWords x.r s
  jump : good x.h ownerStop (.leaf x.p) (model x y) ((model x y).setPC 0x69cc) 1
  pair : ComparedSearch x.h x.p x.a x.r s ((model x y).setPC 0x69cc) a b
  initial : InitialPair (height x.p) a b
  counts : countFrame s a
  left : ∃ i, Prefix image x.h ownerStop s a i ∧ i ≤ 33688579
  right : ∃ j, Prefix image x.h ownerStop ((model x y).setPC 0x69cc) b j ∧ j ≤ 33688579

theorem firstSeeks (launch : Launch x d w) (ready : nextReady x d w .ht0 y u) :
    ∃ s a b, Front x d w y u s a b
```

Apply history and retain every projection on its witnesses. The salt
exponents match because 2^25 - 1 - i = 2^25 - (i+1). HeadTrail.salt.read
supplies the two words and HeadTrail.blank supplies the third. The
isolated jump has an ordinary JAL, hence empty trace. Now paid_search
applies to the very same ring and target by selectPhys_some. Project
initial and both Charge.prefixRun fields. Height is 4, 5 or 6, so
price_bound gives 807293 and the ordinary allowance adds 32881286.
InputStorage includes [0x10000,0x40000), hence the physical count
frame. It does not include the log at 0x58200 or seed at 16 and 24.
A separate frame and isolated trace through the row computation are
still needed to turn these first seeks into pairedCounted.
