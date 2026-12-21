import Uniform2754ChainRepairGapPacketSweep

namespace Uniform2754.Packet.Sweep

/-- Small table entries have a 16-bit significand followed by the shift. -/
def decode (u : Nat) := (u % 65536) <<< (u >>> 16)

def cell (data s d : Nat) :=
  decode ((data >>> ((s*9+d)*26)) % (1 <<< 26))

def extract (a : Grid) (bits stride layer : Nat) (w : List Nat)
    (n data : Nat) (ds : List Nat) :=
  let z := packet a bits stride layer w
  (List.range (n+1)).all fun s => ds.all fun d =>
    decide ((z >>> (bits*(s+stride*d))) % (1 <<< bits) ≤
      cell data s d <<< (if d=1 then 48 else 0))

def extend (h s : Nat) : Nat → Nat → Nat
  | 0, v => v
  | i+1, v =>
    let p := extend h s i v
    let d := 8+i
    (p*(s-d)*((1 <<< (h-1))-1)+d)/(d+1)

def rows (data h n : Nat) :=
  (List.range (n+1)).map fun s => (List.range (s+1)).map fun d =>
    if d ≤ 8 then cell data s d else extend h s (d-8) (cell data s 8)

end Uniform2754.Packet.Sweep
