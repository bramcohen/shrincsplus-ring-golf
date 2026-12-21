import Uniform2754CarrierGridBool

/-! Rank data use a ten-bit mantissa and a ten-bit shift. -/
namespace Uniform2754.CarrierGrid
set_option exponentiation.threshold 2048

def price (v : Nat) := v % 1024 * 2^((v / 1024) % 1024)

def prices : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,v => price v + 2^1664 * prices n (v / 2^20)

def priceAt (v i : Nat) := price (v / (2^20)^i)

end Uniform2754.CarrierGrid
