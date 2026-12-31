import Uniform2752FirstBookStream
import Uniform2752LargeFirstCheck

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q38
open Wave Wave.Cyclic
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section

def u : ℕ := 0x12f012f012f012f012f012f012f012f012f012f012f012f012f012e012e012e012d012d012c012c012b012b012a012a012a0129012701250121011d0119011501120112010e010b010a010900ff00ee00d600b800960072004c0026
def d : ℕ := 0x12f012f012f012f012f012f012f012f012f012f012f012f012f012f012e012e012e012d012d012c012c012b012b012a012a012a0129012701250121011d0119011501120112010e010b010a010900ff00ee00d600b8009600720000
noncomputable def xs := stream 38 cap38 u d (eval% unpackHeights 0x31b57a40e36af481c6d5e9038dabd2071b57a40e36af481c6d5e9038dacf2071b59e40e36b3c81c6ca79038d94f2071b29e40df6d3c81c6d679038dacf2070b59e40e364f481c2c9e9038d93d20703f77a40e163bd206fb1e79037daf3c81bed9de40dd6cf3a06db679d03758f4e81b07c29e40db6d5206c1f17690358fabcc81ac7c77a50358fae41f9d402fe51f728f907de4031e71f30f947c83f2019f60f9c7c83ef006bde3e81f20fc01bf58f987dc439ea1f750ef987e43dee87fd7)

def K := bookCaps 38 cap38 u d
def C : ℕ → ℕ
  | 2 => 417
  | 3 => 569
  | 4 => 872
  | 5 => 1480
  | 6 => 2696
  | _ => 0

theorem scans_ok : good 38 cap38 u d xs = true := by decide +kernel
theorem known (p : Tapes (Fin 38)) : Caps p K :=
  bookCaps_caps p valid38 (stream_book scans_ok)
theorem fits : checkWindows K C 38 = true := by decide +kernel
#print axioms scans_ok
#print axioms known
#print axioms fits
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q38
