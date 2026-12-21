import Uniform2754IncompleteD1Single16
import Uniform2754IncompleteD1Single32
import Uniform2754IncompleteD1Single64
import Uniform2754IncompleteD1Amplitude
import Uniform2754IncompleteD1ShortData

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.LoadFamily
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

def firstLoad (k : Fin 3) := if k = 0 then 9 else if k = 1 then 6 else 4

def firstData (u : ℕ) := if u = 16 then shortData16 else if u = 32 then shortData32 else shortData64

def firstAudit (i : Fin 28) (k : Fin 3) (x : ℕ) :=
  let u := 16*2^k.val
  singleAudit u (i.val+1) (firstData u) 768 u (2048*(u-1))
    (ampNum k * Load.pooled k (i.val+1)) (ampDen k) x

def firstWord16 : ℕ → ℕ
  | 9 => Single16.word9
  | 10 => Single16.word10
  | 11 => Single16.word11
  | 12 => Single16.word12
  | 13 => Single16.word13
  | 14 => Single16.word14
  | 15 => Single16.word15
  | 16 => Single16.word16
  | 17 => Single16.word17
  | 18 => Single16.word18
  | 19 => Single16.word19
  | 20 => Single16.word20
  | 21 => Single16.word21
  | 22 => Single16.word22
  | 23 => Single16.word23
  | 24 => Single16.word24
  | 25 => Single16.word25
  | 26 => Single16.word26
  | 27 => Single16.word27
  | 28 => Single16.word28
  | _ => 0

def firstWord32 : ℕ → ℕ
  | 6 => Single32.word6
  | 7 => Single32.word7
  | 8 => Single32.word8
  | 9 => Single32.word9
  | 10 => Single32.word10
  | 11 => Single32.word11
  | 12 => Single32.word12
  | 13 => Single32.word13
  | 14 => Single32.word14
  | 15 => Single32.word15
  | 16 => Single32.word16
  | 17 => Single32.word17
  | 18 => Single32.word18
  | 19 => Single32.word19
  | 20 => Single32.word20
  | 21 => Single32.word21
  | 22 => Single32.word22
  | 23 => Single32.word23
  | 24 => Single32.word24
  | 25 => Single32.word25
  | 26 => Single32.word26
  | 27 => Single32.word27
  | 28 => Single32.word28
  | _ => 0

def firstWord64 : ℕ → ℕ
  | 4 => Single64.word4
  | 5 => Single64.word5
  | 6 => Single64.word6
  | 7 => Single64.word7
  | 8 => Single64.word8
  | 9 => Single64.word9
  | 10 => Single64.word10
  | 11 => Single64.word11
  | 12 => Single64.word12
  | 13 => Single64.word13
  | 14 => Single64.word14
  | 15 => Single64.word15
  | 16 => Single64.word16
  | 17 => Single64.word17
  | 18 => Single64.word18
  | 19 => Single64.word19
  | 20 => Single64.word20
  | 21 => Single64.word21
  | 22 => Single64.word22
  | 23 => Single64.word23
  | 24 => Single64.word24
  | 25 => Single64.word25
  | 26 => Single64.word26
  | 27 => Single64.word27
  | 28 => Single64.word28
  | _ => 0

def firstWord (i : Fin 28) (k : Fin 3) :=
  (if k = 0 then firstWord16 else if k = 1 then firstWord32 else firstWord64) (i.val+1)

theorem firstBank (i : Fin 28) (k : Fin 3) (h : firstLoad k ≤ i.val+1) :
    firstAudit i k (firstWord i k) = true := by
  fin_cases k <;> fin_cases i
  · exact False.elim ((by decide : ¬ 9 ≤ 1) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 2) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 3) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 4) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 5) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 6) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 7) h)
  · exact False.elim ((by decide : ¬ 9 ≤ 8) h)
  · exact Single16.check9
  · exact Single16.check10
  · exact Single16.check11
  · exact Single16.check12
  · exact Single16.check13
  · exact Single16.check14
  · exact Single16.check15
  · exact Single16.check16
  · exact Single16.check17
  · exact Single16.check18
  · exact Single16.check19
  · exact Single16.check20
  · exact Single16.check21
  · exact Single16.check22
  · exact Single16.check23
  · exact Single16.check24
  · exact Single16.check25
  · exact Single16.check26
  · exact Single16.check27
  · exact Single16.check28
  · exact False.elim ((by decide : ¬ 6 ≤ 1) h)
  · exact False.elim ((by decide : ¬ 6 ≤ 2) h)
  · exact False.elim ((by decide : ¬ 6 ≤ 3) h)
  · exact False.elim ((by decide : ¬ 6 ≤ 4) h)
  · exact False.elim ((by decide : ¬ 6 ≤ 5) h)
  · exact Single32.check6
  · exact Single32.check7
  · exact Single32.check8
  · exact Single32.check9
  · exact Single32.check10
  · exact Single32.check11
  · exact Single32.check12
  · exact Single32.check13
  · exact Single32.check14
  · exact Single32.check15
  · exact Single32.check16
  · exact Single32.check17
  · exact Single32.check18
  · exact Single32.check19
  · exact Single32.check20
  · exact Single32.check21
  · exact Single32.check22
  · exact Single32.check23
  · exact Single32.check24
  · exact Single32.check25
  · exact Single32.check26
  · exact Single32.check27
  · exact Single32.check28
  · exact False.elim ((by decide : ¬ 4 ≤ 1) h)
  · exact False.elim ((by decide : ¬ 4 ≤ 2) h)
  · exact False.elim ((by decide : ¬ 4 ≤ 3) h)
  · exact Single64.check4
  · exact Single64.check5
  · exact Single64.check6
  · exact Single64.check7
  · exact Single64.check8
  · exact Single64.check9
  · exact Single64.check10
  · exact Single64.check11
  · exact Single64.check12
  · exact Single64.check13
  · exact Single64.check14
  · exact Single64.check15
  · exact Single64.check16
  · exact Single64.check17
  · exact Single64.check18
  · exact Single64.check19
  · exact Single64.check20
  · exact Single64.check21
  · exact Single64.check22
  · exact Single64.check23
  · exact Single64.check24
  · exact Single64.check25
  · exact Single64.check26
  · exact Single64.check27
  · exact Single64.check28

#print axioms firstBank
end Uniform2754.D1.Fresh
