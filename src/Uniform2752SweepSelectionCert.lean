import Mathlib.Tactic.Eval
import Uniform2752SweepSelection
import Uniform2752SweepWaveBooks

/-!
# Certified ratio tables (166 `(r, d)` pairs) and selection/late-forest checks (624 triples)

Computes all 166 `(r, d)` ratio entries directly via `eval%` using `chosenInt` and `smallMultisets`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelection
open Short2755.Primary.RootGame.Alias29.Contacts.SweepWaveBooks
open Short2755.Primary.RootGame.Alias29.Contacts.Wave
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 200000

structure RatioData where
  r : ℕ
  d : ℕ
  M : ℕ
  one : List ℕ
  rNum : List ℕ
  rDen : List ℕ

private def mkRatioRow (r d : ℕ) : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ := Id.run do
  let M := (chosenInt r [] d).toNat
  let one := smallWeights.map fun w => ((chosenInt r [w] d) / 2048).toNat
  let mut bestN := Array.replicate d 0
  let mut bestD := Array.replicate d 1
  for J in smallMultisets d do
    let k := J.length
    let v := (chosenInt r J d).toNat
    let pOne := J.foldl (fun acc w => acc * match w with
      | 1 => one.getD 0 0 | 2 => one.getD 1 0 | 4 => one.getD 2 0
      | 8 => one.getD 3 0 | 16 => one.getD 4 0 | 32 => one.getD 5 0 | _ => one.getD 6 0) 1
    let den := pOne * 2048 ^ k
    let bn := bestN.getD (k - 1) 0
    let bd := bestD.getD (k - 1) 1
    if v * bd > bn * den then
      let g := Nat.gcd v den
      bestN := bestN.set! (k - 1) (v / g)
      bestD := bestD.set! (k - 1) (den / g)
  return (r, d, M, one, bestN.toList, bestD.toList)

private def ratioRaw : List (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) := eval%
  ([(47,4),(48,4),(49,4),(50,4),(51,4),(52,4),(53,3),(53,4),(54,3),(54,4),(55,3),(55,4),(56,3),(56,4),(57,3),(57,4),(58,3),(58,4),(59,3),(59,4),(60,3),(60,4),(61,3),(61,4),(62,2),(62,3),(62,4),(63,2),(63,3),(63,4),(64,2),(64,3),(64,4),(65,3),(65,4),(66,2),(66,3),(66,4),(67,2),(67,3),(67,4),(68,2),(68,3),(68,4),(69,2),(69,3),(69,4),(70,2),(70,3),(70,4),(71,2),(71,3),(71,4),(72,2),(72,3),(72,4),(73,2),(73,3),(73,4),(74,2),(74,3),(74,4),(75,2),(75,3),(75,4),(76,2),(76,3),(76,4),(77,2),(77,3),(77,4),(78,2),(78,3),(78,4),(79,2),(79,3),(79,4),(80,2),(80,3),(80,4),(81,2),(81,3),(81,4),(82,2),(82,3),(82,4),(83,2),(83,3),(83,4),(84,2),(84,3),(84,4),(85,2),(85,3),(85,4),(86,2),(86,3),(86,4),(87,2),(87,3),(87,4),(88,2),(88,3),(88,4),(89,2),(89,3),(89,4),(90,2),(90,3),(90,4),(91,2),(91,3),(91,4),(92,2),(92,3),(92,4),(93,2),(93,3),(93,4),(94,2),(94,3),(94,4),(95,2),(95,3),(95,4),(96,2),(96,3),(96,4),(97,2),(97,3),(97,4),(98,2),(98,3),(98,4),(99,2),(99,3),(99,4),(100,2),(100,3),(100,4),(101,2),(101,3),(101,4),(102,2),(102,3),(102,4),(103,2),(103,3),(104,2),(104,3),(105,2),(105,3),(106,2),(106,3),(107,2),(107,3),(108,2),(108,3),(109,2),(109,3),(110,2),(111,2),(112,2),(113,2),(114,2),(115,2)]).map fun p => mkRatioRow p.1 p.2

def ratioTable : Array RatioData :=
  (ratioRaw.map fun ⟨r, d, M, one, rNum, rDen⟩ => ⟨r, d, M, one, rNum, rDen⟩).toArray

theorem ratios_ok :
    ratioTable.all (fun e => checkRatioEntry e.r e.d e.M e.one e.rNum e.rDen) = true := by
  decide +kernel

structure EarlyRootData where
  rIdx : ℕ
  h : ℕ
  A : List ℕ

structure TripleCertData where
  k : ℕ
  q : ℕ
  d : ℕ
  e : ℕ
  P : List ℕ
  g : ℕ
  rho88 : List ℕ
  early : List EarlyRootData

def checkTripleSelection (tr : TripleCertData) : Bool :=
  let bd := bookOf tr.q
  let cov := coverage tr.q bd.z bd.u bd.d
  let okEarly := (List.range 36).all fun t =>
    let er := tr.early.getD t ⟨0, 0, []⟩
    let rd := ratioTable.getD er.rIdx ⟨0, 2, 0, [], [], []⟩
    let rMax := (List.range 10).foldl (fun m j => max m (tr.P.getD (t + j) 0)) 0
    decide (rd.r = rMax) && decide (rd.d = tr.d) &&
      checkRootSelection rd.r rd.d (cov.getD t 0) er.h (tr.rho88.getD t 0)
        er.A rd.M rd.one rd.rNum rd.rDen
  let okLate := (List.range 8).all fun i =>
    let t := 36 + i
    let rMax := (List.range (44 - t)).foldl (fun m j => max m (tr.P.getD (t + 2 + j) 0)) 0
    checkLateRoot t (tr.P.getD t 0) (tr.P.getD (t + 1) 0) rMax (tr.rho88.getD t 0)
  okEarly && okLate

#print axioms ratios_ok
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepSelectionCert
