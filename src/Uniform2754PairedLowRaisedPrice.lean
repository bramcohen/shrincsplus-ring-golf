import Uniform2754PairedLowOpeningEq
import Uniform2754PairedLowMono
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired _root_.Alias29.PairLite Tape.P1
noncomputable section
set_option maxHeartbeats 25000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 65536

def raised (k q : ℕ) : ℕ :=
  match k,q with
  | 0,7 => 40926278667237361655
  | 1,7 => 9868594418877929369
  | 2,7 => 2754030940138199445
  | 0,8 => 122076069040553093851
  | 1,8 => 28897089601446604082
  | 2,8 => 7940904227216025418
  | 0,9 => 325946827647861056077
  | 1,9 => 75965713743600042149
  | 2,9 => 20630613142305512681
  | 0,10 => 798928108565505094816
  | 1,10 => 183674002159383198847
  | 2,10 => 49395776325706295306
  | 0,11 => 1829151520226718329433
  | 1,11 => 415341579790836685594
  | 2,11 => 110819360133013704746
  | 0,12 => 3960792428557748586089
  | 1,12 => 888650420868822413780
  | 2,12 => 235369402269627438661
  | 0,13 => 8187193787793620884060
  | 1,13 => 1815098637025370928555
  | 2,13 => 477811877240823613519
  | 0,14 => 16268503960072780838645
  | 1,14 => 3565191121716042243856
  | 2,14 => 933783594913294896225
  | 0,15 => 31259412338731354984516
  | 1,15 => 6765307123458885638616
  | 2,15 => 1763671543783178284353
  | 0,16 => 58345376451157988919965
  | 1,16 => 12455723357203078651957
  | 2,16 => 3231391510780730857945
  | 0,17 => 106180550152374117735121
  | 1,17 => 22339635881544586560644
  | 2,17 => 5770657797253465656780
  | 0,18 => 189021514716937587785056
  | 1,18 => 39121110225791391848144
  | 2,18 => 10059586999653014638613
  | 0,19 => 330007429150988624473691
  | 1,19 => 67107273569471554996336
  | 2,19 => 17187106248018010795218
  | 0,20 => 566437163820129619955500
  | 1,20 => 112941064988399826446073
  | 2,20 => 28800669652783350977961
  | 0,21 => 957931848783187779537242
  | 1,21 => 186880016633323913852995
  | 2,21 => 47439624163223409758640
  | 0,22 => 1599083399733989092328807
  | 1,22 => 304543444775922198376947
  | 2,22 => 76974485289885978483391
  | 0,23 => 2639654191387938388689417
  | 1,23 => 489203933856576043950502
  | 2,23 => 123020898730809292234319
  | 0,24 => 4315418314356909939104235
  | 1,24 => 776158416644517194544321
  | 2,24 => 194119437159585036410342
  | 0,25 => 6997847622482497883394008
  | 1,25 => 1217356520157723898280904
  | 2,25 => 302492591369167615433533
  | 0,26 => 11063234639598400984553195
  | 1,26 => 1876747877594391814725860
  | 2,26 => 464378379576858773585072
  | 0,27 => 17587511640728945981153377
  | 1,27 => 2879046777733278586519100
  | 2,27 => 707702512419456595576260
  | 0,28 => 27781366232334212577332587
  | 1,28 => 4375535129671579929686071
  | 2,28 => 1067607806413527155889053
  | _,_ => direct k q
theorem raisedPrice :
    2786815190/10^6 ≤ Ledger2754.charge (smallBill (LowRow.quoted raised)) ∧
    Ledger2754.charge (smallBill (LowRow.quoted raised)) ≤ 2786815191/10^6 := by decide +kernel

def ReplayBound (q : ℕ) := ∃ (D : ℕ) (C : Tape.Rates) (K : Program),
  Below (play K q D 9) C ∧ ∀ k : Fin 3,
    Tape.P1.opening (Event.width k) q D C ≤ raised k.val q * (Event.width k)^q
theorem mkReplay {q D : ℕ} {C : Tape.Rates} {P : Prop}
    (h : ∃ K : Program, Below (play K q D 9) C ∧ P)
    (h16 : Tape.P1.opening 16 q D C ≤ raised 0 q * 16^q)
    (h32 : Tape.P1.opening 32 q D C ≤ raised 1 q * 32^q)
    (h64 : Tape.P1.opening 64 q D C ≤ raised 2 q * 64^q) : ReplayBound q := by
  obtain ⟨K, le, _⟩ := h
  refine ⟨D, C, K, le, fun k => ?_⟩
  fin_cases k
  · exact h16
  · exact h32
  · exact h64
theorem replayBound {q : ℕ} (h : ReplayBound q) : ReplayAt raised q := by
  obtain ⟨D,C,K,le,p⟩ := h
  refine ⟨D,_,K,rfl,fun k => le_trans ?_ (p k)⟩
  simp only [Tape.P1.opening,jointEq,joinedStepEq]
  exact startMono (stepMono (stepMono le _ _ _ _) _ _ _ _) _ _
def RaisedChecks := ∀ q, 7≤q → q≤28 → ReplayBound q
theorem payRaised (h : RaisedChecks) :
    Ledger2754.charge (smallBill pairedRate) ≤ 2786815191/10^6 :=
  (Ledger2754.mono (LowRow.charge (combine (conclude (fun q a b => replayBound (h q a b))) (by decide +kernel)))).trans raisedPrice.2

theorem raisedWithin300 (h : RaisedChecks) :
    Ledger2754.charge (smallBill pairedRate) - 2510 ≤ 300 := by
  linarith only [payRaised h]
#print axioms raisedPrice
#print axioms payRaised
#print axioms raisedWithin300
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
