import Uniform2754ChainWarmProofTraceStream16Q11S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q11
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 11 1 491755605038913306535770 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [198173721560192448316924281679125069473442187989289945,30244538894384031903693904725885758612160885869592726,757877127924654279630353381785991429138995417495949,3120731213213972499264169937906751196233647321111,5867109469408824065940780607047639402721324437,6381439624338898820332644406319890273379086,4419357227286072068353594325953015097250,2025359655700143331716033374376676090,615571238179745232391978305622003,118489079304476674467321259941,0,0]
def low1 := [0,0,0,0,0,0,0,0,1274656931194547616228659,357446353263701781379459,0,0]
def wild2 := [125889883328813408036615100423862482,109022809423560024899771010030657347,44959402793240502436497280897487700,13053927484628124071200504302979476,2563031880476381912446598154753570,345339543981159935871357712668408,32373741459819671904870474877702,2094144876534641243838697721877,89285798194514288818970029783,2217774075522020985020097921,22914967232031950883274756,2768625760659987154634]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11])))))) by decide +kernel]
  iterate 5 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ ([4,5,6,7] ++ ([8,9,10,11]))) by decide +kernel]
  iterate 2 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
