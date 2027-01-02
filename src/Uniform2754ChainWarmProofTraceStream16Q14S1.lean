import Uniform2754ChainWarmProofTraceStream16Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 := [329264513805440255616998905553597684636476045113252866,54391587104689741082398906056069886007980311755054103,1483461060288890933319613817664958010220907281083461,7810014670820241470252870156660069051140743361163,19723728692766614387281598605504540262975672068,30167164768048427299651522478080068492233223,30974678031409143235403148438107362038926,22508126717760627802078482133183239739,11880664700822367776105041137550038,4469799507767426050622300577047,0,0,0,0,0]
def low1 := [507545979751975852865381,0,1429911690226023502955803,3773316679163680053252079,5377344620760061482548461,2447362615951418175907597,6112652394307328298267577,6232640843778435079425222,7816593582386937063559175,2466223281038621999863982,0,0,0,0,0]
def wild2 := [9657435083700812133779969509996642799,8796560457011098779563137485168756876,3804529361548968977720845079041484758,1116831257631656568463966044184944227,219920604664910887206978509327638916,29683303047096851273517901352362438,2786593042269589928169604097043618,180541639186278278080148684604665,7718591651109524618965675328405,192870875084553570948318137433,2031747235121838030370347951,956114787996563432474029,302258518083730391558,57652200316388969,5018988244789]
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2

theorem rows1 : (List.range (s.q+1)).all (part s 1 w1 cached1) = true := by
  rw [show List.range (s.q+1) = ([0] ++ ([1] ++ ([2] ++ ([3] ++ ([4] ++ ([5] ++ ([6] ++ ([7] ++ ([8] ++ ([9] ++ ([10] ++ ([11] ++ ([12] ++ ([13] ++ ([14]))))))))))))))) by decide +kernel]
  iterate 14 refine allChunk (by decide +kernel) ?_
  decide +kernel
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem lowAt1 : (List.range (s.q+1)).map (gross (reject w2 r1) s.q) = low1 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem billAt1 : (List.range (s.q+1)).map (bill1) = wild2 := by
  rw [show List.range (s.q+1) = ([0,1] ++ ([2,3] ++ ([4,5] ++ ([6,7] ++ ([8,9] ++ ([10,11] ++ ([12,13] ++ ([14])))))))) by decide +kernel]
  iterate 7 refine mapChunk (by decide +kernel) ?_
  decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  pinned (advance h1 (by decide) rows1) fineAt1 lowAt1 billAt1
#print axioms h2
