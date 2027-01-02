import Uniform2754ChainWarmProofTraceStream64Q13S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q13
set_option maxHeartbeats 300000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536

def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 64 13 1 49891345432863634314724606 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 := [12743183516532740831973743781168604920363,1616015795611028080664154834256973142049,48361927344969021228452364995277404382,276522298565635295208750804207473158,756824112254240797624481470127451,1243873061313043659931287655328,1194083356433765874434570403,0,0,0,0,0,0,0]
def low5 := [2855921880315970308126362109,2287105197967645909939986168,1670731925498417981785484322,1352524816013840042208085096,571001299985479689522144598,173467145468536456029837229,1227466118919953605698518,930359538810665105067,500271126324408303,186285550360264,0,0,0,0]
def wild6 := [3604680180773042801769893264,2649069931488202804899186493,1710861343422976623518874118,1354768507972876925235149300,571077241596053797354073661,173468933430910495967747891,1227514937809465631119664,932585916124498468004,591796163037288746,2456911564705802,23729274057059,8510188857,1821250,178]
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6

theorem check5L0 : List.all [0,1] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L1 : List.all [2,3] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L2 : List.all [4,5] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L3 : List.all [6,7] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L4 : List.all [8,9] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L5 : List.all [10,11] (part s 5 w5 cached5) = true := by decide +kernel
theorem check5L6 : List.all [12,13] (part s 5 w5 cached5) = true := by decide +kernel
theorem rows5 : (List.range (s.q+1)).all (part s 5 w5 cached5) = true := by
  rw [show List.range (s.q+1) = ([0,1] ++ [2,3] ++ [4,5] ++ [6,7] ++ [8,9] ++ [10,11] ++ [12,13]) by decide +kernel]
  simp only [List.all_append,check5L0,check5L1,check5L2,check5L3,check5L4,check5L5,check5L6,Bool.and_self]
theorem fineAt5Block0 : List.map (gross (eligible w5) s.q) [0,1,2,3] = (kept5.drop 0).take 4 := by decide +kernel
theorem fineAt5Block1 : List.map (gross (eligible w5) s.q) [4,5,6,7] = (kept5.drop 4).take 4 := by decide +kernel
theorem fineAt5Block2 : List.map (gross (eligible w5) s.q) [8,9,10,11] = (kept5.drop 8).take 4 := by decide +kernel
theorem fineAt5Block3 : List.map (gross (eligible w5) s.q) [12,13] = (kept5.drop 12).take 2 := by decide +kernel
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,fineAt5Block0,fineAt5Block1,fineAt5Block2,fineAt5Block3]
  decide +kernel
theorem lowAt5Block0 : List.map (gross (reject w6 r5) s.q) [0,1,2,3] = (low5.drop 0).take 4 := by decide +kernel
theorem lowAt5Block1 : List.map (gross (reject w6 r5) s.q) [4,5,6,7] = (low5.drop 4).take 4 := by decide +kernel
theorem lowAt5Block2 : List.map (gross (reject w6 r5) s.q) [8,9,10,11] = (low5.drop 8).take 4 := by decide +kernel
theorem lowAt5Block3 : List.map (gross (reject w6 r5) s.q) [12,13] = (low5.drop 12).take 2 := by decide +kernel
theorem lowAt5 : (List.range (s.q+1)).map (gross (reject w6 r5) s.q) = low5 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,lowAt5Block0,lowAt5Block1,lowAt5Block2,lowAt5Block3]
  decide +kernel
theorem billAt5Block0 : List.map (bill5) [0,1,2,3] = (wild6.drop 0).take 4 := by decide +kernel
theorem billAt5Block1 : List.map (bill5) [4,5,6,7] = (wild6.drop 4).take 4 := by decide +kernel
theorem billAt5Block2 : List.map (bill5) [8,9,10,11] = (wild6.drop 8).take 4 := by decide +kernel
theorem billAt5Block3 : List.map (bill5) [12,13] = (wild6.drop 12).take 2 := by decide +kernel
theorem billAt5 : (List.range (s.q+1)).map (bill5) = wild6 := by
  rw [show List.range (s.q+1) = ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13]) by decide +kernel]
  simp only [List.map_append,billAt5Block0,billAt5Block1,billAt5Block2,billAt5Block3]
  decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  pinned (advance h5 (by decide) rows5) fineAt5 lowAt5 billAt5
#print axioms h6
