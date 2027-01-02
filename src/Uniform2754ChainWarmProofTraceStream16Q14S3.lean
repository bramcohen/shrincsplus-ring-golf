import Uniform2754ChainWarmProofTraceStream16Q14S2
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached3Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 3 cached2Grid
private def c3 := Proposal.retrieve cached3Grid
def w4 := nextW s 3 w3 c3
private def k3 : List Nat := eval% b90List "(fw$VrpZaR^@&y_[}XI>d5^B3~hJC_<uZI{V5egVHCOx7VwOlA~%*IqQCsPSDYmD`)t`'i*3O)^~$66/h/Am9gsD$c,>nnwpP't~B:E'a*:<+g?^yEdiE5^,k~(5{U:z,N2YYSMe<}OyJr~YR{hCgdq8x+FH`xQT?~'EP0t@rq0=]TbM:rQ~;)P}8z}k&{M7xi4~xfZql}yUYgh`q~~~~~"
private def l3 : List Nat := eval% b90List "&(Xrf0tz[3uju<~&9QeaETn6Tto+_~%fVyn$;rO#2#S@~&%USij+cvWiN@9~$kWlp_;B2ko;e(~$W6J3[yw=XFd])~$/Gc'*lLImcRcH~KaZK2l.AHvDmv~.IMuBHRU33>5)~'g,7E2.3Qywf~~~~~"
private def z4 : List Nat := eval% b90List "$K;;sP}z=<>M30NyFJ~Ef_:E#2[9n=|)`&^w~$}w/%hK1Vm5mv4@O`~,nKQ89h'bQ%`Lr<@~$@jn<0I]c(xyIKVT~3CO10lcZ%q,65e3~$K]fpxWD]z}SMKK~+b*[TX?@oNG)2q~Mb'6flTmi$*=D~o&6.hqvX:#<g~eoI_SpG:4o$~%g7Q:CXShl~)xw*<E`(~.Y:B#%~*F0c"
def d4 := nextD s 3 w3 c3 d3 k3 l3 z4
theorem fineAt3 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w3) s.q) = k3 := by decide +kernel
theorem h4 : Saved s 4 w4 d4 := mkH s 3 w3 c3 d3 k3 l3 z4 h3 fineAt3
