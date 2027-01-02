import Uniform2754ChainWarmProofTraceStream64Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 2 cached1Grid
private def c2 := Proposal.retrieve cached2Grid
def w3 := nextW s 2 w2 c2
private def k2 : List Nat := eval% b90List ",Ih^i|ZJoeM<6N(q*v5R1g$FoU~$>GvRVZX{_v6Xq{<8ne9Amv#N7~&f|(J^H{Bz53r[r;p*)6(bgOx~%_v`1*sQ82M;;M42n}6sWsoC~{;xY2v{'&|%7=|>w%bEBUu~7vNu`(2,Z?[^iOAC.UXuW~&7jg41z;z%gu}&%&{8|,~FGF$<kj+'Kx@/7CxBU~&2.Q2cOsQ`5MRV#T`~6^j9H=T0&pUaz;4~~~~~~~~~~"
private def l2 : List Nat := eval% b90List "<OUMYd1#z8R(ql:~<a9d?5m54%,G4F#~8GqCeix88sc#Ehz~8jZ?T?T_$AL=Vik~2.)?ha/+t]8bCg7~146Cb>7`olvyCG<~)EwePT'{.pP^#>V~'=At:=:*MmrtMiI~$QKlc070@W`@ox{~%E?$<|x2R5BcEy~~~~~~~~~~"
private def z3 : List Nat := eval% b90List "@F:a?FA=m4H{6c<Xr.;~.N1xI5/OR`@O0%[o]p7~tako{JwGi+6f{izigf~*&f[g={f*UnnGu5'Z]~$'*SrFF>pk4D}V>'97~03{O4Qq{O7<Rlv>;B~$0Sgb|:BDE{Lhi;i@~)[NZH%+>/A|X|9mo~>W65jXhVYvpe%+l~_P%dC+?'Alk?QI~Z0d9@*AN>w3ZF~'|CoH1p2esJ<~DTL[e]cKdf~$t`[kS#j7~*c)Y:.#~;},&Q~[HU~$%~%~%"
def d3 := nextD s 2 w2 c2 d2 k2 l2 z3
theorem fineAt2 : (List.range (s.q + 1)).map
    (WarmCore.Intake.Light.gross (WarmCore.Intake.Light.eligible w2) s.q) = k2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 := mkH s 2 w2 c2 d2 k2 l2 z3 h2 fineAt2
