import Uniform2754ChainWarmProofTraceStream64Q19S1
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream64Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached2Grid : Proposal.Grid := eval% Proposal.stageGrid 64 19 1719 519285224570545157224967746 2 cached1Grid
def cached2 : Bank := Proposal.retrieve cached2Grid
def r2 := patch s.q (s.rank 2 w2) cached2
def w3 := clip s.late r2
def kept2 : List Nat := eval% b90List ",Ih^i|ZJoeM<6N(q*v5R1g$FoU~$>GvRVZX{_v6Xq{<8ne9Amv#N7~&f|(J^H{Bz53r[r;p*)6(bgOx~%_v`1*sQ82M;;M42n}6sWsoC~{;xY2v{'&|%7=|>w%bEBUu~7vNu`(2,Z?[^iOAC.UXuW~&7jg41z;z%gu}&%&{8|,~FGF$<kj+'Kx@/7CxBU~&2.Q2cOsQ`5MRV#T`~6^j9H=T0&pUaz;4~~~~~~~~~~"
def low2 : List Nat := eval% b90List "<OUMYd1#z8R(ql:~<a9d?5m54%,G4F#~8GqCeix88sc#Ehz~8jZ?T?T_$AL=Vik~2.)?ha/+t]8bCg7~146Cb>7`olvyCG<~)EwePT'{.pP^#>V~'=At:=:*MmrtMiI~$QKlc070@W`@ox{~%E?$<|x2R5BcEy~~~~~~~~~~"
def wild3 : List Nat := eval% b90List "@F:a?FA=m4H{6c<Xr.;~.N1xI5/OR`@O0%[o]p7~tako{JwGi+6f{izigf~*&f[g={f*UnnGu5'Z]~$'*SrFF>pk4D}V>'97~03{O4Qq{O7<Rlv>;B~$0Sgb|:BDE{Lhi;i@~)[NZH%+>/A|X|9mo~>W65jXhVYvpe%+l~_P%dC+?'Alk?QI~Z0d9@*AN>w3ZF~'|CoH1p2esJ<~DTL[e]cKdf~$t`[kS#j7~*c)Y:.#~;},&Q~[HU~$%~%~%"
def bill2 := pin s 2 w2 r2 d2 kept2 low2
def d3 := cache bill2 s.q wild3
theorem fineAt2 : (List.range (s.q+1)).map (gross (eligible w2) s.q) = kept2 := by decide +kernel
theorem h3 : Saved s 3 w3 d3 :=
  stepSaved cached2 low2 wild3 h2 fineAt2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h3
