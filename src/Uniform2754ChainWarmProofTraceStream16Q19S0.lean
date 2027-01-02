import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def s : Setup := ⟨16,19,1,15069632479549591020380023,Cube16B1.data,Cube16B7.data⟩
def w0 := s.state 0
def wild0 : List Nat := eval% b90List "~~~~~~~~~~~~H3rx=6.g>)i3+~$>F@|EImQ(5tj~%z]K/}1x/0Jj+~c(%S)c2oJGjo<~(N`7'*l@odc$~BC@a'8f2+y~$4fCJS_X%~$z>{;W/"
def d0 := cache (s.old 0) s.q wild0
theorem h0 : Saved s 0 w0 d0 := initial (by decide +kernel)
def cached0Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 0 []
def cached0 : Bank := Proposal.retrieve cached0Grid
def r0 := patch s.q (s.rank 0 w0) cached0
def w1 := clip s.late r0
def kept0 : List Nat := eval% b90List "G|gXEil?*(J_oaC]VpuGXWvq4wagR~5`P?$Rueg<gYL10ut]9&'vymvqz=U~$2^M'hA),y&tZB>d'aCt[hoxcf&l2~&;z@P,0Q>]`*,PKEx_9Nk;GRPIMX~([ZvJ7r6)gp.g7D.N7*1]Et,dD#~)fzk&&|Q?[>4|4pct`v=OQ4%:e~)%=m6qrYF*fY+7^]0$YCMLk+3~'3va6>rD?4)Je>8:&gKED?|2~%>ug$6;we<J4p},^zt#*yUn~$$zC>CQ@<XA%213Xy4P_Gs~DiuxXIiP_V,Hd@1lWMJ=~,Yy'&ZCiEyK8<42Q?)O~%==mjd#s^sc4TheqdV~Jv1_/*4sMH,UrTZh~(v3mAyz|S$jftfG~~~~~"
def low0 : List Nat := eval% b90List "~~~~~~y>1qw/L51CldR~$&=)[rCiWC3he1~[@,Va=hMIbgD}~+4[8`We9q,;5I~~~~~~~~~~"
def wild1 : List Nat := eval% b90List "%[_m{{xv$?y}Ob?vGALN0~&wtjzfVNlSLzTqN}|AaQ.~%[|KEc=3;KwoWjDnmyra0~$&)ZP:,q=8Yvl^`DG#Or&~;ZD|ROmrt|kqxe(M#cLN~'.U.[WJg)c<3^@OIAf?v~Ox(mO8G9;Mf{tW/%mcp~&U<%3QCR{T/(c03oq=I~4CB0/TT;jI_4oJ(Kk6~NVmAga}a|eZC0NwhQ~R+me<tZX3(78i|(o~&)`]dueMv/Eb^dc~2Yk]MvRvd}?cN~[5&H9hjdtTm~$o{;5<)f|5~'7%_&|Bq~*2tchM~+TTh~)G~%"
def bill0 := pin s 0 w0 r0 d0 kept0 low0
def d1 := cache bill0 s.q wild1
theorem fineAt0 : (List.range (s.q+1)).map (gross (eligible w0) s.q) = kept0 := by decide +kernel
theorem h1 : Saved s 1 w1 d1 :=
  stepSaved cached0 low0 wild1 h0 fineAt0 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h1
