import Uniform2754ChainWarmProofTraceStream16Q19S4
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q19
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached5Grid : Proposal.Grid := eval% Proposal.stageGrid 16 19 1 15069632479549591020380023 5 cached4Grid
def cached5 : Bank := Proposal.retrieve cached5Grid
def r5 := patch s.q (s.rank 5 w5) cached5
def w6 := clip s.late r5
def kept5 : List Nat := eval% b90List "2Sd;QX}fS(V$l}Tf/N(7pv~%/Lw`fG5J0SB3F?VT<+&_i~)AL]Fa+9=IBCb`2u@Ox]C~'^B=rnAitigLc{{6eL_t~$fo<A}aU/r0/;3dLI@S~Hcd1x%4a{>om|t8jj~)*kyM0Vgm8AwVACN~cDDbZ#:#<jr|Zb~~~~~~~~~~~~"
def low5 : List Nat := eval% b90List "fFuMSxiW>m?b3B~jawF6u$Nk5I_{n~R}O*/XITaGiJl$~Ih|v:dpYHI[)9L~<H&iggeBLz0l1V~3Y7?@wPU/CmN$j~'X[WXZgQh?p+D|~)_Pct=idgEqu`~[^>'o9&tsmw~&plX<slljk~~~~~~~~~~"
def wild6 : List Nat := eval% b90List ".0ba.3T6V}Td*yyG~%7&+'DloK{?;l&,2~,yS^?|JOF7DN3LN~ag4X+x$VmWD}jI~><V}qra,^5oS#<~3nu,/P3DuRKvh?~'ZUGY'^ng1G_KA~)j]J%K0Zzv=zQ~$,)g`g9?3W,z~$,ptvxkEyYi~$%a%X`D6yi~+Kx<#p{l~[=@=Ar~&7{yo~1.G~N~%~%~%~%"
def bill5 := pin s 5 w5 r5 d5 kept5 low5
def d6 := cache bill5 s.q wild6
theorem fineAt5 : (List.range (s.q+1)).map (gross (eligible w5) s.q) = kept5 := by decide +kernel
theorem h6 : Saved s 6 w6 d6 :=
  stepSaved cached5 low5 wild6 h5 fineAt5 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h6
