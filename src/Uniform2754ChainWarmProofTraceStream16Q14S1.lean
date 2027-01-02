import Uniform2754ChainWarmProofTraceStream16Q14S0
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Stream.Stream16Q14
set_option maxHeartbeats 40000000
set_option maxRecDepth 35000
set_option exponentiation.threshold 65536
def cached1Grid : Proposal.Grid := eval% Proposal.stageGrid 16 14 1 1076235633916505472714514 1 cached0Grid
def cached1 : Bank := Proposal.retrieve cached1Grid
def r1 := patch s.q (s.rank 1 w1) cached1
def w2 := clip s.late r1
def kept1 : List Nat := eval% b90List "*_G{%_i[<ZF3MQ7/SPb7#p$}Iyi6~$;V$,=8xA:cm*y4huq[+LD=0}dV?~&)8AsYbR_dInFyJl,`G0(Q=xPB}~$K%0l4$9JG[%*`(q63{'vuzNBN~@i}]*dib:I|0iq#Tp.Sy..eh~&vZZR&0#<22Pv>G@Yd_TqA^~Cq=B.WGnbZvs,k|d}n}?4~%(DXOq;*90zt>%t.n5]t~+Z_GOelE3l/gx[Kyi0~=`beFXS6XSIoKK>Q~~~~~"
def low1 : List Nat := eval% b90List "%'t&6^(s$a3Ac~~(k:D}GUiFIHo(~3<`Sm(e=1?,(.~9i_ngA'rp;%ZK~,us+Ls|5dycfB~<g[5z1f+$c#t:~=8q9CgIzJ{Qv`~C^Zdv[gKyFIXN~,|`z:lH2Z`Y`Z~~~~~"
def wild2 : List Nat := eval% b90List "sa1g7PaY/Kva25jb:]}~l_{f'{$21cMs[VI`cDV~B}O<iU2(|v,Gs>Ea30$~,+hnZIvW.vj|dMw1c.M~$kLI;kW)TtvB#(KXcN0~9RLUqLJ*c[KNep.^OV~%$mm>,pn<?fL|@K;Zj~/^s(Nxsr%a}DeLp0Y~PA=&(.5W.*vSamnl~$,W|*O]e#mcD0?4Z~$&J$PuU{e;,md`S~&rR`]#Z[j/#ax~,bdoK}.`(sD~2^IiRY=;s~.+li@+y"
def bill1 := pin s 1 w1 r1 d1 kept1 low1
def d2 := cache bill1 s.q wild2
theorem fineAt1 : (List.range (s.q+1)).map (gross (eligible w1) s.q) = kept1 := by decide +kernel
theorem h2 : Saved s 2 w2 d2 :=
  stepSaved cached1 low1 wild2 h1 fineAt1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms h2
