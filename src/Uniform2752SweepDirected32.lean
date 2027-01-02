import ImageStreamCodec2752
import Uniform2752SweepDirected
import Uniform2752SweepCertGen

/-!
# Directed 8-bracket sweep certificate for width 32 (`k = 1`, `q = 46..72`)

Regenerate with `python3 -IB generators/sweep_directed_2752.py --width 32`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected32
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen
open scoped Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepCertGen.FastLit
open _root_.Short2755.Primary.Grid.Join.CoverageSplit.Rare (fast fastEq)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 200000

private def packedStream : String := "004pj0ShoNFfcbeJUu=?KR}QG0RTUN009I(K0ZE3hyX8v04@SRKtYiJ0fhiH085AfFM$9q0zpASkpKaO05kwjhyX8u04)YWLqtSGL`8)F0RTjY009O=LqkJCLR5$VF9$+IMMg$PM@WtU0RTsV0096-fdByjU5EfL2uDduOH52nO-_dZ0RT;g009O}OiW8lOKpe%F9uFfQBqS>RgwS!2UJv4R8vz^gNOhx23J{ITwPvYk^lh*US3{aU0q$Dg8(lCF)=YQIG_PZ07-}dFM$C`gaJqZLxBMai2+K40Z9N%hyX7DK7awFfdDCp0X~NS0fPa408fYjF91M+0d@jKMMjMP0f+&F09A+pF9t(JMn_0UNs#~ng#ms5UWfoM2S`dwOifNsPmTZqh5>^COm2t(F9A<cfdO^`R#sPu00972g#ZD90et|3hyX7DSb_m}0$^ZahyVcqV1@tzf&qL0po0J}1Tr!*GC70-kpM%800E5wN&rfT055_8c7y>)jsZ=B0>}VOhyX8v0d|1_OO5~mhXI5DP>2980YXE90>Y610fhm709J?qFM$Df1W8ItN=t_T0RT#d00DymeE?vH055_8cL7gOkpKaO0e%2)hyX7KQBqV@R##V8j{pIM0f7Nkg@^zz2U=WRUSMEhVvYa-h5>>BU!j8lF9kC*Gc!6rg8>_l00D;r&j3q^055|C2>?Zq00D*pNdQiW055<5E`b8TkpKaO0>S`MhyX7ELqvfB!ifUIhXg!?1Udj$hyX8w0e1pROH7Rb0fqsC0!c|>hyX7EOH6?Qb^=jRQicEl08xej0fYg30C0!^FM<Jg0a#g)00D&oeE^1t051YtU0;C#b^v3L00D&oegL9_051hJG&D3jK!X7rnE^@wOo#w406~HRlZXP8hyhB30Z9N)hyX7DLV^KGi3Nj)0>Xp>!2nW-055_8cLGUCN{avigakW-1Udj&hyX7EM@WJNv5)`(g#ms6N@9orFM$DffB|&?Q;PrrgaLzt0ek>*hyX7DQ-T3^0$N&IhX4TpT801tg8_X2hll_#30z)aVPa!sWMpN80097GhX4VD0ek?Yg8(lDH8nLgJwcEI+>8N908NMhFM$C`jt0w%0ZIT+hyX7ELqvcE_>TpGi2}j^REPjC07ZfXH~>qK00D*sIsjUT055|Dv55t;hX*o*0et{thyX7EO;3UcDv$sHgaLp8QBiY<051nrR#;hDTU%U=00Dymf`b8j0EvhIF9BU&fdO{{Wo2fG00D&ogo6Qm0HuQfF9kL>Ha0y$fdprW2ttqrxByFt051SSjRyLU1-1ZAhyX7DLxuw$lmj6GMMY7F051SVk_Rb@11tbnhyX7ENJ)eQXO{$O0AYv#F91z|2UCFrXORSG08xVl<^XVr055_BXOaYHh6UvSg@^zz0bO2_1Zac><$?!ggazOQH#avoK0=TMf{X!408EGgF9AbDkp}vT0ZIT*hyX8u1>KPe>4^b^08)qmFM|Ue07{Pl0fz<c09l9tFM<Jf08NGp8HogGg#ms5Vu%1Qfdprk1ZaZ+eE@NY055|D-hc#Kh6H4d1ZM$QhKK+!0bXB%1Za-{0fzy9gazOPI5;>sKZgNHl>}=6MNNnRFM<m)07#Gk0fzxe08oekFM$DelL_gD0>J=OhyX7DM}h*vh6gH%1Zjl@>Hu1Z055?AXN(FNiwl~71Zao=FM<STkpyUm0e}E<hyX7ER#$=qXpID9i3Df>hll_#0bgK&1>OK<kpKaO0e%3Zg8(lCIXO8wK!pKGm<)XYPly07g9|c-2K$i#N&r%b0560GCy)u}07``d!T?o>055?EpNt18iwLCxN=jRZ055_H7>)`ViVKwhWQYJSh7AaU3xSah2mw=bhyX8w0e1piTwRL*0fYtSg98BoiHHC%fdO}c1>FE=g#ZDF1?PkZW`qY=1Ufo8IzfQ}Ns0(Vj{!*lP>298nF}(60Z9N;hyX8;3F(aj!T?r?051SZg95^g00D{!qySuq055|Jj{s4R00D;qfB<EP055?7cZ&@O09K0)2Le=7bcg^i23T5KTwPsWj{pIM0e}KqTZ)JPF92bI0e1ptXK0B40fqsDg9l@T2UrC=J3Bi<N010Zi~^GYQHTI907#JwGK&ax091$oF9AtOk_qaE0>T1HN>_*gF91t}0>YUNQUG0u051Sef(jXj3L1z9GKB$s0A`2)FM<JfjSUEe4vB*U0swW0051Sqgb(<H4swhS_<{ob0E>tKFM<Jg0cdHB00DymfrA470H=chF9bY1JUl~z2o#VA6Nv#y08)qmFM$c?kqa`21PcIFhyX7EN=u0e>WBiwhXTR?Scm{GfB|-j0>Y0DQ2|a~hyX8x3y+TltA+{}0#Q+ChyX8x2%(e+pMwJa0CtD~FN6>Hk`MQU5p)2IhyX8x0e1juj{pIM0e=E#XQ+b!F9bb3Jv~H>5-gDnd;n930560D36Kjhh6RlPR)_#Efdasa1%rnI!-WWe09l9tF91!02y=-50gVn)0AGjzFM<n?jS{+q3zLKgDgbDR055?Ep@ImYjtHTI4uk?%S9pj3FM$znjSu*R5qX3I0051M051V$W`O~A0&8n*g8%^lYli><gaLg5XlSW}055?QYyd`&5-g1jdjU*ThyX8!2Fs5DON9x`09S|rFNg(#jsnGm0>S`VhyX8=4p9J8iUc|UV2A)OgaxqxR*40yh6gl*2Pyz*hyX8y2%(n<p8{A|d58cn0bO2_5BP`+kO5$hhyX8v0e64_bpUOL0097Og#ZDB0et~!s)GP8ffeZhMTQ7)l@2BXN=i|P051VaN`wrmmkh1|REPjCi3p#R1?B)(hyX8+3Kx$GBLH29055<MZh`|Hh6UP>11bP!hyX8x2UUp$+Kv=!0Ck7}FM<bFixt_82VVe+hyX8$2Ue8_T!aT$ffscFMoOOnNdQua051Sbfefmf0Z9N=hyX8u11^XNpOOfv09c3sF91$~1>c1Q;F1(I0Z(3t055<I28j!ikqr?5XNUkVfB|-l1>lYcVgPoC055<6c7O*}i~s?P0fhjIhyX8u3PJ*CXlaH8;fM!Yh5>>Arh@=4ffQ^2M}PrHhYj<S0+Rq!hyX7DOo|2Hk^xBoR)_#E08NVp-;n~s09l9tF91)B6flqkp#Wcq055<6c8dkzj|~q1XovtW09S$zfQkSCjRA!KcZdKl0A7O^PJ#vEh!<3e0fPXHhyX7HXJuezXMzEFh6UG*0fYc(gb2`q5qtqiOpFclkO4^mREPjC08NYsD3Ae309S|rFM$9piUr?~0>J=UhyX7DP>vKZjs!XYV2A)O08@e(nTh}bjR#@?X@~$X09b?+UVsaFl@w$Ec!&Tm0bgK>5pa<QT>y=U051Y)W@3UE-T-8P2-blCdw~Vli~)j#2Uvj-d;v*Kjt3}?0+Rq$hyX8x3Fw*uN&r}h051SfjtHQR0>S`WhyX7DQI8MFjRZOXVTb@PfEo{h8V-vEt&0JL0BVQ;F9BIvi4K5=2VaN*f&h7l051YyURr_`+W=#Q5p|Ce>;R64051b+XJcW51c(D(WoK!G2-%AW-Gm2Nff0NFN`(TEi2)Ie0Z9N>hyX8#2FsQc)&N<E055<NiGc{8i2*^406G9%hyX8v1UQcm$ch9y0Ah#$FM|ySjs>lW2Pyz-hyX7ET3CP`1BecTh7bIQ5q|)BhyX7KVP9KWSXftGgBMqd7gB`-0|1YR051b-Xk=o98dwBhW@u__kO<lUtAhY9ff0NGOi+mvq>>9Z0Z><n056LM%K%f605||zhyX8x1%inIL5=}~09}XxF91}61UQZy&4~m$0Aq*%F9TOqP*j5&6O09}hX*PEY={6a0$f^EfB<oU5C4S-sEh%E0$f~shyX7GV_{rcgc@4_UW^j-g#!Tqkca>;0&Hq!fErnZ4POdpX=`k4Zf<UGZ*GDB0fPaA0IY)mFM$*e15Hs+Pl5uIm;p)vScm{G0#Z;=fDEjM0ZWhpf&g2H051bmQA|*Q3uT1`hmZk+0A7dyF9cOnPE1mR3Ga&nyN3ih0Az>&F9ujvQBO`zREQcEj0Z3RSXga{051YvTULY(PXkd{T3m_>B!vnZ0DOo5F9Kv@U4{$T0AGO-evcT?0FsCRF9L0AW`P=5ga?HJXlH4G0eJv#f&c-90e%3jg8(mr6ovy&O-fFR4fl@$NdQ@h051bjPD@FFA8CdL(T@N(09=RwF9lIgOiEBvf&#{i0>g&_!2n-~051hoQBF)uQi%`Hj1flyR#s(*051YoR8fK+j{sDM4H1hQkpfv+ZioOc0$W*Dg%$JxSzCY#C65Xp0bYHG051Y!U|oa&Nd{S2U|(TmWsekW0F#ISF9K_6W{DSU2We<(ZEkOGaD)H>f&qa5u7dzCf)^MCN=ZmgO;3UXl#Bz`h5<<cT8IEI2un&yNl#KyQB;lrN`?VR09}XxF9u9YN=i^qQGg<Bh6e(T0>S`bhyX7DPJtVo15!~_R)7RSf(vYq1Udj_hyX7DQG*E*1XWa4RabxqG?5#Q0B?u@F9B9nh6-N-T3K6*5qyLS8vuTY051VuT!<L(0%2fcffR0x4GsX5hyX7EW@U>9eF<u5Yi?|9Z*XvNfdB!50e}Fng8(mr4vhdyf)_*tPfk!%Qh)-OkO`9lR8(7t055?7Nr3@N0!&d<lL1NsRaIVy051SdgAT+4QBX}%gdr4$1$~7A!2n^1051Sfgcz>_Q&LY<h8gXN1Udp(SZ9a;F91@874d)pd4d(Tfd@5-7bpQ+aEJge0asRs3*`e_T3la%3!RM$8~}ib051VvU5Oa%0%Boffejgp4GaL4hyX7EXJ(8Z&IoI2XKZe7aB*^h00DvleE_h7055_8697zw7YG4RPlo|ZivdXhT!;WK0ZmMW5J7<g#e)xbi~&giUx)xN08WM!sel5;iy;<;0>J=chyX7DP=_Q#0#s8~i66~|0e=8!hyX7EQ&NWwPy$z0Scn%dh5>#6afkpf0a#aw81VsIUxf-Khzp+pfrtPv0bgE<3UC8sVqau|6mp3UkN}p5051S&gBa<E8gT?{YiMU}fdP4i00988"

def allRows : List (List SweepParams) :=
  eval% buildAllParams 1 46 27 (Alias29.Streams.decode packedStream (List.replicate 216 47))

def rowParams (idx : ℕ) : List SweepParams :=
  allRows.getD idx []

private def fastCharge (q : ℕ) : ℚ :=
  let u := MiddleBand.width (1 : Fin 3)
  (fast q 30 : ℚ) / u^30 + (fast q 16 : ℚ) / (16*u)^16 +
    10 * fast q 13 / (2048 : ℚ)^13 + 11 * fast q 15 / (1024 : ℚ)^15

private theorem charge_eq (q : ℕ) :
    MiddleBand.sweepCharge (1 : Fin 3) q = fastCharge q := by
  unfold MiddleBand.sweepCharge fastCharge
  simp_rw [fastEq]

private theorem directed_ok : ∀ i : Fin 27,
    let r := checkRowBrackets (1 : Fin 3) (46 + i.val) (rowParams i.val)
    r.1 = true ∧ W (1 : Fin 3) (46 + i.val) * (fastCharge (46 + i.val) +
      (r.2 : ℚ) / ((2^200 * 32^(46 + i.val) : ℕ) : ℚ)) ≤
      (sweepTicks (1 : Fin 3) (46 + i.val) : ℚ) := by
  decide +kernel

theorem row_checked (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut (1 : Fin 3)) :
    let r := checkRowBrackets (1 : Fin 3) q (rowParams (q - 46))
    r.1 = true ∧ W (1 : Fin 3) q * (MiddleBand.sweepCharge (1 : Fin 3) q +
      (r.2 : ℚ) / ((2^200 * (16 * 2^(1 : Fin 3).val)^q : ℕ) : ℚ)) ≤
      (sweepTicks (1 : Fin 3) q : ℚ) := by
  have cut : edgeCut (1 : Fin 3) = 73 := by decide +kernel
  let i : Fin 27 := ⟨q - 46, by omega⟩
  have eq : 46 + i.val = q := Nat.add_sub_of_le lo
  have h := directed_ok i
  rw [charge_eq]
  simpa only [eq, i] using h

#print axioms row_checked
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected32
