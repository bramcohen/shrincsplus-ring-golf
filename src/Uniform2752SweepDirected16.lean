import ImageStreamCodec2752
import Uniform2752SweepDirected
import Uniform2752SweepCertGen

/-!
# Directed 8-bracket sweep certificate for width 16 (`k = 0`, `q = 46..68`)

Regenerate with `python3 -IB generators/sweep_directed_2752.py --width 16`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected16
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

private def packedStream : String := "004sk0S7WNGC4m#KtO;11dsp$06&2M0R%oiK0Zi@051hVKtVx3L6QIgg#a}GONan31wlbVLqS5400D&nGyqPB051naLqtVGL_|f00096*hX4TvLqkJDLPAuC051bZM@LA200WNz0RTsV0096-fdByjU5EfL2un;&O-xNqO-_dZ0RT;g009O}OiW8lOKpe%FA7pqR8>?|RaI40R)GKk09A<q0S8o6R8&(_Q-g>AF9us&U0z*YUy=X;2VP!YUR_;XpM(G}2QxD>IzT`{LVy8Dg8?0k0ZN1cNdQTR051VSLV^KF07HcU0f_-hgaJtaOo#w4fB-3h0WgXIK8gT50zpAfhyX8u0dfFFfB*xI00D>rgaB2D055<6a{@_7Ns<5og#ms5UWfoM158a$Pk;aej{pIN0fPZdZioOcfB|;|R#jG3SBd}u09J(n0fGU20ECDDF9=*-UtnKfU|?a00097Ch5!MA0ek?Uga9uCG&D3jfdNH;0Z54e0gVAl07{4eFM$C`gaJs80ZoGeyZ}vz055?8y?_G1j{pIO0fYchhyX7IMMg(QMn{qW0fhm709J?qF9%3TN=r#fN=t|U0RT#d00DymeE?vH055<6bOTUNPf(En0fhm60B?u@FMt7e1Xos9S6Gh#0fhm90ab;F051n!UtnQiVPRs900D*pf&pKlga9uCH8nLnfB{H>0ZESl0fz$5085AfFM$LF0YpWS00D*pNdQiW055?8y#Yl=k^ljP0>S`MhyX8u1T_LlM@WeR!-oVsgakSOSBL;FfB|!W1RVfOjsO9M0fPcbNnwZpFMt7b1yN8@QBhKc0096|h5!MC0ek>(hyX7JR##YASXfz+00D&oeE^1t055<6cLQQ!Vq=j20fhm60HTBdF9<d^Ha$c{MMgx21Kg1TN&rlV055<91_DP#Mu-BGhyhB30Z9N)hyX8u04f1UMv4W4hXTTc0B!(MhyX8u0ds%>EC5Q300D#qJA(u|09l9tFMt7afCaIU00D&oegR5ihyX7KP*GA+QBqP<ivR(H0fU19d;oHY055<6cLiEmT3T9LhX4TpT801tg8_X2hll_#fB|;~V`5`uWMpN80097GhX4VD0ek?Yga9uCH#avvfdNGTMvMd8i~&giO^5(5k_O9*0ZIT+hyX8w1%i(SgNXvd091$oFM$L#0ZL1e00D*sIsjUT055<Au>wv_PKgDwhX*o*0et{thyX7JQBqS>Q&Uus00D#nfC5obbBF*hfB|;|TUuLNT#Nt#g8_nr0eb+6hyX7KVPa%uWMyS$iU0wH0fd7Ad;q0{051bLI5<9n1UZNZLy!fy085AfFMtF&iw63S1-1ZAhyX8u0o9EG){Ou>08xklFMtGNkO8NP11tbnhyX8v0`P$ZXP5+P0AYv#F91-01Y>~!1d#-208xVl<^XVr051VoSd|25h6UvSg@^zzfdcRWVPcL1X@mvkf(K=V1>gfYIXOUp0@;oTLyQ4Q08EGgFM<i7jt2XR0ZIT*hyX7DNPq(HkO}FD0fYcjhyX7EN=ktTDUbjGhXw5bS%?5HfeI7=Oos{>i3Dkd0e%2thyX7DQh)?xfCOig1ZaZ+eE@NY051YrSz3YwXom!3jRa=_ScZrIFMt7afCAJ2WRCy=hXH?u1>giaIyyl|fCM>^2t$bhNdQfV055|9Nss^mhXF|dP>298fC=RSN=Qk81+$F=YlZ^B091$oFMt6l0ZdAV2P%mKX@v#q09uFuFMtSv0Z&eg3K@$Fnt%johyX8v1Z0u~XNLiR0CI=`FMtKw09=3sXpID9i3Df>hll_#fB|#>Wq<|UkpKaO0e%3Zga9uEJ3Bi<NJxkXLz4`B08fYjFM$C>07-`i`;h@k08)qmF91q`1+j<;>WBivg#y9=RfqsD08D`l+KUG&iwLCxN=jRZ055<F6_5%UiVKwhWQYJSfDHu!R#brv29^y70aJ5`055<A+XG!(TwRO+0fYtSg98BoiHHC%fd$-v1>OK>h5!MG1?PkZW`ze>13WxDLx2H9iwHxH0Z9N*hyX8v0YsGxGK2w108@wnFMtBPjS1?F0>S`RhyX7DO@aq0jQ|0P2&4d9hyX7DP=E-cgbEn|QHlTohXH^9WrzSTfei(V4G92Niwy??R8(|`055<6a{yj|00WNz0fhm80$W>(hyX7KWoBn*W@l$;i2wnH0fd7GV}%D;13f)GM1TlDjtE1H0+RqyhyX7DOn?DNjter22z3BdhyX7DO@Ih<kO}IC0>T1HN>_*gFMt6l0#Hs*g95{p4pIPJhyX8v1+j?=8Hfimg#mp4W{3bU09Sww1&$2}g${{>5DEZwhyX7DUVsnvfe-kE4swhS_<{ob0E>tKFMt7a0BL{#1C0Oyg8_kq0{;M~ga9vq5qtqfOo9j$fdk=+2oZ?^NdQua056FK%aRK+0!vC&hyX8v1%ihO>WBiwhXTR?Scm{GfB`9i0WXFExQ`A|0Zv|s051VkQ;rH5h6|U30|WqPhyX8v2%P{}l?b1M0{#GYhyX7DUw{sQfB|)q5BG!-bO4Nq051k;XlZI`X=;xE0fhm70%vEaga9vq5qtngfd~|c5-gDnd;n93055|E%aIE)h6RlPR)_#E0Z&he51Weu#)Sd709l9tFM$L!fC=e|00E5-QUG6w055?OwgFUCi~s?I3zLKgDgbDR055<Dp#fW2fC!+E2%&@ygaTJrc!&Tm0APR)fsGINg%Np#0{{SxhyX8u0doawYHMq2Y=Zy+0BeT;0fYg40%&Ndga9vq62$;WfC7z-2o#MBdjU*ThyX8z2Fs8EON9di09S|rFM$HQgaW^g0>y*^!T?%`055?AG>!@B08@$tIsjmZ051VmRe}Yvhy|>O2Q-5RDgbGS055<Dp@0RHm<XQ&SXg<8055?HjR0bg5BZ1-kO5$hhyX8u0dxdxYiw+7hX4TpY=r;;gaLg4X{v+(FMttz0Y^=W39ym{=>SoP0563BjhGCs091$oF91)61do*k<^WfS051Shj0M<`3L^krhyX8y0@a5F+>Zk)0A`2)FM$mPi3Q*QSC15H0Ck7}FM$+Zj1}082VVe+hyX7DX@CXXfCpBA1>%(lT!jZ%fDViRNPz?(f(74~0Z9N-hyX8u0@j5Dmz4oY09A+pFN6Zsg8?{`2&n*AhyX8x5hjHN-I59+0A7dyFM$^yhy~!04G{omhyX7DT7V4-iv{402VwwrhyX8u6kdP@;EVtPivfiIi--U(0%~Vxfd^QH1>=YZTZRFG0H%ZhFMtk=07-!bu7?ftk^++eQ-}aBfd#II1>lkaNdQ)e055?7Mu-LAkpjX1S%?5HfeufG1>chj9spm6051SmfEbgC1>lbj4*+P0055<MZh!^givR(P0fhi}hyX8w6h?&w;fEJgi2;KEjEDd)3TtR%VP0NcV`gV)fd^iL1=orJgaBxT2+)8Ii~vf30ZEAk-;e=G091$oFM$QFi3Q(~0Z9N?hyX8v6ab0^;Ew{q09uFuFM$qEixe=91Udj<hyX8w1Rje30gVBM0BMK-FM<wog9YK06l4H+hyX7HV_;ifUx61=gAsL+2VDS-hyX7GY-wa-gc@1_WM+W@dxZyChXI0x2Uvg(i~vlF0S%H1IRI6N055|AhMECN09c3sFOUU#jRL{|TZjNJg#j*!0=bL?Isjpa0560W2a5%)ivfiIYKQ<YfD3bo4uOXUUx*0d0C|W2F9T#@Tv~w&T>xBx7g_*fk`n9yj)(v+18r($V}k^U1zuicXK8AJ2-=GX-Gv8OfDViRO@RvOjScgR0Z9N>hyX8u2FryKT$K~n09l9tFM|kHi~&K50>J=WhyX8v48D&K$%+Iz0Ah#$F9KRuR)P%)j0LTU2Pyz-hyX7JUtCsHQc+ic72kmm{(uJ=jRAuKTU&aF051e)V_jQWgA3UMU0-2hi4ydM0e}FHhyX7HZ)|2{VuT7}17>JyYmf-q0IP%mFMto#08W7c7l#e=kqb5fP*;cmFM$TjiU!J$0fPWqhyX7FR#Q!Y7;1qMjfnw4iUPs_U5EfL1z1&2O;J;V5k!I;OppPB0Aq*%F9us!QczA!Q-B+gff^Tx1+9k%DgbPV051e!T~}38f&yj(S6N$Ji4X&Z0|NkihyX7HXJlSnT7(PO172WaV~7&<g#mv6kca>;1aNI<Wn+a3VG3tyYiw<9Zf<XHZh`;-g8_s9tb_nBfD+*YPf|=!gBgXF0ZIT^hyX7HQ%y@yQGoz1ga*)%0fGQqhyX7HR8CA$Qi1?2g#yHm05<?$hyX7FR!~lW0APR~QGguSiUPZb1UUd?hyX7KSyNF^PEAcyfB|@e4G@h7F9KLtZHNFb1YTHHRa1ii)B#vpfFJ&d3MGXK8UTEV051b&UtL^<4N?JLVSp5Fj~LJZl868=18!($WriEl17T=qX@LQG0B?c-0fhm60Id"

def allRows : List (List SweepParams) :=
  eval% buildAllParams 0 46 23 (Alias29.Streams.decode packedStream (List.replicate 184 47))

def rowParams (idx : ℕ) : List SweepParams :=
  allRows.getD idx []

private def fastCharge (q : ℕ) : ℚ :=
  let u := MiddleBand.width (0 : Fin 3)
  (fast q 30 : ℚ) / u^30 + (fast q 16 : ℚ) / (16*u)^16 +
    10 * fast q 13 / (2048 : ℚ)^13 + 11 * fast q 15 / (1024 : ℚ)^15

private theorem charge_eq (q : ℕ) :
    MiddleBand.sweepCharge (0 : Fin 3) q = fastCharge q := by
  unfold MiddleBand.sweepCharge fastCharge
  simp_rw [fastEq]

private theorem directed_ok : ∀ i : Fin 23,
    let r := checkRowBrackets (0 : Fin 3) (46 + i.val) (rowParams i.val)
    r.1 = true ∧ W (0 : Fin 3) (46 + i.val) * (fastCharge (46 + i.val) +
      (r.2 : ℚ) / ((2^200 * 16^(46 + i.val) : ℕ) : ℚ)) ≤
      (sweepTicks (0 : Fin 3) (46 + i.val) : ℚ) := by
  decide +kernel

theorem row_checked (q : ℕ) (lo : 46 ≤ q) (hi : q < edgeCut (0 : Fin 3)) :
    let r := checkRowBrackets (0 : Fin 3) q (rowParams (q - 46))
    r.1 = true ∧ W (0 : Fin 3) q * (MiddleBand.sweepCharge (0 : Fin 3) q +
      (r.2 : ℚ) / ((2^200 * (16 * 2^(0 : Fin 3).val)^q : ℕ) : ℚ)) ≤
      (sweepTicks (0 : Fin 3) q : ℚ) := by
  have cut : edgeCut (0 : Fin 3) = 69 := by decide +kernel
  let i : Fin 23 := ⟨q - 46, by omega⟩
  have eq : 46 + i.val = q := Nat.add_sub_of_le lo
  have h := directed_ok i
  rw [charge_eq]
  simpa only [eq, i] using h

#print axioms row_checked
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDirected16
