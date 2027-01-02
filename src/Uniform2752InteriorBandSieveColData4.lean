import Uniform2752InteriorBandSieveColCodec

/-! Key and weight trees of column chunks [(1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11)], with their key lengths and weights checked. Generated. -/

namespace Uniform2752InteriorBandSieveColData
open Uniform2752InteriorBandSieveRef Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveGroup
open Uniform2752InteriorBandSieveComplete Uniform2752InteriorBandSieveColumns Uniform2752InteriorBandSieveTree
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveChunk Uniform2752InteriorBandSieveBound
open Uniform2752InteriorBandSieveColData.Codec
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def ch1c6 : Chunk := eval% mkChunk 1 651617148340546044793 1855267278315321557209 "s,f#0I^8ej1I#*N0cI0c~1#MSu)SsiTU<SsRTU$U`@j2IW^0^7_j3IWY8Z6#^:Vj4IX9T^7>j5I1GCSv0U`NW[uZ74^5bj6IWZ_^9Jj7IU]2Z6e^;<j8IWWm^4Lj9I#*o0E|0dC1#nS<{SMJSM0StXTUfUbmj:IWX2^8Dj;IWYXZ6D^:wj<IX9u^7>j=I1F=SukU[wWW<Z4c^35j>IW_6^8#j?IU`eZ48^3mj@IW]J^9)jAI1F^St#U_'W[4Z3]^2pjBIW]k^9kjCIUakZ5>^4sjDIW^q^6yjEIU^8Z3s^2%jFIWXR^6XjGIWXR^5sjHIX8N^}]s)f$)IWXs^68j*I1tKTgRXBTZe_^q_j+IV:BZmi^xDj,I1%~1v*SV6TZuV*XX>gZlr_$aj.IV<.Zr%^|<j/I1uQTd@X=VZkc^rDj0IV8VZo4^{6j1I#'}0Rj0R^0j/STJSR'T+FSQ+T*(Tfij2IV9<Zjw^zqj3I1yIV3XXGRZt8^skj4IWYyZnN_'%j5I1)U1t?SVwTd)V8%X?LZc|^vej6IV3yZsm_(+j7I1w=T[0X=wZq%^pXj8IV+.Zm'_&aj9I#(c0BI0SC0l;S9iS@}S?}ST>T0&ThTj:IV+NZmH_&aj;I1xCV1+XFmZs2^q>j<IWZ>Zno_'Fj=I1&C1vKSVVTZTV*yX>FZl1_$@j>IV;iZk<^{wj?I1uQTdaX>}ZlH^r#j@IV8wZoT^{VjAI1'(1w1SS#T_LV.kX7]ZhY_%%jBIV86Zq@^{6jCI1tKTg2XB4Zj]^sJjDIV:cZn.^xDjEI1r?TaoX7sZ_Z^q_jFIV38Zf>^vyjGIV38Zf_^w>jHIWXR^5ss&f%*I1tKTgsXBuZe>^q_j+IUb0Z5_^2Fj,I0hG1Ul1yESDJT(.T]%V1aXDpZryj.I1tKTgsXEgZbL^x'j/I1T1T*qV0PX@NZgN^tUj0I1tKTfmX@'Zag^z4j1I#%P0H,0G|0RESD)SCoSQiSPgSQQT)gj2I1tKTf+X<PZa%^|aj3I1V^TbTV6uXIeZgo^t5j4I1z/U^XXHXZty^zTj5I0jS1S`1r;SDJT*:TewV0{"

theorem ok1c6 : ChunkW gL ch1c6 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch1c7 : Chunk := eval% mkChunk 1 1855267278315321557209 2473233134415583117417 "s&f%5IX;zZ_%j6I1zOTbuXI>Zu>_&#j7I1V=T(eV5.XI#Zh4^vAj8I1yjT^}XGsZtX^y.j9I#&60@^0Ih0T1S9HS:yS:_SAmSUIT._j:I1w^T]VX@iZp@^tqj;I1UxT^<V1wXE+Zh4^vAj<I1xCU]sXFLZsR^y.j=I0h&1U*1x?SDJT'iT[aV5XXA^Zpmj>I1tlTkJXF+Zbm_&#j?I1TQT1TV00X?iZgo^t5j@I1tlTk)XA.Zb+^zTjAI0hG1Ul1yESDJT(.T]%V1aXDpZryjBI1tlTjDXEFZaF^|ajCI1SlT14V64X<6ZgN^tUjDI1sETjeXH8Z_{^z4jEI1R$T3aV2]X8>Zf'^whjFI1r?TaoXC{Z_:^x'jGI1r?TaoX7sZ_Z^q_jHIU^8Z3s^2%s$f&,I0hG1Ul1yESDJT(.T]%V1aXDpZryj/I1'(1w1SS#T_LV.kX7]ZhY_%%j0I1F^St#U_'W[4Z3]^2pj1I#$J0@=0@10C*S9HS9sS:>S;HS<tSB:j2I1'(1uESS#T`2V.)X<{Zi`_#Zj3I0iM1UK1y$SYHT3JTa>V3+XDOZrXj4I1(O1v*SvPTcDV4oXAyZi?_#Zj5I#,Z0HM0h|1'$SDJSRHSRoT2oT_|V,qj6I1(p1vlTb4U_iV6ZXCeZj$_#{j7I0i,1Rz1t&T(DT3)T`XV,HX:tZdDj8I1(/1s9T^]TceV4NX;TZ`j^v#j9I#$J0@=0@10C*S9HS9sS:>S;HS<tSB:j:I1'j1u$T]6TaXV.JXG<Zdb^rmj;I1'I1S?1r|T]wT`s"

theorem ok1c7 : ChunkW gL ch1c7 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch1c8 : Chunk := eval% mkChunk 1 2473233134415583117417 3114257209501773856859 "s$f&;IV/0V,'X;9Z`Lj<I1F~1u$U]RU_HW[TX=@Ze&^s2j=I#,Z0HM0h|1'$SDJSRHSRoT2oT_|V,qj>I1'j1u$T]6TaXV.JXG<Zdb^rmj?I0i,1Rz1t&T(DT3)T`XV,HX:tZdDj@I1(/1s9T^]TceV4NX;TZ`j^v#jAI#.@0J90lS1*7SDJSX+SXsT,PTj=V<kjBI1(p1vlTb4U_iV6ZXCeZj$_#{jCI0iM1UK1y$SYHT3JTa>V3+XDOZrXjDI1(O1v*SvPTcDV4oXAyZi?_#ZjEI0hG1Ul1yESDJT(.T]%V1aXDpZryjFI1'(1uESS#T`2V.)X<{Zi`_#ZjGI1'(1w1SS#T_LV.kX7]ZhY_%%jHI1F^St#U_'W[4Z3]^2ps#f'1I#$J0@=0@10C*S9HS9sS:>S;HS<tSB:j5I#&60@^0Ih0T1S9HS:yS:_SAmSUIT._j7I#(c0BI0SC0l;S9iS@}S?}ST>T0&ThTj8I#*o0E|0dC1#nS<{SMJSM0StXTUfUbmj:I#(c0BI0Up0kUS9iS?VS>wSXVT/bTiZj;I#&60C/0I&0SlS;TS@]SBNSBsSS^T.>j<I#(c0FA0TI0kUS=@SMkSN6SWqT,vTi:j=I#$)0@=0Ax0BES9HS9sS:>S@FS?ES>cj>I#(c0TU0V50kvSYiSU{T/8StyT0GTi{j?I#%q0I30J,0UWSCDSABST{SC8SWUT10j@I#(B0Tv0VU0l|SY'SUZT.sSSyT0hThujAI#$J0@=0@10C*S9HS9sS:>S;HS<tSB:jBI#(c0TU0V50kvSYiSU{T/8StyT0GTi{jCI#&60C/0I&0SlS;TS@]SBNSBsSS^T.>jDI#(c0FA0TI0kUS=@SMkSN6SWqT,vTi:jEI#&60@^0Ih0T1S9HS:yS:_SAmSUIT._jFI#(c0BI0Up"

theorem ok1c8 : ChunkW gL ch1c8 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch1c9 : Chunk := eval% mkChunk 1 3114257209501773856859 4862086562329978470491 "s#f'FI0kUS9iS?VS>wSXVT/bTiZjGI#(c0BI0SC0l;S9iS@}S?}ST>T0&ThTjHI#*o0E|0dC1#nS<{SMJSM0StXTUfUbmf)*IUxTZAF^Iqj+IW.V[k8_`Pj,I10z23;SluT}aVM#XmZ[[n_wgj.IW/]]2e_pqj/I23hU;mY#}[YX_aZj0IW(y]#P_okj1I#)'0Z90Xb0u1SdeSgaT@>SwkT=5U5ej2IV}o[f:_lXj3I2>jVgJY:a]<g_a{j4IWp}[xF`%Vj5I1<b20jSmZU9)V|8Y&y[cx_[#j6IVi6];Z`)Nj7I2?pU$'YA)]Bk_b@j8IV]o]$w`'Bj9I#*.0DU0`*0yIS;uSF@SE@SoZTI^UF)j:IVN{[Wg_|yj;I28fVS8Xr.[nP_b@j<IWn0[u4`%6j=I11?26,Sm:T~FVL>Y9#[Z&_v@j>IW/<]40_pPj?I23hU<RXkD[])_a{j@IW(X[q<_oJjAI15723;S`+U&_VXgXn@[X|_vajBIW#{[nk_lyjCI20vU;LY+L[dT_aZjDIW+k[ky_`0jEI2(lU/#Y,s[A'_^'jFIVfe](N_]>jGIVfe[MJ_[yjHIWp<^K6f*,I10922vSqsU()VT.Xd#[S=_zXj.IUxuZG)^JVj/I1_,TDgV`)Xk)[<._MMj0I20vUAqY5B[LJ_RFj1I#&V0K?0Jn0V~SKuSZ8S]JS[HSw/T;Lj2I20vU>>YBP[L)_c%j3I1fxUJFVdBY3}[>:_T7j4I28fU|LXt{[s._Uyj5I0xG1f*2/lSqRTD0U:VVtmYCE[e%j6I2;7VdyY0#]0__h#j7I1g=U(@VoeYH{[|'_dQj8I29KVU#Xx2[xm_j0j9I#']0E;0Lz0^&S;uSG%SIXSJcS`fTHZj:I28fVT>Xt:[ow_eRj;I2.IVJcXaH[Cu[:c_LGj<IWggZ=.^H)_Lcj=I0wb1^[201Sq2TA>U9qVaZXj,[Jkj>I28$W6%YD<[e{_cgj?I1g~UL2Vs<YLs[;H_QEj@I2;7W4:YP#]2J_XkjAI0sj1eE2>ESq2TR#U,HVes"

theorem ok1c9 : ChunkW gL ch1c9 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch1c10 : Chunk := eval% mkChunk 1 4862086562329978470491 6033454881379287433307 "s#f*AIY0t]8ZjBI2;7W34YW.]2)_d+jCI1fxUI@W6PYE'[?@_TxjDI28fU{gYWo[ri_U8jEI1_nTOHVr6XhX[Mu_W(jFI20vU;+Y+m[dT_aZjGI20vUC<Y)a[g%_S+jHIUx4ZA%^I0f+,I1I/T$+UjkWjHZ>>^D|j.IW/}[tN__Jj/I2+=UB6Xpc[T:_X)j0IW)>[t._^ej1I#)'0X,0W|0u1SpLS}eT=mTA'T</U5Dj2IW/}]3k__)j3I28fW2NXu@[r'_V>j4IWzy[Va_|8j5I1<A29?T#gU?oW&]YFR[rQ__wj6IWnP[me`$0j7I2?/Uk%Y?>]@>_s%j8IWjX[cH_~Dj9I#*.0G&0^`0yIS>%SO6SO}SnuTGrUEDj:IWnq[mD`$Pj;IWhLZ?:^M'_Smj<IX_s^CFj=I1;[2+1T#FU?.W%wXq2[S~_^Pj>IW}k]Dq_~ej?I2?pU}RYG.]D6_XJj@IW{_]DP`#kjAI17d24bT#FU1:VlyY)J[WU_vajBIW~0]F}`$qjCI28fU|+YWo[ri_U8jDIWys]IN_|XjEI2+^UKLYAk[AH_mBjFIW+J[l>_`0jGIW.6[js_`qjHIWyR^KVf,1I#'<0MK0OK0[;SLZSa}Se:Sc2ShUTKmj3I12E26MTy_U*VVQ}XbX[Q1_z8j4I1IOUgNUm}Wl4Z;m^Cvj5I#0L0P^0vO19lSLZSk8SlDTB.U7MV{>j6I12E23[TxXUlVVMeXo%[X;_v@j7I0or1b32:MT8>Tw<U#RVnHY=b[}6j8I1/32.=T|qVPPV[8Xw6[bQ_jXj9I#$k0AC0D(0DQS<#S<JSHVSF/SE+j:I13*24AU._Um<VNJY/'[]t_x+j;I12$1`h27[U/DU*6VQ]VcFXlY[_cj<I1JU2,WUpeUl6WkoXrX[Td_faj=I#/F0P=0of1//SLZSjsSl#Tw%U#;VMPj>I1=G20jU3}U=BV|yYJ)[KM_NVj?I0v[1]U2*3T>cTBeU8JV`uXiG"

theorem ok1c10 : ChunkW gL ch1c10 :=
  ⟨by decide +kernel, by decide +kernel⟩

noncomputable def ch1c11 : Chunk := eval% mkChunk 1 6033454881379287433307 7232493175801655853147 "s#f,?I[R{j@I1:52.~U6oU@uW'cY5m[G5_O<jAI#0+0L$0rx14nSLZS^kS_VTPBU%hVWmjBI1=G27tUC]UvsW#kYS@[_?_NwjCI0x&1^[201SrXTA_U:6Va{XjM[K0jDI1;;2+1T$mU?NW&<XqR[S~_^PjEI0q=1e$2=`SLZT8iTy.Vq:Y%W]*mjFI10Y26,Sj'T~gVKyY9D[Z&_v@jGI10Y25&Sj'Tw}VRcXz'[hU_yRjHI1IpS~aUfsWg6Z@k^F&f./IUwNZ>T^BFj0IW*#[`w_OPj1I#)'0WG0YG0uQSrySymT<gSxPT>;U5#j2IW0c](o_P6j3I26zW6gYSV[`<_d+j4IW~P]Ew_g:j5I1=&2=7UFoUv2V~eYUm]1M_lDj6I]7X^L<_x@j7I2:rYNoYT<[}k_usj8I]E+]5V_jmj9I#*.0]E0`l0yjS}DTJ:S{BTK(UFJj:I]I#]?2_y%j;I[p+]>+_{R_hej<I^R6^URj=I1=h27tUFoUumW#)YR{[^z_Nwj>I[Om]9._r<j?I2?/Y?TYVH]?X_e2j@I]&8]GB`&}jAI18I25GUFoUs@VuoY,<[[,_w%jBI]0.^Yk`(ijCI2;7W3TYWN]2)_d+jDIX#V]F}`$qjEI21[UFoY36[E@_q{jFIV~4[o0_lyjGIW$@],F_nDjHIWxL^SFf/1I#)i0^l0bW0zpSrySbBTG'ScsTN[UHwj2IUwNZ<i^Bgj3I1`tUKmVc]Xlq[<o_Mnj4I2+~U}2Xs4[T{_Qaj5I0v[1bt2:MTO'TCJU7eVtLY%x[|Pj6I22AY2%Y/>[^0_esj7I1aYVqgVoDY>>[{B_bfj8I2,dY@ZXwm[c._ikj9I#&w0N10QW0_nSGgSfaSKHSn9TN>j:I22AYU8Xo}[Z__f8j;I26YYQ@XcT[Ua[=u_Wjj<IZILZ<H^DR_R%j=I0v|1]U2*3TO'TCkU8kVa:Xih[R{j>I2?pYEyYR0]C0_g_j?I1b?V^4VuHY&T[;i_M,j@I29lX}FYMs]$<_N.jAI0s(1]v2/KTO'TQ>U')VV>Xf5[H>jBI2?/Y@:YVi]?y_e2jCI1g~ULsVs]YLR[;'"

theorem ok1c11 : ChunkW gL ch1c11 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Uniform2752InteriorBandSieveColData
