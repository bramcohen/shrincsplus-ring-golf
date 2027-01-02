import Mathlib.Tactic.Eval
import ShrinkMaskTests2752

namespace Alias29.PairLite.Tape.P1.MaskColumns
set_option autoImplicit false

theorem fits_at {mask : Nat} {B : Rates} {lo n : Nat}
    (h : fitsSlice mask B lo n = true) (x : Nat) (hl : lo ≤ x) (hu : x < lo+n) :
    fitsSlice mask B x 1 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have e := List.all_eq_true.mp h (x-lo) (List.mem_range.mpr (by omega))
  rw [show lo + (x-lo) = x+j by omega] at e
  exact e
#print axioms fits_at


theorem fits_merge {mask : Nat} {B : Rates} {lo a b : Nat}
    (ha : fitsSlice mask B lo a = true) (hb : fitsSlice mask B (lo + a) b = true) :
    fitsSlice mask B lo (a + b) = true := by
  unfold fitsSlice at *
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j < a
  · exact List.all_eq_true.mp ha j (List.mem_range.mpr h)
  · have e := List.all_eq_true.mp hb (j - a) (List.mem_range.mpr (by omega))
    rwa [show lo + a + (j - a) = lo + j by omega] at e
#print axioms fits_merge

theorem coherent_of_all {mask : Nat} {B : Rates}
    (h : fitsSlice mask B 0 9 = true) : coherentCheck (offers mask B) = true :=
  coherent_of_fits (fun x hx => fits_at h x (Nat.zero_le _) (by omega))
#print axioms coherent_of_all

abbrev F (m : Nat) (B : Rates) (a b : Nat) := fitsSlice m B a b = true
abbrev P {m : Nat} {B : Rates} {lo n : Nat} (h : fitsSlice m B lo n = true)
    (ok : lo + n ≤ 9 := by decide) : test B (offers m B) lo n = true :=
  slice_of_fits h ok
abbrev M {m : Nat} {B : Rates} {lo a b : Nat} := @fits_merge m B lo a b

private def widthDigits : Array Nat := Id.run do
  let alphabet := "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+:;<=>?@^_`{|}~".toUTF8
  let mut digits := Array.replicate 256 85
  for i in [:alphabet.size] do
    digits := digits.set! alphabet[i]!.toNat i
  return digits

private def widthRead (b : ByteArray) (start len : Nat) : Nat := Id.run do
  let mut z := 0
  for i in [start:start+len] do
    z := 85 * z + widthDigits[b[i]!.toNat]!
  return z

private def widthBook := "00000000000000001j00000000200000stY$00000003500000000V00000000F00000ssMq00000000U1k!l@Bh*t0000f(RkU00000004o00000ssNW00000001n00000001k00001ONd91b{53~ZJv00001^^+338eA*N2sP3HLrvZBJN00000000!0ri2:0ZnG000!{_L+:00001OP(}00000000S1m(iv7*7Z00000002P0000000070zej1~y9:00000stX~00Ny9w0F+00000000E0000g9stV00000tg|;0rt=&91PG0#jf*ilDn0!bHCephH0000}nt6F1d=UUqrDY00000000#00000001o1KX4RyI4z0000}l__~0sr&Ys3?I0000000042>@A7}+dT1d=UZ#=Og00000001h0001eV|my0sr&Ys?dQ00000ssKR0IjmScUiC0000hX5hR0000hX^6Z0000h6o|Y00001OPz<0!bHCek|x000VfOePc00Nx<&:hF00lW({OGj0qx2D;pi<000000;oX00001OP(>00Ny9w0L`0rt;)_zVG1d=YO{I1Y000WcK(X)00Nx=9EGC0000h5%uP0rt=&8{$w0000000030ri0?X=dx0ri2+~m180zej4mM341d=YO`UcQ00000006A00000tg|700001^{D@00000002T00001^^+)000VfPR<k000WcNU873HIy*6|H:0019asu}_000!{`{|200+Tx)*SV00:8q%=QA0Ii:WtoeX0rt;:hNIO0sqRh4VJm1d=YO{8`X00000ssJl0ZxD9tm`@0riGr#t$x1m(i!Jfgl00Oa*?_J?0ri2+{C#z3HIy=J6460000f*2u&0000f*2vk0001eV|gw00NTB&quc00Oa*l3;t00Oa*npk_00lW({Ju20qx2GaDc60rjf!o`)_1M31(*T~m1d=UUp%oQ1kz90j}!41m(iv7W)V1m(mpaO=Y6YhMT+Mck000!_Ux}#00NTB&oXx00Nx=7d4{0sqRh3hue0#k`zA7XR00000ssKV00001^{7(000VfPSa!00+Tx({%N0H:T;aFp;0ri0?Y!2(0rjf!o8K:0rt=&8o1C000Ve|DL(00+T`x}7B00:8q%1#20IXzZ@d7C0ZvvNbt3n0ZvxI53zE0riGr#pJG0!bHCeptb00001^{7>0000h5#YQ000VfOc2x00Ny9w0F^00:6wESGr0s$EcCjui000000;ob0000gB&r(0001eV|go00+Tx;Jo#0H:T;aFv|0ZxD9oclD0ZxD9oclT1d=YO`LWP0000h6rJX0ri0?YvgO0riGr$2hK0rjf!kv}d0!bFFQQnH00001OPz{00001Q0_E00002mk^I000!{_QVT0ri2:0V3w1b{59Bi6800000000600000ssMr00000ssNS0IXzXT$)C0IXzZ@hqt1M31((#_X1d=UZ$z;o1m(mpaX`Z6YbarD_Zv00002LK_*0000hX`TE00lW(|~Rz00:6wENuA0IjoN445k1M31((s<W1m(i!J@&p1m(mpZ|uV00000000C0000h6o{s0000h8SUn000!_WZ9_00Nx=9EA200Oa*>J8y00:6toz*200:8q$|Hi0ZvvNdUE%0sqRh3h)y0sqRh4VJ$0!cu46B!`1g5}s3L$51g5}s49RD1m(iv7)`F6hI_fQ30t00000006200000ssMm00001Q0<C000VfPSg;000z~tqw+00Oa;Aox#0IXzZ^QtK0IX@DMKWC0ri0?X*_G0sqRh4VV)0sr&d&CoY1d=UZ#}Uh3Co4TE%p!00000tf:e000U~+PI300NS>>c@&00NTAgQ|t00Ny9v|^60ZxD9r<*z1k!l@Bh*l00000000y00000ssKQ00001^@wu0000h6rKD0001eVA0q000U~+SwO000Ve|DFv0019Y3lbl0019aq9Ot00Ny9vm?&0IXzsK^k@0IX@Ax9*80ZxDE!lLj0qxHtr9?+0qyf81wjn0rjf!kv}N0#k`&MG7h1d=YO<Z;k1kz8||a)_00000005U00000ssNR00001_&XB0001eV`J:00+T`x}1900+T`#XTh0Hm0!>(#:0H;M6u;%H0H;MOuyx<0IW~wcDhD0IX@DMuuG0a(b:&g?@0rt;:hR#(0s%rT#5?M0!bFH=<aP1M31!vLPW1M31(*d5n1m&5%gN;v1m(mpZ<oU3Co4TFrE+000000031000000;qw00000ssNV00000stY#00002LL0_0000fCvD`0000f(RhT0000gBT&l000V0CqR*000V0CrjQ000WcK(Xy000!{_Qhn0019ar*Z:00Nx<%}`700Nx=9oeG00N>pBGiB00Oa*m#}:00lW(|_(I00lW)1Yo800:6wFF$z0IXzaKsSH0ZB1bmYT@0ZvxH~^Rp0ZxBF3FNR0ri2+{8II0rjd(~Yxb0zej1~yF<0!cu9IKbB1KX4RyI4r1d=UZ:lWT1kz90j}!C00000004k000000;nv00001{h<G0000f(Rjo0000h5#Xk0000hX`TM000Wcov&40019ar<{T00Nw?)*:+00lY!hlq(00+T`xk)700:6wIkfo00:8q%*%q0H:jS=V=30IXzZ>#`{0IX@Awwj40Ii:WtoYN0IjmSf%&i0IjoPqtcC0a(b&xipO0rjf(w&vt0rjf(#4hA0sr&d(0Dg0s$EcC{`m1M5_o}*X=1b_pCX>C61m(i!Q#QU2>=HO(%OC3HLrvZBJ76hI_poKwA00000002O00001{h(E0000f(QV|0000hX7&60001d7u)(0001dZZ%)0001eV9_g000VfPPo(000VfR35;000WcMgi~0019Y6AB:00Nx<&:b50HmGJS~120H;6lR&|{0H;6)I`zz0H;MOt0mv0IXFE?T%T0IXzu*49{0IX@DQ6^m0ZvvNboh60a(b&v*e80riGr#t?_0rjf(!G`21b{53~ZVz1b{59Bi5@1d@R8CNe>1k!l|Nqu638bI16|d83Co4dc}0900000tf+y00000vI8N00000{|h%0000f&d}M0000f(QY}0000gB&5p0000h5%!Z0001eTWjl000VfOe<s000VfPR<s00NS?IFp`00Nx=7cfv00Oa;CP+_00:6wFBJI00:8oHM^i0Hm!wVKv*0H;6lrYi!0H;MRKw:00IXzsKgM<0IX@DMO@t0ZB1eB{N20ZB1eB{NA0qx2EE^sr0ri2:0Zza0riGr$7F}0rt=#jY@o0rt=&5E#%0sr&Ys3?20sr&Yzz~50!bFH=@{)0!bHCbGK+1KX4W;Q?C1M31($Jp01M35u@Pgb1m(mpaYJ>2>@A7}+dD6Yba#cC8C6YhMT+McE6hO%H|V3i00000004p000000;ns00001ONdH00001ONjJ00001^@xa00001^^+B00001^^?D0000f&c:A0000f&d|g0000gA5_Z0000h5%uX0000h5%v50000hX`@U0000hYT^t000V0Ct)5000VfPR_u000VfR3s3000Wcm|s<000z|73g<00NS?IH=x00Nx=9oY600Oa;DDY200Oqk^{l>00+Tx:W2t00:6tpnWA00:6ts~sg00:8q%=QQ0Hm^FB$4&0H:Tp;TqE0H;6lt9t^0IX#Ui0Gs0IjoPqo@s0ZvxI53<Y0ZxDE(vt80Z{X8LWo60Z{X8MKDE0a(b:*^EO0qx2GaDb}0rjtjTqNf0rt=&91ba0s$EcCjuy0#jf*ilD%0#k`z9u9N0#k`zA7L70+M2>B)x*1g8?bJQ_61m(iv7*7J38bH`_<q<38bI16|dO3LhIttWjR3LhItt)*V6G=a2D_^G6G`Lrk5NI0000001G!00000ssJj00001^^+(00002M8h00000f*c{o0001x}+ll000U}<S?%000VfPSa+000VfR2~!000WcNU25000Wcovx_00Nx<%}_~00Nx=9oYE00lY!mv=A00l$Mt:&j00+VsYg=%00:8qzk`C00:8q%=cU0Hls#W*tn0Hm0!mes50IX#UhHE40IX@A!j6e0IX@DKjK{0IX_7;^^k0Ii:WtoYV0ZvxI3S!I0ZvxI53zU0ri0<:AtG0ri0?W9)00ri0?X=p_0ri19!OX{0rjtjTF~b0rt=&5AIM0rt=&5E?00sr&d<+wL0s$EcCj)$0zej1~y9+0zf}{D(Al1M5}e8Uvc1b}|@RnL91g8?bJRIk1lxK5F|BJ1o~C`h<|A1o~C`iPLE38eA_lKRC3Co4TFq>U3Co4dd+mH6G=Z?=!Kz00000ssJp00000tf)d00002mpcz0000g8(7N0000h5#YP0000h8Q7+0000hX^Cj0001eV7u#0001eZW:7000Ve|DLx000Ve~y{6000VfOe_$000Vh?1%F000WcLs{?0018dSeCs0019a{~u?00NS>=pZy00NS>>c@w00NTB&quk00Nx<$Le200Nx<&:bD00Ny9vm|?00Oa*=Vjq00Oa;ef6~00l$MuxTr0H:T=~!j50H;6n<&A%0IW~wcDbB0IXFE?TxJ0IXzXXF5i".toUTF8

/-- Expand nine-bit dictionary indices and literal escapes before checking a layer. -/
def widthMask (s : String) : Nat := Id.run do
  let b := s.toUTF8
  let mut z := widthRead b 0 b.size
  let mut result := 0
  for j in [:b.size] do
    if z == 1 then break
    let k := z &&& 511
    z := z >>> 9
    let word := if k == 511 then z &&& ((1 <<< 54) - 1) else widthRead widthBook (9*k) 9
    if k == 511 then z := z >>> 54
    result := result ||| (word <<< (54*j))
  return result

end Alias29.PairLite.Tape.P1.MaskColumns
