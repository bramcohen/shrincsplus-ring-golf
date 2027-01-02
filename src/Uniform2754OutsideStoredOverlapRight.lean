import ShrinkFieldTags2752
import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.OverlapRight
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

/-- Probe a new 37-site interval every 11 units in [256,1024). -/
def wholeStart (b : ℕ) := 256+b*11
def wholeJump (e : Token) := (reach e-256+10)/11
def WholeHits (b : ℕ) (e : Token) : Prop :=
  lower e < (wholeStart b:ℤ)+37 ∧ b < wholeJump e
instance (b : ℕ) (e : Token) : Decidable (WholeHits b e) := by unfold WholeHits; infer_instance

theorem wholeHits (b : ℕ) (e : Token) {z : ℤ}
    (l : (wholeStart b:ℤ) ≤ z) (u : z < (wholeStart b:ℤ)+37)
    (cv : FrameOf.covers e.1 e.2 10 z) : WholeHits b e := by
  rw [FrameOf.covers,show 10-e.1-1=9-e.1 by omega] at cv
  refine ⟨cv.1.trans_lt u,?_⟩
  have hh := l.trans_lt cv.2
  have hh' : wholeStart b < reach e := by unfold reach; unfold size at hh; exact_mod_cast hh
  unfold wholeStart at hh'
  unfold wholeJump
  omega

private theorem check : ∀ i : Fin 36, Wave.window 28 Wave.cap28 i.val 37 < 37 :=
  by decide +kernel

variable {k : Fin 3} {t n : ℕ} {a : Bucket n} {r : Ticket}

private def byTime (f : FrameOf) (p : Tapes (Fin n)) (t m : ℕ) (z : ℤ) :=
  ∃ i, i < m ∧ i < 45-t ∧ ∃ x v, f.marker p (t+1) i x v ∧ FrameOf.covers i x m z

private theorem extend {f : FrameOf} {p : Tapes (Fin n)} {q : ℕ} (m : ℕ)
    (h : ∀ z, 0 ≤ z → z < size m → byTime f p q m z) :
    ∀ y, 0 ≤ y → y < size (m+1) → byTime f p q (m+1) y := by
  intro y lo hi
  rw [size_succ] at hi
  obtain ⟨i,l,w,x,v,mk,cv⟩ := h (y/2) (by omega) (by omega)
  obtain ⟨b,eq⟩ : ∃ b : Bool, 2*(y/2)+(b.toNat:ℤ) = y := by
    by_cases z : y%2=0
    · exact ⟨false,by simp;omega⟩
    exact ⟨true,by simp;omega⟩
  rw [←eq]
  exact ⟨i,by omega,w,x,v,mk,FrameOf.extendCover l cv b⟩

private theorem probe (d : repair t k n a r) (ht : t<44) (hn : n ≤ 28)
    {b : ℕ} (hb : b<67) :
    ∃ z, (wholeStart b:ℤ) ≤ z ∧ z < (wholeStart b:ℤ)+37 ∧
      byTime (firstFrame k r t) (Event.tapes k a) t 10 z := by
  let f := firstFrame k r t
  let p := Event.tapes k a
  have joined : Contacts.Joined p (45-t) (t+1) f.site :=
    d.1.resolve_right (fun e => d.2 (Or.inr e))
  have miss : ¬Visited p (t+1) f.site := fun e => d.2 (Or.inl e)
  have top : (wholeStart b:ℤ)+37 ≤ size 10 := by change _ ≤ 1024; unfold wholeStart;omega
  by_cases u : 10 ≤ 45-t
  · by_contra bad
    apply Wave.noRun (p:=p) (f:=f) (l:=wholeStart b) (h:=10) (t:=t+1)
      ((Fintype.card_fin n).le.trans hn) Wave.valid28 (by omega) (by omega)
      (by decide : 37 ≤ 2049) (check ⟨46-(t+1+10),by omega⟩)
    intro z zl zu
    rw [show 46-(t+1)=45-t by omega]
    exact (f.frontier p (t+1) joined miss 10 u z (by omega) (zu.trans_le top)).resolve_left
      (by
        rintro ⟨i,ii,more⟩
        exact bad ⟨z,zl,zu,i,ii,ii.trans_le u,more⟩)
  have full (m : ℕ) (le : 45-t ≤ m) :
      ∀ y, 0 ≤ y → y < size m → byTime f p t m y := by
    induction m, le using Nat.le_induction with
    | base =>
      intro y lo hi
      obtain ⟨i,l,e⟩ := f.completeCover p (t+1) joined miss y lo hi
      exact ⟨i,l,l,e⟩
    | succ m _ ih => exact extend m ih
  exact ⟨wholeStart b,le_rfl,by omega,full 10 (by omega) _ (by omega) (by omega)⟩

theorem wholeCover (d : repair t k n a r) (ht : t<44) (hn : n ≤ 28)
    {b : ℕ} (hb : b<67) :
    ∃ e ∈ tokens, WholeHits b e ∧ ∃ h, At k t r e (a h) := by
  obtain ⟨z,l,u,i,ii,ti,x,v,mk,cv⟩ := probe d ht hn hb
  have age := originAge mk
  have nonneg := mk.1
  have lim := mk.2.1
  unfold size at lim
  have eq := Int.toNat_of_nonneg nonneg
  refine ⟨(i,x.toNat),(mem_tokens _).mpr ⟨ii,?_⟩,wholeHits b _ l u ?_,v,by dsimp;omega,age,?_⟩
  · change x.toNat ≤ 2^i
    exact_mod_cast (eq.le.trans lim)
  · simpa only [eq] using cv
  · dsimp only; rw [eq]; exact mk.2.2

def WholeNeeds (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b p : ℕ) :=
  ∀ z, b ≤ z → z < 67 → ∃ e ∈ tokens, WholeHits z e ∧ (p=0 ∨ ¬ WholeHits (p-1) e) ∧
    ∃ h ∈ S, At k t r e (a h)

/-- Keeping the previous probe even after a nontrivial jump is sound
because any surviving witness that also hits that probe would have
beaten the maximizer. -/
theorem wholeGreedy {S : Finset (Fin n)} {b p : ℕ}
    (h : WholeNeeds k t r a S b p) (hb : b < 67) :
    ∃ e ∈ tokens, (WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e)) ∧
      ∃ i ∈ S, At k t r e (a i) ∧ WholeNeeds k t r a (S.erase i) (wholeJump e) (b+1) := by
  let A := tokens.toFinset.filter fun e =>
    (WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e)) ∧ ∃ i ∈ S, At k t r e (a i)
  have ne : A.Nonempty := by
    obtain ⟨e,u,q,w,l⟩ := h b le_rfl hb
    exact ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr u,⟨q,w⟩,l⟩⟩
  obtain ⟨e,he,top⟩ := exists_max_image A wholeJump ne
  obtain ⟨u,g,i,m,q⟩ := mem_filter.mp he
  have old := List.mem_toFinset.mp u
  refine ⟨e,old,g,i,m,q,?_⟩
  intro z l v
  obtain ⟨d,wd,hd,fd,y,my,wy⟩ := h z (g.1.2.le.trans l) v
  have up := hd.2
  have diff : y ≠ i := by
    rintro rfl
    have eq := one old wd q wy
    rw [eq] at l
    exact up.not_ge l
  refine ⟨d,wd,hd,Or.inr ?_,y,mem_erase.mpr ⟨diff,my⟩,wy⟩
  rw [Nat.add_sub_cancel]
  intro earlier
  have v := top d (mem_filter.mpr ⟨List.mem_toFinset.mpr wd,⟨earlier,fd⟩,y,my,wy⟩)
  omega

def wholeCandidates (b p : ℕ) :=
  (tokens.filter fun e => decide (WholeHits b e)).toFinset.filter fun e => p=0 ∨ ¬ WholeHits (p-1) e

theorem wholeMem {e : Token} {b p : ℕ} :
    e ∈ wholeCandidates b p ↔ e ∈ tokens ∧ WholeHits b e ∧ (p=0 ∨ ¬ WholeHits (p-1) e) := by
  simp [wholeCandidates,and_assoc]

def wholePending (k : Fin 3) (t : ℕ) (r : Ticket) (S : Finset (Fin n))
    (L : History n) (b p : ℕ) (a : Bucket n) :=
  realizes k t r L a ∧ WholeNeeds k t r a S b p

variable {W : Bucket n → ℚ}

theorem wholeExpand (nn : ∀ a, 0 ≤ W a)
    (S : Finset (Fin n)) (L : History n) (b p : ℕ) (hb : b < 67) :
    mass W (wholePending k t r S L b p) ≤ ∑ e ∈ wholeCandidates b p, ∑ i ∈ S,
      mass W (wholePending k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1)) := by
  unfold mass
  simp_rw [sum_comm (s:=S) (t:=univ)]
  rw [sum_comm (s:=wholeCandidates b p) (t:=univ)]
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    obtain ⟨e,u,g,i,m,x,y⟩ := wholeGreedy h.2 hb
    have hx : wholePending k t r (S.erase i) ((e,i)::L) (wholeJump e) (b+1) a := by
      refine ⟨?_,y⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|l
      · exact x
      exact h.1 z l
    apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg
      (fun _ _ => ite_nonneg (nn a) le_rfl)) (wholeMem.mpr ⟨u,g⟩))
    apply le_trans _ (single_le_sum (fun _ _ => ite_nonneg (nn a) le_rfl) m)
    rw [if_pos hx]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ite_nonneg (nn a) le_rfl))

set_option maxHeartbeats 3500000
set_option maxRecDepth 25000

set_option maxHeartbeats 100000000
def wholeRow : ℕ → ℕ
  | 0 => (eval% ShrinkFieldTags2752.readB90 49 67 "$)%8pu8y`r+4+e[J$;}v8&7NhLc*>")
  | 1 => (eval% ShrinkFieldTags2752.readB90 49 67 "$)%8pu8y`r+4+e[J$;}v7N=rr2&~W")
  | 2 => (eval% ShrinkFieldTags2752.readB90 49 67 "$)%8pu8y`r+4+e[J$;}v7N>Yd%)v4")
  | 3 => (eval% ShrinkFieldTags2752.readB90 49 67 "$)%8pu8y`r+4+e[J$;}v7N?p?:pRM")
  | 4 => (eval% ShrinkFieldTags2752.readB90 49 67 "=g:4cM3J1<<w9oYq=p_d2rhR(%(UMvLSVS/8t8MnNe^XeDf9QQZ")
  | 5 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]:;aj`=|+Z}d5Q7&{>R_o0pdl~a_k8EkF?_koTw{8UJ{")
  | 6 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]:;aSrWcIdyrK(qD>O@juyJPQr%k:S_'V}__3=Zg]=#@")
  | 7 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]:;`Ubmt^hS5{p^/#w`@OX4MxkX3heamUCiJ|~=AxH$l")
  | 8 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}{zD9i~mvh#ss3<}p@b(XMz|Ox;A8~{n2Ic/(bdWoPeHalNK#:h*|V^)F")
  | 9 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]:;K{}jD&x(0[gb*i~@OKFqN]xJrz;B|6=NeqyRz6}mE")
  | 10 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]::g>`pr@$9nJ1bbnsqV$u+*CSDAUXzN}=$PBM_0Y1<o")
  | 11 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}{zD9i~mFcwUm1c*9hpBUc;pcoV411?c=A;1R5o&3{{Jc0Zid>zvwc_Zj")
  | 12 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]:*`WmJWx`:~OIn.SR*T;G_IrrJmVyWstKaST{fxaH<s")
  | 13 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3]9X]4*9X9a<^ViOhh'6nfN>a&Gx[ieIT6'?h@knIQ$i'")
  | 14 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}{zD9i~JX:ZGg>/kG)VH)oylcq=fs$F+j9H4%K<HgU5dcx2H>>cR}[~N*")
  | 15 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv@uo4gP05m5~Q9fI2}Q~2?TMLCV6ADS*EM)|^xVf:)zs}U=qWi`rA.4%yFNuv=Y<2ZBi")
  | 16 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3[i1a29AT&;e^<x+gia:[?SCPDmLG*8}jb%@A2gU5E`]]")
  | 17 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3Z?x#/^DfV*By/hzc/Cn^z+1GoLdjXwgkl'dkj~Q9?nIH")
  | 18 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv@uo4gP05_A$HN6Ea6i3G(*;9zV~+Yw{<]6vg8^jNSEWr%og*Q)='vWZ1+1z~]qRaeja")
  | 19 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM3=;~{Y4[>vU4F@x0/L=*3XSSJkb3H]$2Bp.w;}E#d}Vl<")
  | 20 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjM2;[D$m|*hxY+S}$#X9':ArQr6cQ$y.TK0T?l143/Apt;<")
  | 21 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv@uo4gP0)^(@'EwG|PPkz?R6SeTz'@ZcgQB;3_r>F}l;zYau(g7ax=?b1V+MxkPd<cD]")
  | 22 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjLw<[d0+#wW$7XVdhl_Wu5(UhY^(^1`8RAy@W.D;cvFKDTy")
  | 23 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjL37CBLBI7G+Q5~_bS6Z~+dIy>}xsnh1m5*9u}Sb>?^MT6H")
  | 24 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUjI1{c;RJ6Y`u6Q=v)(&Kna'i{17^}%~W<`I:6Pu48{#C{x8")
  | 25 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}{zAy6(?'Z)&IIFT>{0x=c(6~O~G#*N(;A6{)u39<`Y<Es}Hw)oku%;>/")
  | 26 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aUiftiqgp|kmEukum==cn]|'Su.f2jzB#fYox>CsIK?2KCu~S")
  | 27 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv@uo4gJs4}kLHb^d7r#Mu5rYU4|CI{6S|*FEO|C~:(7?Oo&o:f9j:vJd{S?_Lgd@U2On")
  | 28 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}{xd4DFuBz)5=eGog4*q6}@/&]WSpBt4v~j@:1pU}ik|/w7wd6S#R`A_H")
  | 29 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6aU;:OLBSoL+Bfnzc)wr'=s>jBM6=|^pb]X7d*^7rT(]]ILa>V")
  | 30 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv@uo4cde+E?.4?XY*5VAua62s@]fKpwZZ{<tK$SX=iUa*F=|uc6q?A'3vn1pgn=Dus=H")
  | 31 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}zi^K'3YQiUVZgxD8m6}1|c`m7%%rH>Dip&K~1MmI/Q$PzB~9M>xz2OBO")
  | 32 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}w7_7XYNX:$}%DauZ_ky:w5oMor|&rU0<yVJy?ME0f=G_BSiDq4YhZXOJ")
  | 33 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF6`'p=(O/Z>Dt4@~%4MW4EZJLu)YDG@]_./7:Jp(*ATUQI)8T?I")
  | 34 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@}.xEY:iqR4{AlR)>.H}cU)k>Z[;UuRIS<bH@c|a_rFH4SDC$LoJN5:>Kg")
  | 35 => (eval% ShrinkFieldTags2752.readB90 49 67 "wx}x5r(wXc%nxS4Q$je3.lG|`N'<}6OE#QXIifd;mpPuz%pC|'`2P$?mCDX%8S792{M9bcO~&`'N<_u2n")
  | 36 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UF5Z%QRFV@{mC<KZQwcFBun(^Db_q`'D)z:D|}[}]v6JyJ;XdStA")
  | 37 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc@FCG`?Y*0_C*)f4?xKaXC2_2nEaU>Hpl+)r9R.upQPVPC%B$]s{^GaQ5)2")
  | 38 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpc>Tg8b2E$Af&{@Vok5TMizc2O`qlVda9]wan`G1*tNq*~]Vrmmw8w0pXpVM")
  | 39 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+UEK)9]GSI+$n7jrRG|xoF7'j=zy)KS?lMA9+/:b1a08B%8&/^rpT")
  | 40 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$Jpbsl+blKr`:NUz3s:|ZNS>ABfIh.6dIaS3[`Tk?FC.@xO~SMjEN%@}unZn[]")
  | 41 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv@_JoMNp)GJh7qUy~nSaTKBpS6$Q:G=TSIinOJ.ti`/{Tq$6.o~mqS2.XnMw)|'V)7Y$")
  | 42 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+Tn}A#.Fw_uqRU8}8%Og^]c'FiHam:v@z0<$96gAOyNZ$DY@b3vfF")
  | 43 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$JpF4GpFQe#qEY*l]#TgzN~p0?bc7FO}m^Jz@p'mMpnQC|L&W5x|}>B@i1zT>b")
  | 44 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{lv1.8j2'{JHv%)[yq'}+rwSWKLh|gu]Vs9zp~^iZNU]aWmt9dB{Ea>*nv_aYy1)|C*TnC")
  | 45 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1+1wvh@a>^.<Td?P8to`_]Ot:I$X#MH0uQ6+[[L^(fm+l?e?2qOA_'")
  | 46 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$JF$J[K2NYIh|GPUGA2vrCy`ZMlW2p0nJn>ymp?x+Pw}Y+|ol6p.I&L=SQTr?Dn/D")
  | 47 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M1%5olEs=+#k0^|c:|+VT=PjeY+j%;ZE<UoQ;]*?JXuYd/)aCo3~LK}")
  | 48 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M0n1.Vi|1dIT5<4o^5BOKd}zXpeX}l2_z8[oJSNcmGrSP&8jJ^0.s4M")
  | 49 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&M/{(?}eS97F;_ivpMGw;|'Xz{@Afx@K<g<6M+>V}]xwlsI4}zSe~1DM")
  | 50 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@{daqSuKfGzHS@skYZaV>Eg[h;[1H$<IOTs;:]QZQ<]ZE`VSwq8xS=^Hb'4{YvAqv));g[7")
  | 51 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&Lxwei{7(BG8<QLpz61NF+AXM05C;|'Utlyq>:3niWBtS1%.'V~fRR#D")
  | 52 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&LAo:D%)MbX@ZiR9M20[>dWKw*#/g`Rso7sw[^wn&]G9&CIz`oqG*>NF")
  | 53 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky@utT:*$pYwU~[_;:p::F~z=k^vIs.9z70Ip#&M8<+<;~2C_8<DcrX$kCzS`EV^F3UQD`UX@")
  | 54 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl&@7J7W@Nc9B;>]MSbb.n)'^+SD#Fxc@(3|ngNYtncn~r3.edS>a+O>4:")
  | 55 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tl%tRdu+6_kNyHdIL/6qob0vj}XX=MK[2^lM^T9XDLWS%}ha+N'i:2sp%>")
  | 56 => (eval% ShrinkFieldTags2752.readB90 49 67 ")Ky<j]'xg@)t[WIQ::pd.&}>Pdaw;<<jajrVqVFyrp^A2}j%4nkNpJ@P6{Y&RwtH?bfTf|sjSP")
  | 57 => (eval% ShrinkFieldTags2752.readB90 49 67 "R$I(|@;*UEWJ9~/>_[ZZ5N&540Hg$tgcTSNvVD]~RK{rqY&N;NZ'+(zuK>?L9Zg3;f")
  | 58 => (eval% ShrinkFieldTags2752.readB90 49 67 "&Tk^rtYg>E<iIJjURg}8R9@T9WFR}/[Bs`~PGDxo0]YNV3d(87?B]eW5(Sl")
  | 59 => (eval% ShrinkFieldTags2752.readB90 49 67 ")KvHTNh~iG%9;/0'I7LGhwV:qpDR?4`%NoTs6qYibfUGDQlDPN2_%[Yh|k&Y@piX>RZ43wr+o/")
  | 60 => (eval% ShrinkFieldTags2752.readB90 49 67 "R#SsSj#.wnsI<?|P_KHsIy.CUCOUu.;GPjX+`Pu{@)73YGK{e8D/+wB$LzPZT?|WM)")
  | 61 => (eval% ShrinkFieldTags2752.readB90 49 67 "&TRi@&0s:&r7O;{.((#t%_x6ET|.ISSU(U9{3cSafWl/^g)?z/]8OaDh0?B")
  | 62 => (eval% ShrinkFieldTags2752.readB90 49 67 ")J#Q%@MUaHSdZ/BxpSkL}^*Icra.+$K$'VU;Nx$P<Mix_?ONubQIV9'$7&)u}}geff[H&6v)>_")
  | 63 => (eval% ShrinkFieldTags2752.readB90 49 67 "QM.Y.`w+czu<Vl{c3.n7i5e%(IQ6gs*TaU9S&Y4.PT#f^h:eNg?r]jqiRj@hmNlka~")
  | 64 => (eval% ShrinkFieldTags2752.readB90 49 67 ")0k_266kj:D+&z7N'CUkYo>|hY_cuy8X8<6gZ3nDv%T(iAef^NJW5R1n@dlosrE|^gjZYi[6qQ")
  | 65 => (eval% ShrinkFieldTags2752.readB90 49 67 "%s.uMPaCjs.G9g*#4/ZFY:?[^l22QSbh2:X&L(R)o]hUhe.Vk|[|SO/Y8h1")
  | 66 => (eval% ShrinkFieldTags2752.readB90 49 67 "/tD$y[0.O)pEgTyV*g'_NBVtY;Q<3EEI}_jY9ZTL2tAH<+QOt(4b$J?9&J2PpFNxy^")
  | _ => 0

def wholeFee (b p : ℕ) : ℕ :=
  if b < 67 then (wholeRow b >>> (49*p)) % 562949953421312 else scale

def wholeEligible (p : ℕ) (e : Token) := p=0 ∨ ¬WholeHits (p-1) e
instance (p : ℕ) (e : Token) : Decidable (wholeEligible p e) := by unfold wholeEligible; infer_instance

def wholeDue (b p : ℕ) (e : Token) : ℕ :=
  if wholeEligible p e then wholeFee (wholeJump e) (b+1) else 0

def wholeRelevant (b : ℕ) := tokens.filter fun e => decide (WholeHits b e)

def wholeStep (b p : ℕ) : Prop :=
  wholeFee b p = scale ∨
    30 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2048 * wholeFee b p
instance (b p : ℕ) : Decidable (wholeStep b p) := by unfold wholeStep; infer_instance

theorem wholeTable : ∀ b : Fin 67, ∀ p : Fin 67, wholeStep b.val p.val := by decide +kernel
theorem wholeInitial : 1000 * wholeFee 0 0 ≤ scale := by decide +kernel
set_option maxHeartbeats 3500000
set_option maxRecDepth 25000
theorem wholePay (b p : ℕ) (hb : b < 67) (hp : p ≤ b)
    (progress : wholeFee b p ≠ scale) :
    (∑ e ∈ wholeCandidates b p,(wholeFee (wholeJump e) (b+1):ℚ)) * (30/2048) ≤ wholeFee b p := by
  have z := (wholeTable ⟨b,hb⟩ ⟨p,by omega⟩).resolve_left progress
  change 30 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2048 * wholeFee b p at z
  have h := (Nat.mul_le_mul_left 30 (sumList (wholeRelevant b) (wholeDue b p))).trans z
  unfold wholeDue wholeEligible at h
  rw [←sum_filter] at h
  rw [←mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℚ)<2048),mul_comm _ 30,mul_comm _ 2048]
  unfold wholeCandidates
  unfold wholeRelevant at h
  exact_mod_cast h

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Require rates only in the tested segment. -/
structure WholeBudget (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℚ) where
  C : History n → ℚ
  base : ∀ {S L}, Available S L → mass W (realizes k t r L) ≤ C L
  row : ∀ {S L}, Available S L → ∀ e ∈ tokens, 256 < reach e →
    (∑ i ∈ S,C ((e,i)::L)) ≤ Q/2048 * C L

theorem wholeContinue (nn : ∀ a, 0 ≤ W a) {Q : ℚ} (P : WholeBudget k t r W Q) (hq : Q ≤ 30)
    (b p : ℕ) {S : Finset (Fin n)} {L : History n} (ok : Available S L) (hp : p ≤ b) :
    (scale:ℚ) * mass W (wholePending k t r S L b p) ≤ (wholeFee b p:ℚ) * P.C L := by
  suffices ∀ m, 67 ≤ b+m → (scale:ℚ) * mass W (wholePending k t r S L b p) ≤
      (wholeFee b p:ℚ) * P.C L from this 67 (by omega)
  have close (S : Finset (Fin n)) (L : History n) (ok : Available S L) (b p : ℕ)
      (done : wholeFee b p = scale) :
      (scale:ℚ) * mass W (wholePending k t r S L b p) ≤ (wholeFee b p:ℚ) * P.C L := by
    rw [done]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans _ (P.base ok)
    unfold mass
    apply sum_le_sum
    intro a _
    split
    · rename_i e
      rw [if_pos e.1]
    exact ite_nonneg (nn a) le_rfl
  intro m
  induction m generalizing b p S L with
  | zero =>
    intro h
    exact close S L ok b p (if_neg (by omega))
  | succ m ih =>
    intro h
    by_cases done : wholeFee b p = scale
    · exact close S L ok b p done
    have hb : b < 67 := by
      by_contra e
      exact done (if_neg e)
    have pos : 0 ≤ P.C L := le_trans (sum_nonneg
      (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base ok)
    apply le_trans (mul_le_mul_of_nonneg_left (wholeExpand nn S L b p hb) (Nat.cast_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_right (wholePay b p hb hp done) pos)
    rw [mul_sum,mul_assoc,sum_mul]
    apply sum_le_sum
    intro e he
    obtain ⟨u,⟨lo,gt⟩,_⟩ := wholeMem.mp he
    apply le_trans _ (mul_le_mul_of_nonneg_left ((P.row ok e u (by unfold wholeStart at lo; unfold wholeJump at gt; omega)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq (by norm_num)) pos)) (Nat.cast_nonneg _))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    exact ih (wholeJump e) (b+1) (.add ok hi u) (by omega) (by omega)

theorem wholeConditional (nn : ∀ a, 0 ≤ W a) {Q : ℚ} (P : WholeBudget k t r W Q) (hq : Q ≤ 30)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/1000 * P.C [] := by
  have x := wholeContinue nn P hq 0 0 .start le_rfl
  have pos : 0 ≤ P.C [] := le_trans (sum_nonneg
    (fun a _ => ite_nonneg (nn a) le_rfl)) (P.base .start)
  have z : (wholeFee 0 0:ℚ) ≤ (scale:ℚ)*(1/1000) := by decide +kernel
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ)<scale)
  rw [←mul_assoc]
  refine le_trans ?_ (x.trans (mul_le_mul_of_nonneg_right z pos))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i h
    have v : WholeNeeds k t r a univ 0 0 := by
      intro z _ u
      obtain ⟨e,mem,hit,i,a⟩ := wholeCover h ht hn u
      exact ⟨e,mem,hit,Or.inl rfl,i,mem_univ _,a⟩
    have hx : wholePending k t r univ [] 0 0 a := ⟨by simp [realizes],v⟩
    rw [if_pos hx]
  exact ite_nonneg (nn a) le_rfl


def WholeRates (k : Fin 3) (t : ℕ) (r : Ticket) (W : Bucket n → ℚ) (Q : ℚ) :=
  ∀ e ∈ tokens, 256 < reach e → ∃ p : Fin n → ℚ, (∀ i,0 ≤ p i) ∧ (∑ i,p i) ≤ Q/2048 ∧
    ∀ i, Local k t r W i e (p i)

theorem wholeRepair {Q : ℚ} (nn : ∀ a, 0 ≤ W a)
    (rate : WholeRates k t r W Q) (hq : Q ≤ 30)
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ 1/1000 * ∑ a,W a := by
  let P : WholeBudget k t r W Q :=
    { C := fun L => mass W (realizes k t r L)
      base := fun _ => le_rfl
      row := by
        intro S L ok e he clean
        obtain ⟨p,pos,cost,pr⟩ := rate e he clean
        refine le_trans (sum_le_sum fun i hi => localized ok hi (pr i)) ?_
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => pos i)).trans cost)
          (sum_nonneg fun a _ => ite_nonneg (nn a) le_rfl) }
  have init : P.C [] = ∑ a,W a := by simp [P,mass,realizes]
  rw [←init]
  exact wholeConditional nn P hq ht hn

#print axioms wholeHits
#print axioms check
#print axioms extend
#print axioms probe
#print axioms wholeCover
#print axioms wholeGreedy
#print axioms wholeMem
#print axioms wholeExpand
#print axioms wholeTable
#print axioms wholeInitial
#print axioms wholePay
#print axioms wholeContinue
#print axioms wholeConditional
#print axioms wholeRepair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.OverlapRight
