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
  | 0 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa801054950eeef)
  | 1 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0004649fc5afd)
  | 2 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0009a97803b6d)
  | 3 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0012a627bce5d)
  | 4 => (eval% ShrinkFieldTags2752.read 49 67 0x15555555555555555555555555555554000f355670c98004cf8d5f957000b4b4ad1f6e0017baeb269bd)
  | 5 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000956edda37c00206dfb32d18006b3e40fa77000e6dfa6a076001d0f99e279d)
  | 6 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaa800371675c777000af58c22356001b081e7b5bc0047664afc1dc002464435117d)
  | 7 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaaa000f39f8a94fc0037f60604f380089a8bef4470012aebd0085e002cb1e8a8ddd5)
  | 8 => (eval% ShrinkFieldTags2752.read 49 67 0x555555555555555555555555555550008f7ce5f60e0020012e8c80c0055fef008bf800bc021da043001824e3e219e00379e366c04d5)
  | 9 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaaa002385e39fcec0062d7477757800ea737f9f5b002027045e266aa00489aec6044d)
  | 10 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaaa8006a5c4f780f001e1b0d160be0046fad75015c0098dd8e1a198013f0ab8f7b7555)
  | 11 => (eval% ShrinkFieldTags2752.read 49 67 0x55555555555555555555555555540042e0b30481800e6fc785acf002be672af4fe005dcb76b912c00c0477ec20bc006370ac2d54d55)
  | 12 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaa800ccbff3187f0027cda0c47ae00615e7bf230c00f089be286faaaa008494e58be4d)
  | 13 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaaaa0036d2bb8d3cc00cc2fce6af1801eef1bebe9f0042c431910d600979d40c837d5555)
  | 14 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555555555555555555500229d7dc70b60077e0187abac014026bff991802ae7754499f0057583f9f2bf00303157391d75555)
  | 15 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaaaaaaaaaaaaaaaa8018162a6b2e3004eedda740ae00c5c0e432dac01c2a06cf69b8038cb25644eb0072847a5393f400f71dd24d44d555)
  | 16 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaa801fc2128743f0068e37d5340600fd678e85ebc02241935f55fc012293c24b14d55555)
  | 17 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaaa009c70809e78c022495436cb380541df116efb00b175f8b9436016788ece6ecd555555)
  | 18 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaaaaaaaaaaaaaaa009d79ac31ebc027345f8d3878069845b144ff00e7bbf22ce0e807505a27442b500f1267459ed755007d1871967df55)
  | 19 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaaa009dafa98140c0275db71473b8075ad68fd39f011cd1909af5f0095dca1c9bc35555555)
  | 20 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaaa80f0d692e9c8301e31201322ce03c856a73e85c0791df48645f80f246499881755555555)
  | 21 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaaaaaaaaaaaaa80013d18ee73b01e3fd9580fbe03ca3b6faee6c07978a99779380f2f78fdf22f01e5fb991ea77403cd9a0592a0d555555)
  | 22 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaa8001a9c8957cf000588d32d96e03cd58f61639c079d528a2e97c03cf9f5a7ab9d55555555)
  | 23 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaaa0009f0b56581c001f5f5b46338004b2e7cf73b01e9d6479f48603d3ff8f44eed555555555)
  | 24 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaaa80027fd27f5030009a62866fa60017fa235c38c00333b7ecccfaaaaaaaaaa03e02671c2e2d)
  | 25 => (eval% ShrinkFieldTags2752.read 49 67 0x555555555555555555554001a2633d1c580058888f52c3000f05354949e0020f14eaeecc00428d10816f80f851a2102df5555555555)
  | 26 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaaa8005ae812fa130010b95e4ba0e0027766e9490c0058118e8bc1800b2b15228af55555555555)
  | 27 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaaaaaaaaaa8004d58e296d300146b1eb097e00318b7401c9c00699ea735c1800deba6146838007028cbb557c03f81465daabd555555555)
  | 28 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555555555555000d92df1295e002b9d23471dc007b7d2b85b380109ba17d10b00217985e071e0045ccf43112d55555555555)
  | 29 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaaaa002356e13c36c007807ac2c198011e389b9213002a4c49cc4a60055b52da595d555555555555)
  | 30 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaaaaaaaaa002417a3afcec008ce3c6689b8017152e9149b00314be73ea66801b4468adb7750037d7e93e22ed5010bebf49f11755555555)
  | 31 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555555555540052ec7bfa1d8012f934111f30035f940bfb66007dc6fa8766c01004697ba51802280692b9135555555555555)
  | 32 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555555555500509360c480600b2b767d77ac01782baf8bcf8030a9188b9d78018824a5bbdfd0032f84572113555555555555)
  | 33 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaaaa001e11713ca6c017a9000bf738032eeac4dd9f00685b0f8edb600d4a021126fd55555555555555)
  | 34 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555555555001466ed0a59600438412e3e7c01bc4f1ed20f8039bba1d40fb0073e77c2f99600eba3b3ac92d55555555555555)
  | 35 => (eval% ShrinkFieldTags2752.read 49 67 0x1555555555555555001decf0ed4d6005f4a31ff52c00e46e34b73d804120029b15b0083b2b8aadbeaa8044974f5748f55409a4ba7aba47ad550134974f5748f55555)
  | 36 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaaa800fea78338e3003b679c53c1600933b37c1a9c013955cb4acb804a56d9dcff35555555555555555)
  | 37 => (eval% ShrinkFieldTags2752.read 49 67 0x555555555555554009706ef7fb3802182ca8eaa7005a9034445f600c76bb083b7c0192992642ef80557f453c03b5555555555555555)
  | 38 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555555500401e372a9ee00bf19905d8ec01d21e633b79804161d1f54f380216677173f9d0065f90ea2253555555555555555)
  | 39 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaaaa007870a0660ac01e19903da518048a827bbe9b009e184191b96014e014280eed55555555555555555)
  | 40 => (eval% ShrinkFieldTags2752.read 49 67 0x55555555555550051f234553be010ae0adab0cc02ddcaaa22e98062056dcda2f00c8cfb71820601a368312e1dd55555555555555555)
  | 41 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaaa8035c1102c83300b60b91b264601b4e5d0594ac03f3bb6a3c9da0203afbf4bf7d4042a018e0b7bd5402a1b148d455d5555555555555)
  | 42 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaaa8036e24404d2700d6bc0fa8b2e023184def910c04b535e3f8cd80a311d2b5edf5555555555555555555)
  | 43 => (eval% ShrinkFieldTags2752.read 49 67 0x55555555555401db52f9046f8070b8034ab6701458fdd071e602f9af336ac3c061ad1616c85c033f15099194d555555555555555555)
  | 44 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaaaaa0422d4ff3a3cc08ddf9b018098127890c6292f025f08eea5ea604c03307dcd4c0989b3437ba7d013a1d7ea6497555555555555555555)
  | 45 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaaa009160af333fc095533b2157f8139819fee95b028035cf469b60513761574fad55555555555555555555)
  | 46 => (eval% ShrinkFieldTags2752.read 49 67 0x5555555555005d712aaec3e013d7e5e21bbc0a850f9fbb658158b63ced12302b575d8f2c37015f767cd661b55555555555555555555)
  | 47 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaaa0113d701a8e1c036c313015c180852e8c5f43b02f9b58f1d9c6aaaaaaaaaaaaaaaaaaaaa0a6ea45fd118d)
  | 48 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaa804953801737b011390d35da2602a89815e876c05b91bb57fefc06a1c383347fd555555555555555555555)
  | 49 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaaa0163a463578bc04e9501d86cb80d579b630b7b01d3cfa4cfbee03b940ae7e09d5555555555555555555555)
  | 50 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaaaa02d933bba5d4c07d0b59f2dbf8125a0a8eee1b02862adc4445e0513db71010bc0a36c252f317d0236d84a5e62f555555555555555555555)
  | 51 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaaa02018686888cc096724baf539816152462762302f580489bd3f018d15bace96355555555555555555555555)
  | 52 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaaa80c17125bb9530260514ceb3a60714c3474e84c0edfa027ad5d81e213567ee9f555555555555555555555555)
  | 53 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaaa80bd53fb69c9f02e75849b4d0e073b81a71e70c12558332e78fa09479d082684d412fe0d41c537d540d3f06a0e29bd5555555555555555555)
  | 54 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaa80f63f6c5ba730343e7382134608fd405b3f1dc13ce3753e51fc0b82ea2e3440d555555555555555555555555)
  | 55 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaaaa075ffbcd403ac14c6d1e9dc558302ab746d5d706b2ba15554fe0d91f11bdfb2d5555555555555555555555555)
  | 56 => (eval% ShrinkFieldTags2752.read 49 67 0xaaaaa055298cc5188c18b0331b8ced83b1b4d956d2707d2daf297da61088b9d02fb4c21467391ef31d048554173de63555555555555555555555555)
  | 57 => (eval% ShrinkFieldTags2752.read 49 67 0x555540e221e4879e182f74347ce163090e5b5ad719e1390658ac57bc27738a586b358526bc7eec66b55555555555555555555555555)
  | 58 => (eval% ShrinkFieldTags2752.read 49 67 0x2aaa82c21bd44650308849f5a46606146677e22650c3233d5a0b911865d5fde29bc3555555555555555555555555555)
  | 59 => (eval% ShrinkFieldTags2752.read 49 67 0xaaa82b47a1d0c0030a897d86e000619dd6d044c00c37497dc71c01aaaa21c466e1c200d5512c23370e1006b554258466e1c200d5555555555555555)
  | 60 => (eval% ShrinkFieldTags2752.read 49 67 0x555076786b000006186be89c6000c41d5e483800188e4edf8fe00311edd8bad6006279bb175ac00d555555555555555555555555555)
  | 61 => (eval% ShrinkFieldTags2752.read 49 67 0x2aa13317c300000c4121b470000189f670deb000316d4a9eb700062e6feecee000d5555555555555555555555555555)
  | 62 => (eval% ShrinkFieldTags2752.read 49 67 0xaa177281400000c52698b4000018d12bb34000031c25f988000063c0bf3100000e1e44ca00000074404994000000d55555555555555555555555555)
  | 63 => (eval% ShrinkFieldTags2752.read 49 67 0x544300800000018d3d8800000032130900000006486c00000000c920d600000019331ac000000355555555555555555555555555555)
  | 64 => (eval% ShrinkFieldTags2752.read 49 67 0xa294000000000c90ab0000000195702000000032e905000000065ef0b0000000d4c56160000001b546670b0000000d5555555555555555555555555)
  | 65 => (eval% ShrinkFieldTags2752.read 49 67 0x2294000000000ca500000000019bcab000000033b457000000067a4ae0000000d555555555555555555555555555555)
  | 66 => (eval% ShrinkFieldTags2752.read 49 67 0x14a0000000006528000000000cf78000000001a5800000000034ce00000000069d8000000000d555555555555555555555555555555)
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
