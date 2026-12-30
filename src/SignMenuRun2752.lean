import Images2752
import SignInitialData
import SignMenuMiss2752
import SignMenuCachedRoot
import MenuChainRun2752
import SignMenuCode2752

/-! Entry, both side lookups, the root HASH and the return from the
2,752-byte signer's owner menu. All calls use the same answer function.
The charge uses the two half flags in the initial state. -/
namespace Alias29.U2752.Signer.Scan.Stores.Menu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Cached (Args Valid Ports ptr)
open MenuMiss (Path PathOn)
set_option autoImplicit false
variable {im : Image} [MenuCode im]
set_option maxRecDepth 8500
set_option maxHeartbeats 900000

variable {s t u : MachineState} {g : Args} {i : Nat} {q : Hash}

structure Bounds (g : Args) (s : MachineState) : Prop where
  half_index : ∀ i < 2, (s.getByte (g.table i)).toNat < 25
  nonce : ∀ k < 25, ∀ j < 2, MenuMiss.nonce s k j < 5
  degree : ∀ j < 2, MenuMiss.degree s j ≤ 7

def halfPrice (g : Args) (s : MachineState) (i : Nat) :=
  if s.getMem (ptr g s i + 56) = 0 then 24 else 0

def price (g : Args) (s : MachineState) := halfPrice g s 0 + halfPrice g s 1 + 1

private def Stable (s t : MachineState) :=
  ∀ z : Word, z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat → t.getMem z = s.getMem z

private theorem Stable.key (f : Stable s t) (v : Valid g) (hi : i < 2) :
    t.getByte (g.table i) = s.getByte (g.table i) := by
  rw [MachineState.getByte,f]
  · rfl
  right
  rw [alignToDword_toNat,v.table_nat hi]
  omega

private theorem Stable.ptr (f : Stable s t) (v : Valid g) (hi : i < 2) :
    Cached.ptr g t i = Cached.ptr g s i := by rw [Cached.ptr,Cached.ptr,f.key v hi]

private theorem Stable.bounds (f : Stable s t) (v : Valid g) (b : Bounds g s) : Bounds g t := by
  constructor
  · intro j hj
    rw [f.key v hj]
    exact b.half_index j hj
  · intro k hk j hj
    have high : 0x800000 ≤ (alignToDword (MenuMiss.table k + MenuMiss.w j)).toNat := by
      rw [MenuMiss.table,MenuMiss.add,alignToDword_toNat,MenuMiss.w,bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [MenuMiss.nonce,MachineState.getByte,f _ (.inr high)]
    exact b.nonce k hk j hj
  · intro j hj
    rw [MenuMiss.degree,f _ (.inl (by decide))]
    exact b.degree j hj

private theorem link_ne (v : Valid g) (z : Word)
    (out : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat) : z ≠ g.dest+16 := by
  rintro rfl
  rw [v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at out
  have lo := v.lo
  have hi := v.hi
  omega

private theorem safe (v : Valid g) (z : Word)
    (out : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat) : MenuMiss.Safe g.owner.toNat z := by
  have := v.owner
  unfold MenuMiss.Safe MenuMiss.menu
  omega

private theorem write_stable (v : Valid g) (hi : i < 2) (w : Cached.Write g i s t) : Stable s t :=
  fun z hz => w.other v hi z (link_ne v z hz)

private theorem asWord (x : Word) : x = MenuMiss.w x.toNat := by
  rw [MenuMiss.w,BitVec.ofNat_toNat,BitVec.setWidth_eq]

private theorem ownerBase (g : Args) : g.base = MenuMiss.w (MenuMiss.menu g.owner.toNat) := by
  have e := asWord g.owner
  change (g.owner <<< (13:Nat)) + MenuMiss.w 0x80000 = _
  conv_lhs => rw [e,MenuMiss.shl,MenuMiss.add]
  rw [MenuMiss.menu,show g.owner.toNat*2^13+0x80000 = 0x80000+8192*g.owner.toNat by omega]

private theorem selected (v : Valid g) (hi : i < 2) (s : MachineState) :
    ptr g s i = MenuMiss.half g.owner.toNat i (s.getByte (g.table i)).toNat := by
  have := v.owner
  apply BitVec.eq_of_toNat_eq
  rw [Cached.ptr,v.half_nat hi,MenuMiss.half,MenuMiss.w,MenuMiss.menu,
    bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem returned {k : Nat} (c : Cached.Side g i s)
    (out : MenuMiss.Filled g.owner.toNat i k s t) :
    Cached.Side g i t ∧ Cached.WalkRegs s t :=
  ⟨⟨⟨⟨(out.regs _ (by decide)).trans c.state,(out.regs _ (by decide)).trans c.mode,
    (out.regs _ (by decide)).trans c.src,(out.regs _ (by decide)).trans c.len,
    (out.regs _ (by decide)).trans c.dst⟩,(out.regs _ (by decide)).trans c.radix,
    (out.regs _ (by decide)).trans c.owner,(out.regs _ (by decide)).trans c.base,
    (out.regs _ (by decide)).trans c.dest⟩,(out.regs _ (by decide)).trans c.side,
    (out.regs _ (by decide)).trans c.table⟩,⟨out.regs _ (by decide),out.regs _ (by decide)⟩⟩

private theorem miss (q : Hash) (pc : t.pc = 0x6e30) (v : Valid g)
    (b : Bounds g s) (hi : i < 2) (c : Cached.Side g i t) (w : Cached.Write g i s t)
    (x : t.getReg .x31 = ptr g s i) (y : t.getReg .x8 = (s.getByte (g.table i)).zeroExtend 64) :
    ∃ u, PathOn im q t u 24 ∧ u.pc = 0x6f50 ∧ Cached.Side g i u ∧
      MenuMiss.FrameAt g.owner.toNat i t u ∧ Cached.WalkRegs t u := by
  let k := (s.getByte (g.table i)).toNat
  have hk : k < 25 := b.half_index i hi
  have r : MenuMiss.Input g.owner.toNat i k t :=
    ⟨v.owner,hi,hk,c.state,c.radix,c.mode,c.owner.trans (asWord _),
      c.src,c.len,c.dst,c.base.trans (ownerBase g),c.side,x.trans (selected v hi s)⟩
  have key : t.getReg .x8 = MenuMiss.w k := y.trans (MenuMiss.byte _)
  have bt := (write_stable v hi w).bounds v b
  have chains : MenuMiss.Chains im q := fun h => MenuChain.piece q h
  obtain ⟨u,n,choice,⟨o,path⟩,done⟩ :=
    MenuMiss.fill chains r pc key (bt.nonce k hk) bt.degree
  obtain ⟨side,reg⟩ := returned c done
  exact ⟨u,⟨o,path.weaken (by omega) le_rfl⟩,done.pc,side,done.precise,reg⟩

private structure Advanced (g : Args) (i : Nat) (s t : MachineState) : Prop where
  pc : t.pc = if i = 0 then 0x6e00 else 0x6f60
  side : Cached.Side g (i+1) t
  mem : ∃ a, Cached.Write g i s a ∧ MenuMiss.FrameAt g.owner.toNat i a t
  walk : Cached.WalkRegs s t

private theorem advance (q : Hash) (pc : s.pc = 0x6e00) (v : Valid g)
    (b : Bounds g s) (hi : i < 2) (c : Cached.Side g i s) :
    ∃ t, PathOn im q s t (halfPrice g s i) ∧ Advanced g i s t := by
  obtain ⟨a,ea,pa,ca,w,x,y,xa⟩ := Cached.side_walk (im := im) pc v c hi
  have route : ∃ u, PathOn im q a u (halfPrice g s i) ∧ u.pc = 0x6f50 ∧ Cached.Side g i u ∧
      MenuMiss.FrameAt g.owner.toNat i a u ∧ Cached.WalkRegs a u := by
    unfold halfPrice
    split
    next cold => exact miss q (pa.trans (if_pos cold)) v b hi ca w x y
    next hot => exact ⟨a,.steps (Steps.refl _),pa.trans (if_neg hot),ca,fun _ _ => rfl,⟨rfl,rfl⟩⟩
  obtain ⟨u,run,pu,cu,f,xu⟩ := route
  obtain ⟨t,et,pt,ct,m,xt⟩ := Cached.next_walk (im := im) pu cu hi
  refine ⟨_,?_,pt,ct,⟨a,w,?_⟩,xt.trans (xu.trans xa)⟩
  · simpa only [Nat.zero_add,Nat.add_zero] using ((PathOn.steps ea).trans run).trans (.steps et)
  · intro z hz
    exact (congrFun m z).trans (f z hz)

def Frame (g : Args) (s t : MachineState) :=
  ∀ z : Word, (z.toNat < 0x1928 ∨ 0x1980 ≤ z.toNat) →
    MenuMiss.Safe g.owner.toNat z → z ≠ g.dest+16 → t.getMem z = s.getMem z

private theorem Advanced.other (a : Advanced g i s t) (v : Valid g) (hi : i < 2)
    (z : Word) (hz : MenuMiss.SafeAt g.owner.toNat i z) (ne : z ≠ g.dest+16) :
    t.getMem z = s.getMem z := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (f _ hz).trans (w.other v hi z ne)

private theorem Advanced.stable (a : Advanced g i s t) (v : Valid g) (hi : i < 2) :
    Stable s t := fun z hz => a.other v hi z (.inl (safe v z hz)) (link_ne v z hz)

private theorem Advanced.saved (a : Advanced g i s t) (v : Valid g) (hi : i < 2) :
    Cached.saved t = Cached.saved s := by
  obtain ⟨u,w,f⟩ := a.mem
  rw [← w.saved v hi]
  unfold Cached.saved
  repeat' rw [f _ (Or.inl (Or.inl (by decide)))]

private theorem read_link (v : Valid g) (f : MenuMiss.FrameAt g.owner.toNat i s t)
    (j : Nat) (hj : j < 2) : t.getWord32 (g.link j) = s.getWord32 (g.link j) := by
  unfold MachineState.getWord32
  rw [f]
  left; right
  have := v.owner
  have := v.lo
  rw [alignToDword_toNat,v.link_nat hj]
  unfold MenuMiss.menu
  omega

private theorem Advanced.word (a : Advanced g i s t) (v : Valid g) (hi : i < 2) :
    t.getWord32 (g.link i) = (ptr g s i).truncate 32 := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f i hi).trans w.word

private theorem Advanced.preserve (a : Advanced g 1 s t) (v : Valid g) :
    t.getWord32 (g.link 0) = s.getWord32 (g.link 0) := by
  obtain ⟨u,w,f⟩ := a.mem
  exact (read_link v f 0 (by decide)).trans (Cached.first_survives v w)

/-- Every possible right half starts after the last left half. -/
private theorem Advanced.right (a : Advanced g 0 s t) (v : Valid g) :
    halfPrice g t 1 = halfPrice g s 1 := by
  have hi : 1 < 2 := by decide
  have p := v.half hi s
  have top := p.hi
  have bottom := v.lo
  have addr := p.add 56 (by decide)
  rw [show (56 : Word).toNat = 56 from rfl] at addr
  rw [halfPrice,halfPrice,(a.stable v (by decide)).ptr v hi,a.other v (by decide)]
  · right
    refine ⟨rfl,?_⟩
    rw [addr,Cached.ptr,v.half_nat hi]
    unfold MenuMiss.menu
    omega
  · intro eq
    rw [eq,v.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at addr
    omega

private structure Linked (g : Args) (s t : MachineState) : Prop where
  pc : t.pc = 0x6f60
  ready : Cached.Ready g t
  saved : Cached.saved t = Cached.regs s
  left : t.getWord32 (g.link 0) = (ptr g s 0).truncate 32
  right : t.getWord32 (g.link 1) = (ptr g s 1).truncate 32
  frame : Frame g s t
  walk : Cached.WalkRegs s t

private theorem linked (q : Hash) (pc : s.pc = 0x6da8) (p : Ports s)
    (v : Valid (Cached.args s)) (bounds : Bounds (Cached.args s) s) :
    ∃ t, PathOn im q s t (halfPrice (Cached.args s) s 0 + halfPrice (Cached.args s) s 1) ∧
      Linked (Cached.args s) s t := by
  let g := Cached.args s
  obtain ⟨a,r,pa,ca,sa,ma,xa⟩ := Cached.prepare_walk (im := im) pc p
  have f : Stable s a := fun z hz => ma z (by omega)
  have paid (j : Nat) (hj : j < 2) : halfPrice g a j = halfPrice g s j := by
    have h := v.half hj s
    rw [halfPrice,halfPrice,f.ptr v hj,ma]
    right
    rw [h.add _ (by decide)]
    have := h.lo
    omega
  have ba := f.bounds v bounds
  obtain ⟨b,eb,hb⟩ := advance (im := im) q pa v ba (by decide) ca
  have fb := hb.stable v (by decide)
  obtain ⟨t,et,ht⟩ := advance (im := im) q (hb.pc.trans rfl) v (fb.bounds v ba) (by decide) hb.side
  rw [hb.right v,paid 1 (by decide)] at et
  rw [paid 0 (by decide)] at eb
  refine ⟨_,?_,ht.pc.trans rfl,ht.side.toReady,(ht.saved v (by decide)).trans
    ((hb.saved v (by decide)).trans sa),?_,?_,?_,ht.walk.trans (hb.walk.trans xa)⟩
  · simpa only [Nat.zero_add] using ((PathOn.steps r).trans eb).trans et
  · rw [ht.preserve v,hb.word v (by decide),f.ptr v (by decide)]
  · rw [ht.word v (by decide),fb.ptr v (by decide),f.ptr v (by decide)]
  · intro z hz ok outside
    exact (ht.other v (by decide) z (.inl ok) outside).trans
      ((hb.other v (by decide) z (.inl ok) outside).trans (ma z hz))

/-! Charge the actual root query, install the result and restore the caller. -/

structure Returned (g : Args) (s t : MachineState) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  ports : Ports t
  registers : Cached.regs t = Cached.regs s
  root : ∃ a, Cached.Root g a t
  left : t.getWord32 (g.link 0) = (ptr g s 0).truncate 32
  right : t.getWord32 (g.link 1) = (ptr g s 1).truncate 32
  position : t.getMem 0x2008 = s.getMem 4320
  frame : ∀ z : Word, z.toNat < 0x1928 ∨ 0x1980 ≤ z.toNat →
    MenuMiss.Safe g.owner.toNat z → Cached.Away g z → z ≠ g.dest+16 → t.getMem z = s.getMem z
  x26 : t.getReg .x26 = s.getReg .x26

theorem Returned.keeps (r : Returned g s t) (v : Valid g) : Keeps s t := by
  intro z hz
  have := hz.bounds
  have lo := v.lo
  have hi := v.hi
  have good : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat := by omega
  refine r.frame z (by omega) (safe v _ good) ?_ (link_ne v z good)
  constructor
  · rintro rfl; omega
  · rintro rfl
    rw [v.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at good
    omega

private theorem combine {z : MachineState} {a : BitVec 256} (v : Valid g)
    (start : Linked g s t) (f : Cached.Frame t u) (x : u.getReg .x26 = t.getReg .x26)
    (done : Cached.Completed g u z a) : Returned g s z := by
  have store := f.saved.trans start.saved
  have ra : u.getMem 0x1928 = s.getReg .x1 := congrArg Prod.fst store
  have links (i : Nat) (hi : i < 2) : z.getWord32 (g.link i) = t.getWord32 (g.link i) := by
    rw [← f.link v hi]
    unfold MachineState.getWord32
    rw [done.frame _ (v.link_away hi).1 (v.link_away hi).2]
  refine ⟨done.pc.trans (congrArg (· &&& ~~~1#64) ra),done.ports,done.regs.trans store,
    ⟨_,done.root⟩,(links 0 (by decide)).trans start.left,(links 1 (by decide)).trans start.right,
    ?_,?_,done.x26.trans (x.trans start.walk.x26)⟩
  · exact done.position.trans ((f _ (.inl (by decide))).trans
      (start.frame _ (by decide) (.inl (by decide)) (link_ne v _ (by decide))))
  · intro p hp ok away other
    have outside : Cached.OutsidePacket p := ok.imp_right And.left
    exact (done.frame _ outside away).trans ((f _ outside).trans (start.frame _ hp ok other))

/-- The root query sees the contents of both selected halves after any
cache fills. Its link addresses already follow from the entry state. -/
def rootRequest (g : Args) (s u : MachineState) :=
  Cached.query u g (ptr g s 0) (ptr g s 1)

theorem call_walk (q : Hash) (pc : s.pc = 0x6da8) (p : Ports s)
    (v : Valid (Cached.args s)) (bounds : Bounds (Cached.args s) s) :
    ∃ u t, PathOn im q s u (halfPrice (Cached.args s) s 0 + halfPrice (Cached.args s) s 1) ∧
      u.pc = 0x6f60 ∧ PathOn im q u t 1 ∧ Returned (Cached.args s) s t ∧
      Cached.Root (Cached.args s) (q (rootRequest (Cached.args s) s u)) t ∧
      t.getReg .x27 = s.getReg .x27 := by
  obtain ⟨u,head,ready⟩ := linked (im := im) q pc p v bounds
  obtain ⟨a,ea,op,pa,ca,fa,xa⟩ := Cached.root_packet_walk (im := im) ready.pc v ready.ready
    (v.half (show 0<2 by decide) s) (v.half (show 1<2 by decide) s) ready.left ready.right
  have call : PathOn im q a (writeHash a (q (hashInput a))) 1 := by
    have one : (hashInput a).blocks = 1 := by rw [op.input]; rfl
    rw [← one,← Nat.add_zero (hashInput a).blocks]
    exact ⟨0,.hash op.op op.mode op.valid (.next rfl)⟩
  obtain ⟨t,et,out,r27⟩ := Cached.answer_walk (im := im) pa v ca (q (hashInput a))
  refine ⟨u,t,head,ready.pc,((PathOn.steps ea).trans call).trans (.steps et),
    combine v ready fa xa.x26 out,?_,r27.trans (xa.x27.trans ready.walk.x27)⟩
  have query : hashInput a = rootRequest (Cached.args s) s u := op.input
  rw [← query]
  exact out.root

theorem call (q : Hash) (pc : s.pc = 0x6da8) (p : Ports s)
    (v : Valid (Cached.args s)) (bounds : Bounds (Cached.args s) s) :
    ∃ u t, PathOn im q s u (halfPrice (Cached.args s) s 0 + halfPrice (Cached.args s) s 1) ∧
      u.pc = 0x6f60 ∧ PathOn im q u t 1 ∧ Returned (Cached.args s) s t ∧
      Cached.Root (Cached.args s) (q (rootRequest (Cached.args s) s u)) t := by
  obtain ⟨u,t,head,pc,tail,out,root,_⟩ := call_walk (im := im) q pc p v bounds
  exact ⟨u,t,head,pc,tail,out,root⟩

theorem priced (q : Hash) (pc : s.pc = 0x6da8) (p : Ports s)
    (v : Valid (Cached.args s)) (bounds : Bounds (Cached.args s) s) :
    PaidSign.Piece im q (Returned (Cached.args s) s) s (price (Cached.args s) s) := by
  obtain ⟨u,t,head,_,tail,out,_⟩ := call (im := im) q pc p v bounds
  have piece : PaidSign.Piece im q (Returned (Cached.args s) s) s (price (Cached.args s) s + 0) := by
    refine PaidSign.Piece.bind (head.trans tail) ?_
    rintro _ rfl
    exact ⟨0,.next out⟩
  exact piece

theorem price_cases (g : Args) (s : MachineState) :
    price g s = 1 ∨ price g s = 25 ∨ price g s = 49 := by
  unfold price halfPrice
  split <;> split <;> omega

theorem price_hits (l : Cached.Hit g s 0) (r : Cached.Hit g s 1) : price g s = 1 := by
  rw [price,halfPrice,halfPrice,if_neg l,if_neg r]

theorem price_one (mix : Cached.Hit g s 0 ↔ ¬ Cached.Hit g s 1) : price g s = 25 := by
  by_cases l : Cached.Hit g s 0
  · rw [price,halfPrice,halfPrice,if_neg l,if_pos (not_not.mp (mix.mp l))]
  · have r := not_not.mp (mt mix.mpr l)
    rw [price,halfPrice,halfPrice,if_pos (not_not.mp l),if_neg r]

theorem price_cold (l : ¬ Cached.Hit g s 0) (r : ¬ Cached.Hit g s 1) : price g s = 49 := by
  rw [price,halfPrice,halfPrice,if_pos (not_not.mp l),if_pos (not_not.mp r)]

theorem piece (q : Hash) (pc : s.pc = 0x6da8) (p : Ports s)
    (v : Valid (Cached.args s)) (bounds : Bounds (Cached.args s) s) :
    PaidSign.Piece im q (Returned (Cached.args s) s) s 49 := by
  obtain ⟨o,path⟩ := priced (im := im) q pc p v bounds
  have := price_cases (Cached.args s) s
  exact ⟨o,path.weaken (by omega) le_rfl⟩

#print axioms call
#print axioms priced
#print axioms piece
#print axioms Returned.keeps

/-! Byte bounds in the packed image. The half lookup accepts any
offset below 616 times 32. Its largest possible second byte then
lies one byte past the 616 pairs and is zero in this image. -/

private def block (x : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin 256 => BitVec.ofNat 8 (x >>> (8*i.val))

private theorem skip (n : Nat) (xs : List Nat) :
    (xs.flatMap block).drop (n*256) = (xs.drop n).flatMap block := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      have len : (block x).length = 256 := List.length_ofFn
      have first : ((block x) ++ xs.flatMap block).drop 256 = xs.flatMap block := by
        rw [← len,List.drop_left]
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,first,ih,List.drop_succ_cons]

private def checkBytes (xs : List (BitVec 8)) :=
  ((xs.take 1233).all fun x => decide (x.toNat < 25)) &&
  ((xs.take 50).all fun x => decide (x.toNat < 5))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
private theorem checked : checkBytes (image.data.drop (84*256)) = true := by
  refine (congrArg checkBytes (skip 84 _)).trans ?_
  decide +kernel

def Table (s : MachineState) :=
  (∀ j < 1233, (s.getByte (MenuMiss.w (0xffb400+j))).toNat < 25) ∧
  (∀ j < 50, (s.getByte (MenuMiss.w (0xffb400+j))).toNat < 5)

private theorem initialRead (input : ShrincsGolf.Input legacy2752.sizes .sign)
    {n m : Nat} (hn : n ≤ 1233)
    (ok : ((image.data.drop (84*256)).take n).all (fun x => decide (x.toNat < m)) = true)
    (j : Nat) (hj : j < n) :
    ((initialState legacy2752 .sign input).getByte (MenuMiss.w (0xffb400+j))).toNat < m := by
  have pos : 84*256+j < image.data.length := by rw [data_length]; omega
  have rd : (initialState legacy2752 .sign input).getByte
      (BitVec.ofNat 64 (dataBase image + (84*256+j))) = image.data[84*256+j] :=
    initialState_sign_getByte_data legacy2752 input layout_ok size_lt_limit _ pos
  rw [base_eq,← Nat.add_assoc] at rd
  have atByte : j < ((image.data.drop (84*256)).take n).length := by
    rw [List.length_take,List.length_drop,data_length]
    omega
  have good := List.all_eq_true.mp ok _ (List.getElem_mem atByte)
  rw [List.getElem_take,List.getElem_drop] at good
  change ((initialState legacy2752 .sign input).getByte
    (BitVec.ofNat 64 (0xff6000 + 84*256 + j))).toNat < m
  rw [rd]
  exact of_decide_eq_true good

theorem initial (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    Table (initialState legacy2752 .sign input) := by
  have ok := checked
  rw [checkBytes,Bool.and_eq_true] at ok
  exact ⟨initialRead input (by decide) ok.1,initialRead input (by decide) ok.2⟩

theorem Table.keep (tab : Table s) (keep : Keeps s t) : Table t := by
  have rd (j : Nat) (hj : j < 1233) :
      t.getByte (MenuMiss.w (0xffb400+j)) = s.getByte (MenuMiss.w (0xffb400+j)) := by
    rw [MachineState.getByte,keep _ (.inr (.inr ?_))]
    · rfl
    rw [alignToDword_toNat,MenuMiss.w,bv_ofNat_toNat_of_lt (by omega)]
    omega
  constructor
  · intro j hj; rw [rd j hj]; exact tab.1 j hj
  · intro j hj; rw [rd j (by omega)]; exact tab.2 j hj

theorem Table.bounds (tab : Table s) (v : Valid g) (deg : ∀ j < 2, MenuMiss.degree s j ≤ 7) :
    Bounds g s := by
  refine ⟨?_,?_,deg⟩
  · intro j hj
    have := v.off
    have eq : g.table j = MenuMiss.w (0xffb400 + (g.off.toNat/16+j)) := by
      apply BitVec.eq_of_toNat_eq
      rw [v.table_nat hj,MenuMiss.w,bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [eq]; exact tab.1 _ (by omega)
  · intro k hk j hj
    rw [MenuMiss.nonce,MenuMiss.table,MenuMiss.add,Nat.add_assoc]
    exact tab.2 _ (by omega)

theorem from_initial (q : Hash) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (keep : Keeps (initialState legacy2752 .sign input) s)
    (pc : s.pc = 0x6da8) (p : Ports s) (v : Valid (Cached.args s))
    (deg : ∀ j < 2, MenuMiss.degree s j ≤ 7) :
    PaidSign.Piece image q (Returned (Cached.args s) s) s (price (Cached.args s) s) :=
  priced q pc p v (((initial input).keep keep).bounds v deg)

#print axioms initial
#print axioms from_initial
end Alias29.U2752.Signer.Scan.Stores.Menu
