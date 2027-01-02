import SignLogA5MenuSides2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Uniform2752.Digest (Place)
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

section
open Stores.Cached (Args Valid WalkRegs)
open Issue (ownerStop)
open Cache (Slot Paired addrOf)
variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Stores.Cached (query words tag)
variable {l r : Word}

private theorem lowTag (s : MachineState) (l r : Word) : (tag s l r).toNat % 4096 = 1280 := by
  have eq : (tag s l r).setWidth 12 = (1280#64).setWidth 12 := by
    ext i hi
    simp [tag,BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,
      show ¬ 40 ≤ i by omega,show ¬ 41 ≤ i by omega,show i < 64 by omega,
      show i < 40 by omega,show i < 41 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

private theorem lowPosition (x y : Word) :
    (x ||| (y <<< (48 : Nat))).toNat % 2^48 = x.toNat % 2^48 := by
  have eq : (x ||| (y <<< (48 : Nat))).setWidth 48 = x.setWidth 48 := by
    ext i hi
    simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,
      show ¬ 48 ≤ i by omega,show i < 64 by omega,show i < 48 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

theorem rootChecked (pos : OfferAt p s) (g : Args) (l r : Word) :
    ownerChecked (.leaf p) (query s g l r) := by
  have w : Packets.w0 (query s g l r) % 4096 = 1280 := by
    rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),words]
    exact lowTag s l r
  refine ⟨?_,fun _ => ?_⟩
  · apply Packets.root_permitted p rfl (by omega) (by omega)
    rw [Packets.w1,query,query_word 1 le_rfl _ (by decide),words,lowPosition,pos.pos,
      Nat.mod_eq_of_lt (Packets.pos_lt p)]
  · change Packets.w0 (query s g l r) % 4096 ≠ 512 ∧ Packets.w0 (query s g l r) % 4096 ≠ 2560
    constructor <;> omega

theorem allowed (pos : OfferAt p s) (g : Args) (l r : Word) :
    permitted (.leaf p) (query s g l r) := (rootChecked pos g l r).1

#print axioms rootChecked
#print axioms allowed

theorem common (la : OfferAt p s) (lb : OfferAt p t) (pair : Paired L s t)
    {x y : Slot h} (a : x ∈ L) (b : y ∈ L) (g : Args) :
    query t g (addrOf x) (addrOf y) = query s g (addrOf x) (addrOf y) := by
  have first := (pair.live x a).root
  have second := (pair.live y b).root
  simp only [Signer.MenuChain.load,Signer.MenuChain.Triple.mk.injEq] at first second
  have pos := BitVec.eq_of_toNat_eq (lb.pos.trans la.pos.symm)
  have eq : words t g (addrOf x) (addrOf y) = words s g (addrOf x) (addrOf y) := by
    funext j
    match j with
    | 0 => simp only [words,tag,first.2.2,second.2.2]
    | 1 => simp only [words,pos]
    | 2 => exact first.1
    | 3 => exact first.2.1
    | 4 => exact second.1
    | 5 => exact second.2.1
    | _+6 => rfl
  rw [query,query,eq]

private def rootBlocks : Walk.Blocks :=
  [(0x6f60,Stores.Cached.rootCode),(0x6fc0,Stores.Cached.replyCode)]

private theorem oldCode : Walk.Placed Signer.image rootBlocks :=
  ⟨Stores.Cached.root_at,Stores.Cached.reply_at,trivial⟩

private theorem newCode : Walk.Placed image rootBlocks := by
  refine ⟨?_,?_,trivial⟩ <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

structure Answer (g : Args) (s t : MachineState) (a : BitVec 256) : Prop where
  pc : t.pc = s.getMem 0x1928 &&& ~~~1#64
  ports : Stores.Cached.Ports t
  regs : Stores.Cached.regs t = Stores.Cached.saved s
  root : Stores.Cached.Root g a t
  position : t.getMem 0x2008 = s.getMem 4320
  frame : ∀ z, Stores.Cached.OutsidePacket z → Stores.Cached.Away g z → t.getMem z = s.getMem z
  walk : WalkRegs s t

theorem root (q : Hash) (valid : Valid g) (pos : OfferAt p s) (pc : s.pc = 0x6f60)
    (ready : Stores.Cached.Ready g s) (hl : Stores.Cached.Half l) (hr : Stores.Cached.Half r)
    (left : s.getWord32 (g.link 0) = l.truncate 32)
    (right : s.getWord32 (g.link 1) = r.truncate 32)
    (exit : ¬ Direct.inside Issue.OwnerExit.windows (s.getMem 0x1928 &&& ~~~1#64)) :
    ∃ t, Chain.Listed p q s t 50 [query s g l r] ∧ Answer g s t (q (query s g l r)) := by
  obtain ⟨u,pre,op,atCall,reg,mem,w⟩ := Stores.Cached.root_packet_walk pc valid ready hl hr left right
  have before := Walk.ownerSteps oldCode newCode
    (show Walk.ownerCheck rootBlocks 23 s.pc by rw [pc]; decide +kernel) pre le_rfl
  have placed : CodeAt image 0x6f60 Stores.Cached.rootCode := newCode.1
  have ecall := (CodeAt.fetch_at placed 23 _ rfl u atCall).trans decode_ecall
  have call : Chain.Listed p q u (writeHash u (q (query s g l r))) 1 [query s g l r] := by
    rw [← op.input]
    exact Chain.Listed.hash (by unfold ownerStop; rw [atCall]; decide) ecall op.mode op.valid
      (by rw [op.input]; exact rootChecked pos g l r)
  obtain ⟨t,post,done,x27⟩ := Stores.Cached.answer_walk atCall valid reg (q (query s g l r))
  have start : (writeHash u (q (query s g l r))).pc = 0x6fc0 := congrArg (· + 4) atCall
  have after := Walk.ownerSteps oldCode newCode
    (show Walk.ownerCheck rootBlocks 26 (writeHash u (q (query s g l r))).pc by
      rw [start]; decide +kernel) post le_rfl
  have ret := done.pc.trans (congrArg (· &&& ~~~1#64) (mem _ (.inl (by decide))))
  have first := quiet q p before (by rw [atCall]; decide)
  have last := quiet q p after (by rw [ret]; exact exit)
  exact ⟨t,(first.trans call).trans last,
    ret,done.ports,done.regs.trans mem.saved,done.root,done.position.trans (mem _ (.inl (by decide))),
    fun z hz away => (done.frame z hz away).trans (mem z hz),
    done.x26.trans w.x26,x27.trans w.x27⟩
end

section
open Stores.Cached (Args Valid ptr)
open Cache (Slot)
variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

variable {l r tip : Word} {f a n : ℕ} {q : Hash}

theorem Answer.keep {z : BitVec 256} (out : Answer g s t z) (valid : Valid g)
    (L : Finset (Slot h)) : Cache.Keep L s t := by
  apply Cache.Keep.region
  intro b lo hi
  have := valid.lo
  apply out.frame b (.inr (by omega))
  constructor
  · rintro rfl; omega
  · rintro rfl
    rw [valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at hi
    omega

theorem Answer.link {z : BitVec 256} (out : Answer g s t z) (valid : Valid g)
    {j : ℕ} (hj : j < 2) : t.getWord32 (g.link j) = s.getWord32 (g.link j) := by
  unfold MachineState.getWord32
  rw [out.frame _ (valid.link_away hj).1 (valid.link_away hj).2]

theorem exit (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n) (setup : Probe.Setup s t tip f a n)
    (stage : Linked (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r t u) :
    ¬ Direct.inside Issue.OwnerExit.windows (u.getMem 0x1928 &&& ~~~1#64) := by
  obtain ⟨w,c,save⟩ := setup.prior
  have ra : u.getMem 0x1928 = w.getReg .x1 := congrArg Prod.fst (stage.saved.trans save)
  rw [ra,c.link,e.site.even]
  rcases e.site with rfl|rfl|rfl <;> decide

theorem selectors (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n) (setup : Probe.Setup s t tip f a n)
    (stage : Linked (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r t u) :
    ptr (Alias29.U2752.Signer.OwnerMenu.args s f a n) s 0 = l ∧ ptr (Alias29.U2752.Signer.OwnerMenu.args s f a n) s 1 = r :=
  ⟨(setup.spill.selector e.valid (i := 0) (by decide)).2.symm.trans stage.sel.1,
   (setup.spill.selector e.valid (i := 1) (by decide)).2.symm.trans stage.sel.2⟩

theorem back (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n) (setup : Probe.Setup s t tip f a n)
    (stage : Linked (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r t u)
    (out : Answer (Alias29.U2752.Signer.OwnerMenu.args s f a n) u v (q (Stores.Cached.query u (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r))) :
    Alias29.U2752.Signer.OwnerMenu.Back q s u v tip f a n := by
  obtain ⟨w,c,save⟩ := setup.prior
  have store := stage.saved.trans save
  have ra : u.getMem 0x1928 = w.getReg .x1 := congrArg Prod.fst store
  have pc := out.pc.trans (congrArg (· &&& ~~~1#64) ra)
  have regs := out.regs.trans store
  simp only [Stores.Cached.regs,Prod.mk.injEq] at regs
  obtain ⟨h1,h3,h4,h6,h7,h8,h9,h28,h29,h30,h31⟩ := regs
  have walk := out.walk.trans (stage.walk.trans setup.regs)
  obtain ⟨x,y⟩ := selectors e setup stage
  have keep := stage.copy.inputs 4320 (by decide)
  refine ⟨c.returned e.toReady pc e.site.even h4 h8 h9,out.ports,?_,h1.trans c.link,
    walk.x27,walk.x26,?_,?_,?_,out.position.trans (keep.trans (setup.spill _ (by decide))),?_⟩
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Eq.trans (by assumption) (c.keep _ (by decide))
  · rw [Alias29.U2752.Signer.OwnerMenu.reply,Stores.Menu.rootRequest,x,y]
    exact out.root
  · rw [out.link e.valid (by decide),stage.left,x]
  · rw [out.link e.valid (by decide),stage.right,y]
  · intro z hz other
    have own := e.owner
    have hi := e.list_hi
    have ja : (Alias29.U2752.Signer.OwnerMenu.args s f a n).dest.toNat = a+32*n := Alias29.U2752.Signer.OwnerTip.small (by omega)
    have safe : Alias29.U2752.Signer.MenuMiss.Safe (Alias29.U2752.Signer.OwnerMenu.args s f a n).owner.toNat z := by
      dsimp only [Alias29.U2752.Signer.OwnerMenu.args]
      rw [Alias29.U2752.Signer.OwnerTip.small (by omega)]
      exact hz.2
    refine (out.frame z (safe.imp_right And.left) ⟨?_,?_⟩).trans
      ((stage.frame z safe ?_).trans (setup.spill z hz.1))
    · rintro rfl; omega
    · rintro rfl
      rw [e.valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at other
      omega
    · rintro rfl
      rw [e.valid.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at other
      omega
end

section
open Stores.Cached (Args ptr)
open Issue (ownerStop)
open Cache (Slot Paired addrOf credit)
variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

variable {tip : Word} {f a n : ℕ}

private theorem spillCopy (x : Probe.Spill s t) : KeptCopy s t :=
  ⟨fun z hz => x z (by omega),fun z _ _ => x z (.inr (by omega))⟩

structure ResultPair (q : Hash) (L : Finset (Slot h)) (s t u v : MachineState)
    (tip : Word) (f a n : ℕ) : Prop where
  cache : Paired L u v
  calls : ∃ a' b', Alias29.U2752.Signer.OwnerMenu.Back q s a' u tip f a n ∧ Alias29.U2752.Signer.OwnerMenu.Back q t b' v tip f a n ∧
    Alias29.U2752.Signer.OwnerMenu.reply q t b' f a n = Alias29.U2752.Signer.OwnerMenu.reply q s a' f a n
  links : ∃ x ∈ L, ∃ y ∈ L, 20 ≤ x.2.val ∧ 20 ≤ y.2.val ∧
    ptr (Alias29.U2752.Signer.OwnerMenu.args s f a n) s 0 = addrOf x ∧ ptr (Alias29.U2752.Signer.OwnerMenu.args t f a n) t 0 = addrOf x ∧
    ptr (Alias29.U2752.Signer.OwnerMenu.args s f a n) s 1 = addrOf y ∧ ptr (Alias29.U2752.Signer.OwnerMenu.args t f a n) t 1 = addrOf y

theorem run (q : Hash) (data : MenuData h s t) (cache : Paired L s t)
    (la : OfferAt p s) (lb : OfferAt p t) (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n)
    (e' : Alias29.U2752.Signer.OwnerMenu.Entry t tip f a n)
    (same : Alias29.U2752.Signer.OwnerMenu.args t f a n = Alias29.U2752.Signer.OwnerMenu.args s f a n)
    (owner : (Alias29.U2752.Signer.OwnerMenu.args s f a n).owner.toNat = o.val) :
    ∃ u v len M, good q ownerStop (.leaf p) s u len ∧ good q ownerStop (.leaf p) t v len ∧
      ResultPair q M s t u v tip f a n ∧ L ⊆ M ∧ len + credit M ≤ 255 + credit L := by
  obtain ⟨a₀,start,A⟩ := Probe.setup e
  obtain ⟨b₀,start',B⟩ := Probe.setup e'
  have first := quiet q p start (by rw [A.pc]; decide)
  have second := quiet q p start' (by rw [B.pc]; decide)
  have ac := spillCopy A.spill
  have bc := spillCopy B.spill
  have pair := cache.move
    (Cache.Keep.region L (t := a₀) (fun z lo _ => A.spill z (.inr (by omega))))
    (Cache.Keep.region L (t := b₀) (fun z lo _ => B.spill z (.inr (by omega))))
  have side := B.side
  rw [same] at side
  have size := bounds ac e.valid (e.table.bounds e.valid e.degree)
  obtain ⟨l,r,m,M,left,right,post,sub,cost,x,hx,y,hy,dx,dy,hl,hr,U,V⟩ :=
    both q e.valid owner (data.move ac bc) pair size (la.move ac.inputs) (lb.move bc.inputs)
      A.pc B.pc A.side side
  have leftPos := (la.move ac.inputs).move U.copy.inputs
  have rightPos := (lb.move bc.inputs).move V.copy.inputs
  have req := common leftPos rightPos post hx hy (Alias29.U2752.Signer.OwnerMenu.args s f a n)
  rw [← same] at V
  obtain ⟨u,one,X⟩ := root q e.valid leftPos U.pc U.ready hl hr U.left U.right (exit e A U)
  obtain ⟨v,two,Y⟩ := root q e'.valid rightPos V.pc V.ready hl hr V.left V.right (exit e' B V)
  obtain ⟨x₁,y₁⟩ := selectors e A U
  obtain ⟨x₂,y₂⟩ := selectors e' B V
  refine ⟨u,v,29+m+50,M,goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ first.goodPath left) one.goodPath,
    goodTrans _ _ _ _ _ _ _ _ (goodTrans _ _ _ _ _ _ _ _ second.goodPath right) two.goodPath,
    ⟨post.move (X.keep e.valid M) (Y.keep e'.valid M),
      ⟨l,r,back e A U X,back e' B V Y,?_⟩,x,hx,y,hy,dx,dy,x₁,x₂,y₁,y₂⟩,sub,by omega⟩
  unfold Alias29.U2752.Signer.OwnerMenu.reply Stores.Menu.rootRequest
  rw [x₁,y₁,x₂,y₂,same,req]
end

#print axioms root
#print axioms run
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
