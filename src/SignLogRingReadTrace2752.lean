import SignLogOwnerDeepCalls2752
import SignLogRingReadRaw2752
import SignLogA5RingRange2752
import SignLogA5Stamp2752
import SignLogRingTwinDescend2752

/-! Strengthen the stamped row induction to keep the serial and child
reads at exactly the same endpoints. See SignLogRingRead2752.md and SignLogOwnerDeepReplay2752.md. -/

namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LogCharge (OffPacket seed_exact pair_exact link_exact source allowance one_row setup_exact
  siblingTag guardTag)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n k : ℕ}

private structure RecordedBoth (h : Hash) (s t u v : MachineState) (serial : Word) (cost : Nat) : Prop where
  left : FixedStamp h s u 1 cost
  right : FixedStamp h t v 1 cost
  l : Called s u serial
  r : Called t v serial
  frame : OffPacket s u
  other : OffPacket t v
  common : Common u v
  value : Value u v

private theorem seedsTrace (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 94) (y : t.pc = pc 94)
    (eq : Common s t) (base : t.getReg .x4 = s.getReg .x4)
    (deep : DeepSerial (s.getReg .x4 + w (256*35))) :
    ∃ u v, RecordedBoth h s t u v (s.getReg .x4 + w (256*35)) 24 ∧ u.getReg .x3 = 135 ∧ SerialBound 45 35 u ∧
      regs u = seedRegs h s := by
  obtain ⟨_,b,c⟩ := seed_exact x l h
  have a := FixedStamp.seedRun x l h deep
  obtain ⟨_,e,f⟩ := seed_exact y r h
  have d := FixedStamp.seedRun y r h (by rw [base]; exact deep)
  rw [base] at e
  have same := seedQ l r eq.header eq.pad eq.low eq.high base
  have ans := reply (s := seed.res.toState s) (t := seed.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,⟨a,d,b,e,c,f,eq.move b.mem e.mem,ans.seed_value⟩,
    rfl,seedBound _,rfl⟩

private theorem pairsTrace (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 136) (y : t.pc = pc 136)
    (eq : Common s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t)
    (e16 : t.getReg .x16 = s.getReg .x16) (e17 : t.getReg .x17 = s.getReg .x17)
    (e18 : t.getReg .x18 = s.getReg .x18)
    (deep : DeepSerial (s.getReg .x28)) :
    ∃ u v, RecordedBoth h s t u v (s.getReg .x28) 34 ∧ PairRead h s u ∧ u.getReg .x3 = s.getReg .x3 ∧
      (∀ j n, s.getReg .x3 = 131 → SerialBound j n u) := by
  obtain ⟨_,b,c⟩ := pair_exact x l h
  have a := FixedStamp.pairRun x l h deep
  obtain ⟨_,e,f⟩ := pair_exact y r h
  have d := FixedStamp.pairRun y r h (by rw [serial]; exact deep)
  rw [serial] at e
  have same := pairQ l r eq.header eq.pad serial first.low first.mid first.high e16 e17 e18
  have ans := reply (s := pair.res.toState s) (t := pair.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,⟨a,d,b,e,c,f,eq.move b.mem e.mem,ans.pair_value first.radix⟩,
    pairRead h l,rfl,fun j n rad => pairBound j n (s := answer h (pair.res.toState s)) rad⟩

private theorem linksTrace (h : Hash) (l : Port s) (r : Port t) (x : s.pc = pc 168) (y : t.pc = pc 168)
    (eq : Common s t) (serial : t.getReg .x28 = s.getReg .x28) (first : Value s t)
    (deep : DeepSerial (s.getReg .x28 - 256)) :
    ∃ u v, RecordedBoth h s t u v (s.getReg .x28 - 256) 27 ∧ (s.getMem 4112 = 0 → LinkRead h s u) ∧
      (∀ j n, SerialBound j (n+1) s → SerialBound j n u) := by
  obtain ⟨_,b,c⟩ := link_exact x l h
  have a := FixedStamp.linkRun x l h deep
  obtain ⟨_,e,f⟩ := link_exact y r h
  have d := FixedStamp.linkRun y r h (by rw [serial]; exact deep)
  rw [serial] at e
  have same := linkQ l r eq.header eq.pad serial first.low first.mid first.high
  have ans := reply (s := link.res.toState s) (t := link.res.toState t) h
    ⟨l.mode,l.input,l.len,l.output⟩ ⟨r.mode,r.input,r.len,r.output⟩ same
  exact ⟨_,_,⟨a,d,b,e,c,f,eq.move b.mem e.mem,ans.link_value first.radix⟩,
    linkRead h l,fun _ _ bound => bound.link h⟩

private theorem RecordedBoth.kept {h : Hash} {tag : Word} {cost : ℕ} (call : RecordedBoth h s t u v tag cost) :
    Retain s t u v :=
  fun a ha e => (call.other a ha).trans (Eq.trans e (call.frame a ha).symm)

private theorem turnTrace (h : Hash) (hp : s.pc = pc 193) (slot : Room (s.getReg .x30)) :
    ∃ z, FixedStamp h s z 0 10 ∧ Turn s z := by
  obtain ⟨u,i,a,li,pu,x⟩ := path_write hp slot
  obtain ⟨v,j,d,lj,pv,y⟩ := guard_write pu
  let z := cmpLoop.res.toState v
  have e : Steps image v 1 1 z := symRun_sound cmpLoop (here 202 1 (by decide)) v pv True.intro
  have hold : Hold s z := (x.toHold.trans y.toHold).trans ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩
  have run : FixedStamp h s z 0 10 :=
    (FixedStamp.steps h ((a.trans d).trans e) (by rw [hp]; decide)
      (by rw [hp]; decide) (by omega) hold.mem).weaken (by omega)
  refine ⟨z,run,hold,y.base.trans x.base,y.serial.trans x.serial,?_,u,v,x,y,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
  change (if (v.getReg .x4).ult (v.getReg .x28) then pc 168 else pc 203) = _
  rw [y.base,x.base,y.serial,x.serial]

private theorem savingTrace (h : Hash) (hp : s.pc = pc 203) (r : Site d j i n s) (hi : i < width d j) :
    FixedStamp h s (save.res.toState s) 0 6 ∧
    (save.res.toState s).pc = (if i+1 < width d j then pc 91 else pc 209) ∧
    Site d j (i+1) n (save.res.toState s) ∧ Frame s (save.res.toState s) := by
  have room : Room (s.getReg .x20) := by
    rw [at_source r]
    exact source_ok (buffer_ok _) (lt_of_lt_of_le hi (width_max d j))
  have a := symRun_sound save (here 203 6 (by decide)) s hp (by
    simp only [Result.obligs,save.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    repeat' first | apply And.intro | exact room.valid _ (by decide) (by decide))
  obtain ⟨t,run,pt,site,frame,_⟩ := commit hp r hi
  have endAt : t = save.res.toState s := Row2.LogCharge.same_end run a
  subst t
  exact ⟨FixedStamp.steps h run (by rw [hp];decide) (by rw [hp];decide) (by decide) frame,pt,site,frame⟩

private structure RecordedLaunched (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : FixedStamp h s u 1 54
  right : FixedStamp h t v 1 54
  l : Hold s u
  r : Hold t v
  pc : u.pc = RingRows.pc 193
  other : v.pc = RingRows.pc 193
  base : u.getReg .x4 = w b
  serial : u.getReg .x28 = w (b+256*n)
  cur : Current u v
  keep : Retain s t u v

private theorem begin_columnTrace (h : Hash) (l : Site d j i n s) (x : s.pc = pc 91) :
    FixedStamp h s (enter.res.toState s) 0 3 ∧ Hold s (enter.res.toState s) ∧
    (enter.res.toState s).pc = (if s.getReg .x31 = 0 then pc 119 else pc 94) ∧
    (enter.res.toState s).getReg .x4 = w (initial i j) := by
  have a := symRun_sound enter (here 91 3 (by decide)) s x True.intro
  refine ⟨FixedStamp.steps (n := 3) h a (by rw [x];decide) (by rw [x];decide) (by decide) (fun _ _ => rfl),
    ⟨SymState.regsPreserved rfl _ _,fun _ _ => rfl⟩,?_,?_⟩
  · change (if s.getReg .x31 == 0 then pc 119 else pc 94) = _
    simp only [beq_iff_eq]
  · change (s.getReg .x22 <<< (14:Nat)) + s.getReg .x27 = _
    rw [l.index,l.base,factor,w_shl,w_add,initial]

private theorem launchTrace (h : Hash) (l : Site d j i n s) (r : Site d j i n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : Aligned d j s t) (hi : i < width d j)
    (low : 2 ≤ j) (high : j ≤ 45) :
    ∃ u v, RecordedLaunched h s t u v (initial i j) n ∧ ColumnStart h s u i j n ∧ Preserves s u ∧
      (ColumnInput d j s → SerialBound j n u) := by
  obtain ⟨a,f,p,base⟩ := begin_columnTrace h l x
  obtain ⟨c,g,q,other⟩ := begin_columnTrace h r y
  let m := enter.res.toState s
  let z := enter.res.toState t
  rw [eq.guard] at q
  have first : Retain s t m z := kept rfl rfl
  have choice := l.choice
  split at choice
  next zero =>
    rw [if_pos zero] at p q
    have sm := lt_of_lt_of_le hi (width_max d j)
    have ls := l.keep f
    have rs := r.keep g
    obtain ⟨u,k,iu,ku,pu,bu,su,fu,mu⟩ := LogCharge.children_exact p ls.limit
      (by rw [ls.src]; exact buffer_ok _) sm ls.index
    obtain ⟨v,o,iv,ov,pv,bv,sv,gv,mv⟩ := LogCharge.children_exact q rs.limit
      (by rw [rs.src]; exact buffer_ok _) sm rs.index
    obtain ⟨rad,data⟩ := eq.child zero
    have vals := gathered mu mv (rs.src.trans ls.src.symm) rad
      (by rw [ls.src]; exact data) hi
    have cap := rs.choice
    rw [if_pos (show z.getReg .x31 = 0 from eq.guard.trans zero)] at cap
    have tag : u.getReg .x28 = w (initial i j+256*n) := by
      rw [su,base,show m.getReg .x24 = w (256*n) from choice,w_add]
    have tag' : v.getReg .x28 = u.getReg .x28 := by
      rw [sv,other,cap,w_add,tag]
    have left := f.trans fu
    have right := g.trans gv
    obtain ⟨w₁,w₂,call,read,rad,pairRad⟩ := pairsTrace h (left.port l.port) (right.port r.port) pu pv
      (eq.common.move left.mem right.mem) tag' vals.toValue vals.r16 vals.r17 vals.r18
      (by rw [tag]; exact deepRange sm low high l.bound)
    have lu := FixedStamp.steps h iu (by rw [p]; decide) (by rw [p]; decide) (by omega) fu.mem
    have rv := FixedStamp.steps h iv (by rw [q]; decide) (by rw [q]; decide) (by omega) gv.mem
    have ll := left.trans call.l.toHold
    have rr := right.trans call.r.toHold
    refine ⟨_,_,⟨((a.trans lu).trans call.left).weaken (by omega),
      ((c.trans rv).trans call.right).weaken (by omega),ll,rr,call.l.next,call.r.next,
      call.l.base.trans (bu.trans base),call.l.tag.trans tag,
      eq.current l r ll rr call.value ?_ (call.r.tag.trans call.l.tag.symm),
      (first.trans (kept mu.mem mv.mem)).trans call.kept⟩,
      ⟨fun a ha => (call.frame a ha).trans (congrFun mu.mem a),
        fun _ => rad.trans mu.radix,fun no => (no zero).elim,fun no => (no zero).elim,fun _ => ⟨u,mu,tag,read⟩⟩,
      Preserves.frame (fun a ha _ => (call.frame a (by omega)).trans (congrFun mu.mem a)),
      fun cond => pairRad j n (mu.radix.trans (cond.pair zero))⟩
    rw [call.r.base,bv,other,call.l.base,bu,base]
  next nz =>
    obtain ⟨u,v,call,rad,seedRad,seedOut⟩ := seedsTrace h (f.port l.port) (g.port r.port)
      (p.trans (if_neg nz)) (q.trans (if_neg nz)) (eq.common.move f.mem g.mem)
      (other.trans base.symm)
      (by rw [base,w_add]; exact deepRange (k := 35) (lt_of_lt_of_le hi (width_max d j)) low high (by decide))
    have ll := f.trans call.l.toHold
    have rr := g.trans call.r.toHold
    refine ⟨_,_,⟨(a.trans call.left).weaken (by decide),(c.trans call.right).weaken (by decide),
      ll,rr,call.l.next,call.r.next,call.l.base.trans base,?_,
      eq.current l r ll rr call.value ?_ (call.r.tag.trans call.l.tag.symm),first.trans call.kept⟩,
      ⟨call.frame,fun e => (nz e).elim,fun _ => rad,
        fun _ => ⟨m,⟨f.port l.port,base,f.mem⟩,seedOut⟩,fun e => (nz e).elim⟩,
      Preserves.frame (fun a ha _ => call.frame a (by omega)),?_⟩
    · rw [call.l.tag,base,w_add,choice]
    · rw [call.r.base,other,call.l.base,base]
    · intro cond
      rw [cond.seed nz,choice]
      exact seedRad

private structure RecordedMatched (h : Hash) (s t u v : MachineState) (b n : ℕ) : Prop where
  left : FixedStamp h s u n (10+37*n)
  right : FixedStamp h t v n (10+37*n)
  pc : u.pc = RingRows.pc 203
  other : v.pc = RingRows.pc 203
  l : Hold s u
  r : Hold t v
  current : Current u v
  keep : Retain s t u v
  log : ∀ j, j ≤ 45 → s.getReg .x30 = slot j → s.getMem 4112 = 0 → Series h s u b n j
  bounded : SerialRun s u b n
  written : ∀ k, k ≤ n → ∀ a, Hit s b k a → Agree u v a

private theorem chainTrace (h : Hash) (cur : Current s t) (ps : s.pc = pc 193) (pt : t.pc = pc 193)
    (l : Port s) (r : Port t) (room : Room (s.getReg .x30))
    (fit : b + 256*n < 2^64) (x : s.getReg .x4 = w b) (y : s.getReg .x28 = w (b+256*n))
    (deep : ∀ k ≤ n, DeepSerial (w (b+256*k))) :
    ∃ u v, RecordedMatched h s t u v b n := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    obtain ⟨u,lu,first⟩ := turnTrace h ps room
    obtain ⟨v,rv,second⟩ := turnTrace h pt (by rw [cur.pointer]; exact room)
    obtain ⟨next,keep,save,guard⟩ := cur.turn_pair room first second
    have written (a : Word) (hit : Hit s b n a) : Agree u v a := by
      rcases hit with ⟨e,p⟩|⟨e,p⟩
      · exact save (y.trans e) a p
      · exact guard (y.trans e) a p
    have dest : u.pc = if 0 < n then pc 168 else pc 203 := by
      rw [first.next,x,y,BitVec.ult,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt fit]
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    have same : v.pc = u.pc := by rw [second.next,first.next,cur.base,cur.serial]
    cases n with
    | zero =>
      have endpc := dest.trans (if_neg (by decide))
      refine ⟨u,v,lu,rv,endpc,same.trans endpc,first.toHold,second.toHold,next,keep,(fun _ hj pos _ => Series.zero first hj pos y),serialZero first y,?_⟩
      intro k hk
      rw [show k = 0 by omega]
      exact written
    | succ n =>
      have step := dest.trans (if_pos (by omega))
      obtain ⟨i,j,call,read,linkRad⟩ := linksTrace h (first.port l) (second.port r) step (same.trans step)
        next.common next.serial next.value (by
          rw [first.serial,y]
          change DeepSerial (w _ - w 256)
          rw [w,w,bv_ofNat_sub (by omega) fit,
            show b+256*(n+1)-256 = b+256*n by omega]
          exact deep n (by omega))
      have li := first.toHold.trans call.l.toHold
      have rj := second.toHold.trans call.r.toHold
      have front := next.move call.l.toHold call.r.toHold call.value
        (call.r.base.trans (next.base.trans call.l.base.symm)) (call.r.tag.trans call.l.tag.symm)
      have serial : i.getReg .x28 = w (b+256*n) := by
        rw [call.l.tag,first.serial,y]
        change w _ - w 256 = _
        rw [w,w,bv_ofNat_sub (by omega) fit]
        congr 1
      obtain ⟨z,q,out⟩ := ih n (by omega) front call.l.next call.r.next (li.port l) (rj.port r)
        (by rw [li.reg .x30 (by decide)]; exact room) (by omega)
        (call.l.base.trans (first.base.trans x)) serial (fun k hk => deep k (by omega))
      have across : Retain u v i j := fun a ha eq =>
        (call.other a ha).trans (Eq.trans eq (call.frame a ha).symm)
      have tail := across.trans out.keep
      have left := (lu.trans call.left).trans out.left
      have right := (rv.trans call.right).trans out.right
      rw [show 0+1+n = n+1 by omega] at left right
      have log (m : ℕ) (hm : m ≤ 45) (pos : s.getReg .x30 = slot m)
          (pad : s.getMem 4112 = 0) : Series h s z b (n+1) m := by
        exact Series.succ first hm pos y fit call.l call.frame
          (read ((first.mem _ (by decide)).trans pad))
          (out.log m hm ((li.reg .x30 (by decide)).trans pos) ((li.mem _ (by decide)).trans pad))
      refine ⟨z,q,left.weaken (by omega),right.weaken (by omega),out.pc,out.other,
        li.trans out.l,rj.trans out.r,out.current,keep.trans tail,log,
        serialSucc first y li call.frame (fun j => linkRad j n) out.bounded,?_⟩
      intro k hk a hit
      by_cases last : k = n+1
      · subst k
        exact tail a (hit.large room) (written a hit)
      · exact out.written k (by omega) a (hit.move li)

private structure RecordedAdvanced (h : Hash) (d j i n : ℕ) (s t u v : MachineState) : Prop where
  left : FixedStamp h s u (1+n) (70+37*n)
  right : FixedStamp h t v (1+n) (70+37*n)
  pc : u.pc = if i+1 < width d j then RingRows.pc 91 else RingRows.pc 209
  other : v.pc = if i+1 < width d j then RingRows.pc 91 else RingRows.pc 209
  l : Site d j (i+1) n u
  r : Site d j (i+1) n v
  frame : Frame s u
  frame' : Frame t v
  eq : Aligned d j u v
  keep : Retain s t u v
  want : u.getReg .x29 = s.getReg .x29
  guard : u.getReg .x31 = s.getReg .x31
  radix : v.getReg .x3 = u.getReg .x3
  write : ∀ a, Lane (source (w (buffer j)) i) a → Agree u v a
  log : ColumnWay h d j i n s u
  bounded : ColumnInput d j s → SerialResult s u (initial i j) j n
  hit : ∀ k, k ≤ n → ∀ a, Hit s (initial i j) k a → Agree u v a

private theorem columnTrace (h : Hash) (l : Site d j i n s) (r : Site d j i n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : Aligned d j s t)
    (hi : i < width d j) (hj : j ≤ 45) (low : 2 ≤ j) : ∃ u v, RecordedAdvanced h d j i n s t u v := by
  obtain ⟨a,c,beg,start,prior,begRad⟩ := launchTrace h l r x y eq hi low hj
  have fit : initial i j + 256*n < 2^64 := by
    have := width_max d j
    have := l.bound
    unfold initial
    omega
  obtain ⟨e,f,run⟩ := chainTrace h beg.cur beg.pc beg.other (beg.l.port l.port) (beg.r.port r.port)
    (path_room (l.keep beg.l) hj) fit beg.base beg.serial
    (fun k hk => deepRange (lt_of_lt_of_le hi (width_max d j)) low hj (hk.trans l.bound))
  have ll := beg.l.trans run.l
  have rr := beg.r.trans run.r
  obtain ⟨lu,pu,site,frame⟩ := savingTrace h run.pc (l.keep ll) hi
  obtain ⟨rv,pv,other,frame'⟩ := savingTrace h run.other (r.keep rr) hi
  obtain ⟨keep,write⟩ := saved (l.keep ll) (r.keep rr) run.current.value
  have allKeep := (beg.keep.trans run.keep).trans keep
  have raw : ColumnWay h d j i n s (save.res.toState e) := by
    refine ⟨l,ll.mem.trans frame,ll.reg .x29 (by decide),ll.reg .x31 (by decide),?_,
      a,e,start,beg.l,run.l,rfl,fun pad => run.log j hj (l.keep beg.l).path
        ((beg.l.mem _ (by decide)).trans pad)⟩
    intro cond
    exact (run.bounded j hj (l.keep beg.l).path
      (by rw [beg.l.reg .x29 (by decide)]; exact fun top => cond.skip top i hi) (begRad cond)).radix
  refine ⟨_,_,((beg.left.trans run.left).trans lu).weaken (by omega),
    ((beg.right.trans run.right).trans rv).weaken (by omega),pu,pv,site,other,
    ll.mem.trans frame,rr.mem.trans frame',?_,allKeep,ll.reg .x29 (by decide),
    ll.reg .x31 (by decide),run.current.value.radix,write,raw,?_,?_⟩
  · refine ⟨run.current.common.move frame frame',run.current.want,run.current.guard,?_⟩
    intro z
    have zero : s.getReg .x31 = 0 := (ll.reg .x31 (by decide)).symm.trans z
    exact ⟨run.current.value.radix, (eq.child zero).2.move allKeep (buffer_ok _) (width_max _ _)⟩
  · intro cond
    have serial := run.bounded j hj (l.keep beg.l).path
      (by rw [beg.l.reg .x29 (by decide)]; exact fun top => cond.skip top i hi) (begRad cond)
    have last := saveBounds (l.keep ll) hi
    refine ⟨serial.radix,(prior.trans serial.keep).trans last,?_,?_⟩
    · intro m hm hit
      exact last _ (by omega) (serial.path m hm (hit.trans (beg.l.reg .x29 (by decide)).symm))
    · intro m hm hit
      exact last _ (by decide) (serial.guard m hm (hit.trans (beg.l.reg .x31 (by decide)).symm))
  · intro k hk a hit
    exact keep a (hit.large (path_room l hj)) (run.written k hk a (hit.move beg.l))

private structure RecordedCompleted (h : Hash) (d j i n : ℕ) (s t u v : MachineState) : Prop where
  left : FixedStamp h s u (i*(1+n)) (i*(70+37*n))
  right : FixedStamp h t v (i*(1+n)) (i*(70+37*n))
  pc : u.pc = if i < width d j then RingRows.pc 91 else RingRows.pc 209
  other : v.pc = if i < width d j then RingRows.pc 91 else RingRows.pc 209
  l : Site d j i n u
  r : Site d j i n v
  frame : Frame s u
  frame' : Frame t v
  eq : Aligned d j u v
  keep : Retain s t u v
  want : u.getReg .x29 = s.getReg .x29
  guard : u.getReg .x31 = s.getReg .x31
  radix : 0 < i → v.getReg .x3 = u.getReg .x3
  data : BufferEq (w (buffer j)) i u v
  empty : i = 0 → u = s
  log : Line h d j n s i u
  bounded : ColumnInput d j s → ColumnsBound s u i j n
  hit : ∀ c, c < i → ∀ k, k ≤ n → ∀ a, Hit s (initial c j) k a → Agree u v a

private theorem columnsTrace (h : Hash) (l : Site d j 0 n s) (r : Site d j 0 n t)
    (x : s.pc = pc 91) (y : t.pc = pc 91) (eq : Aligned d j s t)
    (hj : j ≤ 45) (low : 2 ≤ j) (hi : i ≤ width d j) : ∃ u v, RecordedCompleted h d j i n s t u v := by
  induction i with
  | zero =>
    refine ⟨s,t,?_,?_,?_,?_,l,r,fun _ _ => rfl,fun _ _ => rfl,eq,fun _ _ e => e,
      rfl,rfl,fun z => False.elim (by omega),fun c hc => False.elim (by omega),
      (fun _ => rfl),.zero,(fun _ => columnsZero s j n),fun c hc => False.elim (by omega)⟩
    · simpa only [Nat.zero_mul] using FixedStamp.refl h s
    · simpa only [Nat.zero_mul] using FixedStamp.refl h t
    · rw [if_pos (width_pos d j),x]
    · rw [if_pos (width_pos d j),y]
  | succ i ih =>
    have lt : i < width d j := hi
    obtain ⟨u,v,prev⟩ := ih lt.le
    obtain ⟨a,b,next⟩ := columnTrace h prev.l prev.r (prev.pc.trans (if_pos lt))
      (prev.other.trans (if_pos lt)) prev.eq lt hj low
    refine ⟨a,b,?_,?_,next.pc,next.other,next.l,next.r,prev.frame.trans next.frame,
      prev.frame'.trans next.frame',next.eq,prev.keep.trans next.keep,
      next.want.trans prev.want,next.guard.trans prev.guard,fun _ => next.radix,?_,fun h => False.elim (by omega),.succ prev.log next.log,?_,?_⟩
    · rw [Nat.succ_mul,Nat.succ_mul]
      exact prev.left.trans next.left
    · rw [Nat.succ_mul,Nat.succ_mul]
      exact prev.right.trans next.right
    · intro c hc
      by_cases last : c = i
      · subst c
        exact next.write
      · exact prev.data.move next.keep (buffer_ok _) (lt.le.trans (width_max d j)) c (by omega)
    · intro cond
      have old := prev.bounded cond
      have input : ColumnInput d j u := by
        refine ⟨?_,by rw [prev.guard]; exact cond.seed,by rw [prev.want]; exact cond.skip⟩
        intro zero
        by_cases pos : 0 < i
        · exact old.radix pos
        · have ix : i = 0 := by omega
          have same := prev.empty ix
          rw [same] at zero ⊢
          exact cond.pair zero
      exact columnsSucc hj old prev.want prev.guard (next.bounded input)
    · intro c hc k hk z hit
      by_cases last : c = i
      · subst c
        apply next.hit k hk z
        rw [Hit,prev.want,prev.guard,prev.l.path,← l.path]
        exact hit
      · exact next.keep z (hit.large (path_room l hj)) (prev.hit c (by omega) k hk z hit)

private structure RecordedFinished (h : Hash) (d j : ℕ) (s t u v : MachineState) : Prop where
  left : FixedStamp h s u (width d (j+1)*(1+degree s (j+1)))
    (allowance 1 (width d (j+1)*(1+degree s (j+1))))
  right : FixedStamp h t v (width d (j+1)*(1+degree s (j+1)))
    (allowance 1 (width d (j+1)*(1+degree s (j+1))))
  pc : u.pc = if 2 ≤ j then RingRows.pc 63 else RingRows.pc 218
  other : v.pc = if 2 ≤ j then RingRows.pc 63 else RingRows.pc 218
  l : Start d j u
  r : Start d j v
  frame : Frame s u
  frame' : Frame t v
  common : Common u v
  keep : Retain s t u v
  ready : ReadyPair d j u v
  log : RowWay h d (j+1) s u
  bounded : RowInput d (j+1) s → RowResult s u (j+1)
  hit : ∀ a, Selected d (j+1) s a → Agree u v a

private theorem rowTrace (h : Hash) (l : Start d (j+1) s) (r : Start d (j+1) t)
    (x : s.pc = pc 63) (y : t.pc = pc 63) (eq : Common s t)
    (ready : ReadyPair d (j+1) s t) (hj : j < 45) (low : 1 ≤ j) :
    ∃ u v, RecordedFinished h d j s t u v := by
  obtain ⟨p,k,a,ka,px,pl,pm,pt⟩ := setup_exact x l hj
  obtain ⟨q,o,c,oc,qy,qr,qm,qt⟩ := setup_exact y r hj
  rw [eq.degree_eq (j := j+1) hj] at qr
  have first := align eq hj ready pt qt pm qm
  obtain ⟨u,v,body⟩ := columnsTrace h pl qr px qy first hj (by omega) le_rfl
  have pu := body.pc.trans (if_neg (lt_irrefl _))
  have pv := body.other.trans (if_neg (lt_irrefl _))
  obtain ⟨e,eu,pe,re,me⟩ := finish pu hj body.l
  obtain ⟨f,fv,pf,rf,mf⟩ := finish pv hj body.r
  have left := ((FixedStamp.steps h a (by rw [x];decide) (by rw [x];decide) (by omega) (fun a _ => congrFun pm a)).trans
    body.left).trans (FixedStamp.steps h eu (by rw [pu];decide) (by rw [pu];decide) (by decide) (fun a _ => congrFun me a))
  have right := ((FixedStamp.steps h c (by rw [y];decide) (by rw [y];decide) (by omega) (fun a _ => congrFun qm a)).trans
    body.right).trans (FixedStamp.steps h fv (by rw [pv];decide) (by rw [pv];decide) (by decide) (fun a _ => congrFun mf a))
  rw [Nat.zero_add,Nat.add_zero] at left right
  have fl : Frame s e := (Frame.trans (fun a _ => congrFun pm a) body.frame).trans
    (fun a _ => congrFun me a)
  have fr : Frame t f := (Frame.trans (fun a _ => congrFun qm a) body.frame').trans
    (fun a _ => congrFun mf a)
  have last : Retain u v e f := kept me mf
  have raw : RowWay h d (j+1) s e :=
    ⟨fl,p,u,pm,pt,me,body.log,fun input =>
      rowBounds input (by omega) hj pt pm me (swap_radix pu eu)
        (body.bounded (input.setup pt))⟩
  refine ⟨e,f,left.weaken (one_row (width_max _ _) ka),right.weaken (one_row (width_max _ _) oc),
    pe,pf,re,rf,fl,fr,eq.move fl fr,((kept pm qm).trans body.keep).trans last,?_,raw,?_,?_⟩
  · intro _
    exact ⟨(swap_radix pv fv).trans ((body.radix (width_pos _ _)).trans (swap_radix pu eu).symm),
      body.data.move last (buffer_ok _) (width_max _ _)⟩
  · intro input
    exact rowBounds input (by omega) hj pt pm me (swap_radix pu eu)
      (body.bounded (input.setup pt))
  · rintro z ⟨i,hi,m,hm,hit⟩
    have matchAt : Hit p (initial i (j+1)) m z := by
      rw [Hit,pt.want,pt.guard,pl.path]
      rcases hit with h|⟨e',tag,lane⟩
      · exact .inl h
      · exact .inr ⟨tag.trans (if_pos e').symm,lane⟩
    exact last z (matchAt.large (path_room pl hj)) (body.hit i hi m hm z matchAt)

private structure RecordedDescended (h : Hash) (d k : ℕ) (s t u v : MachineState) : Prop where
  left : FixedStamp h s u (blocks s d k) (allowance k (blocks s d k))
  right : FixedStamp h t v (blocks s d k) (allowance k (blocks s d k))
  pc : u.pc = RingRows.pc 218
  other : v.pc = RingRows.pc 218
  l : Start d 1 u
  r : Start d 1 v
  frame : Frame s u
  frame' : Frame t v
  common : Common u v
  keep : Retain s t u v
  data : BufferEq (w (buffer 2)) (width d 2) u v
  log : DescentLog h d k s u
  bounded : RowInput d (k+1) s → RangeResult s u k
  hit : ∀ j, 2 ≤ j → j ≤ k+1 → ∀ a, Selected d j s a → Agree u v a

private theorem descendTrace (h : Hash) (k : ℕ) (hk : k ≤ 44) (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, RecordedDescended h d k s t u v := by
  induction k generalizing s t with
  | zero =>
    rw [if_neg (by decide)] at x y
    exact ⟨s,t,FixedStamp.refl h s,FixedStamp.refl h t,x,y,l,r,fun _ _ => rfl,fun _ _ => rfl,
      eq,fun _ _ e => e,(ready (by decide)).2,.done,(fun _ => rangeZero s),fun j hj lt => False.elim (by omega)⟩
  | succ k ih =>
    rw [if_pos (by omega)] at x y
    obtain ⟨u,v,first⟩ := rowTrace h l r x y eq ready (by omega) (by omega)
    obtain ⟨p,q,last⟩ := ih (by omega) first.l first.r first.pc first.other first.common first.ready
    have left := first.left.trans last.left
    have right := first.right.trans last.right
    rw [first.frame.blocks_eq k (by omega)] at left right
    refine ⟨p,q,?_,?_,last.pc,last.other,last.l,last.r,first.frame.trans last.frame,
      first.frame'.trans last.frame',last.common,first.keep.trans last.keep,last.data,.step first.log last.log,?_,?_⟩
    · rw [blocks]
      exact left.weaken (by unfold allowance;omega)
    · rw [blocks]
      exact right.weaken (by unfold allowance;omega)
    · intro input
      have row := first.bounded input
      exact rangeSucc hk row (last.bounded
        ⟨input.ok.move first.frame,input.last.move first.frame,fun _ => row.radix⟩)
    · intro j hj le z sel
      by_cases top : j = k+1+1
      · subst j
        exact last.keep z (sel.large (by omega)) (first.hit z sel)
      · exact last.hit j hj (by omega) z (sel.move (by omega) first.frame)

theorem descendFixed (h : Hash) (k : ℕ) (hk : k ≤ 44)
    (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Descended h d k s t u v ∧
      FixedStamp h s u (blocks s d k) (allowance k (blocks s d k)) ∧
      FixedStamp h t v (blocks s d k) (allowance k (blocks s d k)) ∧
      (RowInput d (k+1) s → RangeResult s u k) ∧ DescentLog h d k s u := by
  obtain ⟨u,v,both⟩ := descendTrace h k hk l r x y eq ready
  exact ⟨u,v,⟨both.left.original.bill,both.right.original.bill,both.pc,both.other,both.l,both.r,
    both.frame,both.frame',both.common,both.keep,both.data,both.hit⟩,both.left,both.right,both.bounded,both.log⟩

theorem descendLogged (h : Hash) (k : ℕ) (hk : k ≤ 44)
    (l : Start d (k+1) s) (r : Start d (k+1) t)
    (x : s.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (y : t.pc = if 2 ≤ k+1 then pc 63 else pc 218)
    (eq : Common s t) (ready : ReadyPair d (k+1) s t) :
    ∃ u v, Descended h d k s t u v ∧
      Stamped h s u (blocks s d k) (allowance k (blocks s d k)) ∧
      Stamped h t v (blocks s d k) (allowance k (blocks s d k)) ∧
      (RowInput d (k+1) s → RangeResult s u k) ∧ DescentLog h d k s u := by
  obtain ⟨u,v,both,left,right,bounded,log⟩ := descendFixed h k hk l r x y eq ready
  exact ⟨u,v,both,left.original,right.original,bounded,log⟩

#print axioms descendFixed
#print axioms seedsTrace
#print axioms pairsTrace
#print axioms linksTrace
#print axioms RecordedBoth.kept
#print axioms turnTrace
#print axioms savingTrace
#print axioms begin_columnTrace
#print axioms launchTrace
#print axioms chainTrace
#print axioms columnTrace
#print axioms columnsTrace
#print axioms rowTrace
#print axioms descendTrace
#print axioms descendLogged
end Alias29.U2752.Signer.Scan.RingRows.Twin
