import SignOwnerSeekFunds

namespace Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (word Span loc Kept)
open Uniform2752.JoinLabel (divisor)
open Lazy (frame_nat frame_span)
set_option autoImplicit false

variable {h : Height} {s t u : MachineState} {i j k n m r cap : Nat} {c : Nat → Nat}
variable {d e : Nat → Nat} {q : Hash} {v w : MachineState} {a b : Nat}
open Lazy (source peer count)
open Attached.Route (WalkFrame OwnerInputs)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

structure Pending (s : MachineState) (c : Nat → Nat) (j n k : Nat) : Prop where
  drawn : Drawn c j n
  step : (word s (framePtr j) 24).toNat = n
  cursor : word s (framePtr j) 28 = Lazy.partner s j n k
  seen : k ≤ count n

inductive Phase (s : MachineState) (c : Nat → Nat) (j : Nat) : Prop
  | fresh {n : Nat} : Waiting s c j n → Phase s c j
  | saved {n k : Nat} : Pending s c j n k → Phase s c j

theorem Phase.move (p : Phase s c j) (lt : j < 64)
    (control : t.getMem (framePtr j+24) = s.getMem (framePtr j+24))
    (base : ∀ i, i < 128 → TopSeek.first t (framePtr i) = TopSeek.first s (framePtr i))
    (children : ∀ i, i = 2*j ∨ i = 2*j+1 → d i = c i) : Phase t d j := by
  have step : word t (framePtr j) 24 = word s (framePtr j) 24 := by
    rw [word,word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,control]
  have cursor : word t (framePtr j) 28 = word s (framePtr j) 28 := by
    rw [word,word,show alignToDword (BitVec.ofNat 64 28) = 24 from rfl,control]
  have left (n : Nat) : d (source j n) = c (source j n) := children _ (by unfold source; omega)
  have right (n : Nat) : d (peer j n) = c (peer j n) := children _ (by unfold peer; omega)
  cases p with
  | @fresh n x =>
    exact .fresh (n := n) ⟨by rw [step,x.step],cursor.trans x.cursor,(left n).trans x.fromCount,
      (right n).trans x.otherCount⟩
  | @saved n k x =>
    refine .saved (n := n) (k := k) ⟨⟨(left n).trans x.drawn.fromCount,
      (right n).trans x.drawn.otherCount⟩,by rw [step,x.step],?_,x.seen⟩
    rw [cursor,x.cursor,Lazy.partner,Lazy.partner,Lazy.record,Lazy.record,base _ (by unfold peer; omega)]

theorem Phase.change (p : Phase s c i) (lt : i < 64) (bound : j < 128)
    (ne : i ≠ j) (f : Lazy.Change s t j) : Phase t c i := by
  refine p.move lt (f.mem _ ?_) (fun _ hi => f.first bound hi) (fun _ _ => rfl)
  intro eq
  have x := frame_nat (j := i) (by omega)
  have y := frame_nat bound
  have off : (24:Word).toNat = 24 := rfl
  have same := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add_of_lt (by omega),BitVec.toNat_add_of_lt (by omega)] at same
  omega

theorem Phase.append (p : Phase s c i) (lt : i < 64) (ne : i ≠ j)
    (other : i ≠ j/2) (f : Update s t j 1) : Phase t (bump c j 1) i := by
  refine p.move lt (f.untouched (by omega) ne.symm) (fun _ hi => f.first hi) ?_
  intro k hk
  rw [bump,if_neg (by omega)]

/-- All inner frames except the caller have a valid phase. Zero as
caller means the whole tree is ready for a seek. -/
structure Prepared (h : Height) (s : MachineState) (c : Nat → Nat) (caller : Nat) : Prop where
  active : Active h s c
  params : Menu.Parameters s
  phase : ∀ i, 1 ≤ i → i < h.count → i ≠ caller → Phase s c i

theorem initial (e : Installed h t) (a : Menu.AtSeek h s t) : Prepared h t (fun _ => 0) 0 := by
  obtain ⟨v,wait⟩ := start e a
  exact ⟨v,a.parameters,fun i lo hi _ => .fresh (wait i lo hi)⟩

theorem Prepared.kept (v : Prepared h s c j) (f : Kept s t) : Prepared h t c j := by
  have := width h
  refine ⟨v.active.kept f,v.params.keep (fun _ _ => congrFun f.mem _) (congrFun f.mem _),?_⟩
  intro i lo hi ne
  refine (v.phase i lo hi ne).move (by omega) (congrFun f.mem _) ?_ (fun _ _ => rfl)
  intro x _
  rw [TopSeek.first,TopSeek.first,MachineState.getMem,MachineState.getMem,f.mem]

theorem Prepared.except (v : Prepared h s c 0) (j : Nat) : Prepared h s c j :=
  ⟨v.active,v.params,fun i lo hi _ => v.phase i lo hi (by omega)⟩

theorem Prepared.restore (v : Prepared h s c j) (p : Phase s c j) : Prepared h s c 0 := by
  refine ⟨v.active,v.params,?_⟩
  intro i lo hi _
  by_cases eq : i = j
  · exact eq.symm ▸ p
  exact v.phase i lo hi eq

theorem Prepared.scan (v : Prepared h s c j) (x : Scanned h s t c j n k r) : Prepared h t c j := by
  have high := width h
  have bound : j < 128 := by have := x.row.high; omega
  have stay := x.result.change.inputs bound
  exact ⟨x.after,v.params.keep (fun a ha => stay a (by omega)) (stay _ (by decide)),
    fun i lo hi ne => (v.phase i lo hi ne).change (by omega) bound ne x.result.change⟩

theorem Prepared.menu (v : Prepared h s c 0) (leaf : h.count ≤ j)
    (x : Served h q s u t c j) : Prepared h t (bump c j 1) (j/2) := by
  have := width h
  exact ⟨x.active,x.params,fun i lo hi ne =>
    (v.phase i lo hi (by omega)).append (by omega) (by omega) ne x.update⟩

theorem Prepared.insert (v : Prepared h s c j) (x : Appended h q s t c j n k r)
    (draw : Drawn (bump c j 1) j n) : Prepared h t (bump c j 1) (j/2) := by
  have := width h
  have stay := x.outside.inputs
  refine ⟨x.active,v.params.keep (fun a ha => stay a (by omega)) (stay _ (by decide)),?_⟩
  intro i lo hi ne
  by_cases eq : i = j
  · subst i
    exact .saved ⟨draw,x.next.step,x.saved,x.next.seen⟩
  exact (v.phase i lo hi eq).append (by omega) eq ne x.update

structure Cell (s t : MachineState) (c d : Nat → Nat) (i : Nat) : Prop where
  count : d i = c i
  state : t.getMem (framePtr i+24) = s.getMem (framePtr i+24)
  finish : endAt t i = endAt s i
  limit : limitAt t i = limitAt s i

theorem Cell.trans (x : Cell s t c d i) (y : Cell t u d e i) : Cell s u c e i :=
  ⟨y.count.trans x.count,y.state.trans x.state,y.finish.trans x.finish,y.limit.trans x.limit⟩

theorem Cell.step (x : Cell s t c d i) (a : (word s (framePtr i) 24).toNat = n) :
    (word t (framePtr i) 24).toNat = n := by
  rw [word,show alignToDword (BitVec.ofNat 64 24) = 24 from rfl,x.state]
  exact a

theorem Cell.room (x : Cell s t c d i) (a : endAt s i < limitAt s i) :
    endAt t i < limitAt t i := by rw [x.finish,x.limit]; exact a

def Earlier (s t : MachineState) (c d : Nat → Nat) (j : Nat) :=
  ∀ i, i < 128 → i < 2*j → i ≠ j → Cell s t c d i

theorem Earlier.trans (x : Earlier s t c d j) (y : Earlier t u d e j) : Earlier s u c e j :=
  fun i lt hi ne => (x i lt hi ne).trans (y i lt hi ne)

theorem Earlier.kept (f : Kept s t) : Earlier s t c c j := by
  intro i _ _ _
  refine ⟨rfl,congrFun f.mem _,?_,?_⟩
  · simp only [endAt,word,MachineState.getMem,f.mem]
  · simp only [limitAt,word,MachineState.getMem,f.mem]

theorem Earlier.append (f : Update s t j a) : Earlier s t c (bump c j a) j := by
  intro i lt _ ne
  refine ⟨by rw [bump,if_neg ne],f.untouched lt ne.symm,?_,?_⟩
  · rw [f.length lt,if_neg ne,Nat.mul_zero,Nat.add_zero]
  · exact congrArg BitVec.toNat (f.field lt 8 (by decide))

theorem Earlier.scan (f : Lazy.Change s t j) (lt : j < 128) : Earlier s t c c j := by
  have head := f.mem (framePtr j) (by simp)
  have update : Update s t j 0 := by
    refine ⟨lt,?_,?_,fun x _ _ _ ne => f.mem x ne⟩
    · rw [TopSeek.first,TopSeek.first,head]
    · rw [endAt,endAt,word,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,
        BitVec.add_zero,head,Nat.mul_zero,Nat.add_zero]
  have same : bump c j 0 = c := by funext i; simp [bump]
  have result := Earlier.append (c := c) update
  rw [same] at result
  exact result

theorem Earlier.lower (x : Earlier s t c d (source j n)) : Earlier s t c d j := by
  intro i lt hi ne
  exact x i lt (by unfold source; omega) (by unfold source; omega)

theorem Earlier.parent (x : Earlier s t c d (source j n)) (lo : 1 ≤ j) (hi : j < 64) :
    Cell s t c d j :=
  x _ (by omega) (by unfold source; omega) (by unfold source; omega)

theorem Earlier.draw (x : Earlier s t c d (source j n)) (lo : 1 ≤ j) (hi : j < 64)
    (a : Waiting s c j n) (added : d (source j n) = c (source j n)+1) : Drawn d j n := by
  have other := x (peer j n) (by unfold peer; omega) (by unfold source peer; omega)
    (by unfold source peer; omega)
  exact ⟨by rw [added,a.fromCount],other.count.trans a.otherCount⟩

structure Path (h : Height) (q : Hash) (s t : MachineState) : Prop where
  paid : ∃ b, MenuMiss.Path q s t b ∧ remaining h t + b ≤ remaining h s
  inputs : OwnerInputs s t
  walk : ∀ {A : Word → Prop}, (∀ x, A x → Retained x) → WalkFrame A s t
  control : ∀ x : Word, 0x100000 ≤ x.toNat → x.toNat < 0x101000 → t.getMem x = s.getMem x

theorem Path.debit (a : Path h q s t) : remaining h t ≤ remaining h s := by
  obtain ⟨_,_,_⟩ := a.paid
  omega

theorem Path.trans (x : Path h q s t) (y : Path h q t u) : Path h q s u := by
  obtain ⟨b,p,hb⟩ := x.paid
  obtain ⟨z,r,hz⟩ := y.paid
  exact ⟨⟨b+z,p.trans r,by omega⟩,x.inputs.trans y.inputs,
    fun a => (x.walk a).trans (y.walk a),fun i lo hi =>
      (y.control i lo hi).trans (x.control i lo hi)⟩

theorem Path.steps (x : Steps image s a b t) (f : Kept s t) : Path h q s t :=
  ⟨⟨0,.steps x,(kept h f).le⟩,fun i _ => congrFun f.mem i,
    fun _ => WalkFrame.kept f,fun i _ _ => congrFun f.mem i⟩

theorem Path.scan (x : Steps image s a b t) (f : Scanned h s t c j n k r) : Path h q s t := by
  have lt : j < 128 := by have := f.row.high; omega
  have z := f.result.change
  exact ⟨⟨0,.steps x,(changed h z lt).le⟩,z.inputs lt,fun support => z.frame lt support,
    fun i _ hi => z.outside lt i (.inl hi)⟩

theorem Path.menu (v : Active h s c) (leaf : h.count ≤ j) (hi : j < 2*h.count)
    (x : Served h q s u t c j) (room : endAt s j < limitAt s j) : Path h q s t := by
  have price := Menu.price_cases (OwnerMenu.args s (baseAt j) (beginAt s j) (c j)) s
  have bill := charge_tip v leaf hi x room
  refine ⟨⟨_,x.path,by omega⟩,x.inputs,fun support => menu_walk x.entry x.result support,?_⟩
  intro i lo lt
  exact menu_keep x.entry x.result i lo (by omega) (by have := x.entry.frame_lo; omega)

theorem Path.insert (lo : 1 ≤ j) (hi : j < h.count) (x : Appended h q s t c j n k r) :
    Path h q s t :=
  ⟨⟨1,⟨_,x.path.segment⟩,(charge_hit lo hi x).le⟩,x.outside.inputs,
    fun support => x.walk support,fun i lo hi => x.outside i (by omega)⟩

structure Request (h : Height) (s : MachineState) (c : Nat → Nat) (j : Nat) : Prop where
  ready : Prepared h s c 0
  lo : 1 < j
  hi : j < 2*h.count
  pc : s.pc = h.seek
  ptr : s.getReg .x4 = framePtr j

inductive Below : Nat → Nat → Prop
  | here (j : Nat) : Below j j
  | child {j i n : Nat} : Below (source j n) i → Below j i

theorem Below.le (p : Below j i) : j ≤ i := by
  induction p with
  | here => omega
  | child _ ih => unfold source at ih; omega

structure Saturated (h : Height) (t : MachineState) (d : Nat → Nat) (i : Nat) : Prop where
  ready : Prepared h t d 0
  lo : 1 < i
  hi : i < 2*h.count
  pc : t.pc = loc h.seek 150
  ptr : t.getReg .x4 = framePtr i
  full : endAt t i = limitAt t i

structure Returned (h : Height) (t : MachineState) (d : Nat → Nat) (j : Nat) : Prop where
  ready : Prepared h t d (j/2)
  pc : t.pc = loc h.seek 18
  ptr : t.getReg .x4 = framePtr j

structure Result (h : Height) (q : Hash) (s t : MachineState) (c d : Nat → Nat)
    (j : Nat) : Prop where
  path : Path h q s t
  earlier : Earlier s t c d j
  exit : (∃ i, Below j i ∧ Saturated h t d i) ∨
    (Returned h t d j ∧ d j = c j + 1 ∧ remaining h t < remaining h s)

def Solved (h : Height) (q : Hash) (s : MachineState) (c : Nat → Nat) (j : Nat) :=
  ∃ t d, Result h q s t c d j

structure Prefix (h : Height) (q : Hash) (s t : MachineState) (c d : Nat → Nat)
    (j : Nat) : Prop where
  path : Path h q s t
  earlier : Earlier s t c d j
  same : d j = c j

theorem Prefix.steps (x : Steps image s a b t) (f : Kept s t) : Prefix h q s t c c j :=
  ⟨.steps x f,.kept f,rfl⟩

theorem Prefix.refl : Prefix h q s s c c j := .steps (.refl _) ⟨fun _ _ => rfl,rfl⟩

theorem Prefix.scan (x : Steps image s a b t) (f : Scanned h s t c j n k r) :
    Prefix h q s t c c j :=
  ⟨.scan x f,.scan f.result.change (by have := f.row.high; omega),rfl⟩

theorem Prefix.trans (x : Prefix h q s t c d j) (y : Prefix h q t u d e j) :
    Prefix h q s u c e j :=
  ⟨x.path.trans y.path,x.earlier.trans y.earlier,y.same.trans x.same⟩

theorem Prefix.finish (x : Prefix h q s t c d j) (y : Solved h q t d j) :
    Solved h q s c j := by
  obtain ⟨u,e,z⟩ := y
  refine ⟨u,e,x.path.trans z.path,x.earlier.trans z.earlier,?_⟩
  rcases z.exit with stop | ⟨back,add,less⟩
  · exact .inl stop
  exact .inr ⟨back,by rw [add,x.same],lt_of_lt_of_le less x.path.debit⟩

theorem Request.full (r : Request h s c j) (q : Hash) (done : limitAt s j ≤ endAt s j) :
    Solved h q s c j := by
  obtain ⟨t,run,here,ptr,f,_,eq⟩ := r.ready.active.full r.lo r.hi r.pc r.ptr done
  exact ⟨_,_,.steps run f,.kept f,.inl ⟨_,.here _,r.ready.kept f,r.lo,r.hi,here,ptr,eq⟩⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.Heap.Seek
