import SignMenuRun2752

/-! Preservation of all live menu records through cold fills.
The fixed reference supplies the normalized row-two inputs and
the ROM coordinates. A quarter only owns the low link word.
An occupied half requires both quarters to be live. -/
namespace Alias29.U2752.Signer.ReaderMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open MenuChain (Triple load walk absorb pairTag Ready Done)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

inductive Key where
  | quarter (o : Fin 64) (i j : Fin 2) (n : Fin 5)
  | half (o : Fin 64) (i : Fin 2) (k : Fin 25)

  deriving DecidableEq

def index : Key → ℕ
  | .quarter o i j n => 128*o.val + 5*(2*i.val+j.val)+n.val
  | .half o i k => 128*o.val + 20+25*i.val+k.val

def ptr (k : Key) : Word := BitVec.ofNat 64 (0x80000 + 64*index k)

theorem quarter_ptr (o i j n) :
    ptr (.quarter o i j n) = MenuMiss.quarter o.val i.val j.val n.val := by
  simp only [ptr,index,MenuMiss.quarter,MenuMiss.menu,MenuMiss.w]
  congr 1
  omega

theorem half_ptr (o i k) :
    ptr (.half o i k) = MenuMiss.half o.val i.val k.val := by
  simp only [ptr,index,MenuMiss.half,MenuMiss.menu,MenuMiss.w]
  congr 1
  omega

theorem index_inj : Function.Injective index := by
  intro a b eq
  cases a <;> cases b <;> simp only [index] at eq
  · rename_i o i j n b c d e
    have ho : o.val = b.val := by omega
    have hi : i.val = c.val := by omega
    have hj : j.val = d.val := by omega
    congr 1 <;> apply Fin.ext <;> omega
  · rename_i o i j n b c d
    have ho : o.val = b.val := by omega
    omega
  · rename_i o i n b c d e
    have ho : o.val = b.val := by omega
    omega
  · rename_i o i n b c d
    have ho : o.val = b.val := by omega
    have hi : i.val = c.val := by omega
    congr 1 <;> apply Fin.ext <;> omega

theorem address (k : Key) :
    (ptr k).toNat = 0x80000 + 64*index k ∧ (ptr k).toNat+64 ≤ 0x100000 := by
  have small : index k < 8192 := by cases k <;> simp only [index] <;> omega
  rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,by omega⟩

structure Ref where
  q : Hash
  hdr : Word
  degree : Fin 2 → Fin 8
  coord : Fin 25 → Fin 2 → Fin 5
  row : Fin 64 → Fin 2 → Fin 2 → Triple × Triple

def child (F : Ref) (o : Fin 64) (i : Fin 2) (k : Fin 25) (j : Fin 2) :=
  Key.quarter o i j (F.coord k j)

def base : Key → ℕ
  | .quarter o i j _ => MenuMiss.serial o.val i.val j.val
  | .half o i _ => MenuMiss.parent o.val i.val

def tag : Key → ℕ
  | .quarter _ _ _ n => n.val
  | .half .. => 0

def degree (F : Ref) : Key → ℕ
  | .quarter .. => (F.degree 1).val
  | .half .. => (F.degree 0).val

def chain (F : Ref) (k : Key) (xy : Triple × Triple) :=
  walk F.q F.hdr (base k) (degree F k) 7
    (absorb F.q F.hdr (pairTag (base k) (tag k)) xy.1 xy.2)

def endpoint (F : Ref) (o : Fin 64) (i : Fin 2) (k : Fin 25) (j : Fin 2) :=
  (chain F (child F o i k j) (F.row o i j)).1

def inputs (F : Ref) : Key → Triple × Triple
  | .quarter o i j _ => F.row o i j
  | .half o i k => (endpoint F o i k 0,endpoint F o i k 1)

def expected (F : Ref) (k : Key) := chain F k (inputs F k)

def links (F : Ref) (x : Word) : Key → Prop
  | .quarter _ _ _ n => extractWord32 x 0 = BitVec.ofNat 32 n.val
  | .half o i k => ∀ j : Fin 2,
      extractWord32 x j.val = (ptr (child F o i k j)).truncate 32

structure View where
  flag : Word
  root : Triple
  mark : Triple
  link : Word

def read (s : MachineState) (k : Key) : View :=
  ⟨s.getMem (ptr k+56),load s (ptr k),load s (ptr k+24),s.getMem (ptr k+48)⟩

def Exact (F : Ref) (k : Key) (v : View) : Prop :=
  v.flag = 131 ∧ v.root = (expected F k).1 ∧ v.mark = (expected F k).2 ∧
  links F v.link k

def deps (F : Ref) (s : MachineState) : Key → Prop
  | .quarter .. => True
  | .half o i k => ∀ j, (read s (child F o i k j)).flag = 131

def ValidCache (F : Ref) (s : MachineState) : Prop :=
  ∀ k, (read s k).flag = 0 ∨ Exact F k (read s k) ∧ deps F s k

def Extends (s t : MachineState) : Prop :=
  ∀ k, (read s k).flag = 131 → read t k = read s k

variable {F : Ref} {s t u a : MachineState} {k : Key}

theorem empty (F : Ref) (clear : ∀ k, (read s k).flag = 0) : ValidCache F s :=
  fun k => Or.inl (clear k)

theorem hit (v : ValidCache F s) (live : (read s k).flag ≠ 0) :
    Exact F k (read s k) ∧ deps F s k :=
  (v k).resolve_left live

theorem Extends.trans (f : Extends s t) (g : Extends t u) : Extends s u := by
  intro j h
  exact (g j (by rw [f j h,h])).trans (f j h)

theorem keep_deps (f : Extends s t) (d : deps F s k) : deps F t k := by
  cases k with
  | quarter => trivial
  | half o i b =>
    intro j
    rw [f _ (d j)]
    exact d j

theorem other {j : Key} {xy : Triple × Triple}
    (done : Done a t F.hdr (ptr k) xy) (ne : j ≠ k) :
    read t j = read a j := by
  have diff : index j ≠ index k := fun e => ne (index_inj e)
  obtain ⟨ej,hj⟩ := address j
  obtain ⟨ek,hk⟩ := address k
  have cell (z : Word) (lo : (ptr j).toNat ≤ z.toNat)
      (hi : z.toNat < (ptr j).toNat+64) : t.getMem z = a.getMem z :=
    done.frame z (.inr (by omega)) (by omega)
  have off (d : Word) (small : d.toNat < 64) :
      t.getMem (ptr j+d) = a.getMem (ptr j+d) := by
    have e : (ptr j+d).toNat = (ptr j).toNat + d.toNat := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    exact cell _ (by omega) (by omega)
  unfold read MenuChain.load
  simp only [BitVec.add_assoc]
  rw [cell (ptr j) le_rfl (by omega),off 56 (by decide),off 8 (by decide),
    off 16 (by decide),off 24 (by decide),off (24+8) (by decide),
    off (24+16) (by decide),off 48 (by decide)]

/-- Between lookup and chain entry only the selected slot may change.
This permits installing links before the flag becomes live. -/
structure Launch (F : Ref) (k : Key) (s a : MachineState) : Prop where
  cold : (read s k).flag = 0
  frame : ∀ j, j ≠ k → read a j = read s j
  link : links F (a.getMem (ptr k+48)) k
  ready : Ready a F.hdr (base k) (degree F k) (tag k) (ptr k)

theorem preserve (v : ValidCache F s) (l : Launch F k s a)
    (d : deps F s k) (done : Done a t F.hdr (ptr k) (expected F k)) :
    ValidCache F t ∧ Extends s t ∧ Exact F k (read t k) := by
  have eq (j) (ne : j ≠ k) : read t j = read s j :=
    (other done ne).trans (l.frame j ne)
  have ext : Extends s t := by
    intro j live
    apply eq
    intro e
    subst j
    rw [l.cold] at live
    contradiction
  have now : Exact F k (read t k) :=
    ⟨done.flag,done.root,done.mark,by
      change links F (t.getMem (ptr k+48)) k
      rw [done.links]
      exact l.link⟩
  refine ⟨?_,ext,now⟩
  intro j
  by_cases e : j = k
  · subst j
    exact Or.inr ⟨now,keep_deps ext d⟩
  · rw [eq j e]
    rcases v j with z | ⟨old,ds⟩
    · exact Or.inl z
    · exact Or.inr ⟨old,keep_deps ext ds⟩

theorem fill (v : ValidCache F s) (l : Launch F k s a) (d : deps F s k)
    (left : load a (a.getReg .x6) = (inputs F k).1)
    (right : load a (a.getReg .x7) = (inputs F k).2) :
    ∃ t, MenuChain.Path F.q a 243 8 259 t ∧
      Done a t F.hdr (ptr k) (expected F k) ∧ ValidCache F t ∧
      Extends s t ∧ Exact F k (read t k) := by
  obtain ⟨t,path,done⟩ := MenuChain.run F.q l.ready
  have e : MenuChain.spec F.q a F.hdr (base k) (degree F k) (tag k) =
      expected F k := by
    unfold MenuChain.spec
    rw [left,right]
    rfl
  rw [e] at done
  exact ⟨t,path,done,preserve v l d done⟩

structure Ensured (F : Ref) (k : Key) (s t : MachineState) : Prop where
  valid : ValidCache F t
  keeps : Extends s t
  exactSlot : Exact F k (read t k)

theorem warm (v : ValidCache F s) (live : (read s k).flag ≠ 0) :
    Ensured F k s s := ⟨v,fun _ _ => rfl,(hit v live).1⟩

theorem quarter (v : ValidCache F s) {o i j n}
    (l : Launch F (.quarter o i j n) s a)
    (left : load a (a.getReg .x6) = (F.row o i j).1)
    (right : load a (a.getReg .x7) = (F.row o i j).2) :
    ∃ t, MenuChain.Path F.q a 243 8 259 t ∧ Ensured F (.quarter o i j n) s t := by
  obtain ⟨t,path,_,ok,keep,now⟩ := fill v l trivial left right
  exact ⟨t,path,ok,keep,now⟩

theorem after_two {p q : Key} (x : Ensured F p s t) (y : Ensured F q t u) :
    Extends s u ∧ Exact F p (read u p) ∧ Exact F q (read u q) :=
  ⟨x.keeps.trans y.keeps,by rw [y.keeps p x.exactSlot.1]; exact x.exactSlot,y.exactSlot⟩

/-- Inputs come from the two live slots, even when one quarter was
filled before the other and its address had to be reloaded. -/
theorem half {o i b}
    (x : Ensured F (child F o i b 0) s t) (y : Ensured F (child F o i b 1) t u)
    (l : Launch F (.half o i b) u a)
    (left : a.getReg .x6 = ptr (child F o i b 0))
    (right : a.getReg .x7 = ptr (child F o i b 1)) :
    ∃ z, MenuChain.Path F.q a 243 8 259 z ∧ Ensured F (.half o i b) s z := by
  obtain ⟨keep,h0,h1⟩ := after_two x y
  have depsOk : deps F u (.half o i b) := by
    intro j
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl | rfl
    · exact h0.1
    · exact h1.1
  have e0 : load a (a.getReg .x6) = endpoint F o i b 0 := by
    rw [left]
    change (read a (child F o i b 0)).root = _
    rw [l.frame _ (by simp [child])]
    exact h0.2.1
  have e1 : load a (a.getReg .x7) = endpoint F o i b 1 := by
    rw [right]
    change (read a (child F o i b 1)).root = _
    rw [l.frame _ (by simp [child])]
    exact h1.2.1
  obtain ⟨z,path,_,ok,ext,now⟩ := fill y.valid l depsOk e0 e1
  exact ⟨z,path,ok,keep.trans ext,now⟩

open Scan.Stores

def rootWords (pos owner : Word) (x y : Triple) : Nat → Word
  | 0 => (x.hi <<< (40 : Nat)) ||| (y.hi <<< (41 : Nat)) ||| 1280
  | 1 => pos ||| (owner <<< (48 : Nat))
  | 2 => x.lo
  | 3 => x.mid
  | 4 => y.lo
  | 5 => y.mid
  | _ => 0

def rootQuery (pos owner : Word) (x y : Triple) : Query :=
  ShrincsGolfCandidate.S2795.Wire.mkQuery 1 (by decide) (rootWords pos owner x y)

theorem packet (g : Cached.Args) (z : MachineState) (p q : Word) :
    Cached.query z g p q =
      rootQuery (z.getMem 4320) g.owner (load z p) (load z q) := by
  have e : Cached.words z g p q =
      rootWords (z.getMem 4320) g.owner (load z p) (load z q) := by
    funext n
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl
  unfold Cached.query rootQuery
  rw [e]

theorem tip {o l r} {g : Cached.Args} {pos : Word} (entry : MachineState)
    (x : Ensured F (.half o 0 l) s t) (y : Ensured F (.half o 1 r) t u)
    (left : Cached.ptr g entry 0 = ptr (.half o 0 l))
    (right : Cached.ptr g entry 1 = ptr (.half o 1 r))
    (position : u.getMem 4320 = pos) (owner : g.owner = BitVec.ofNat 64 o.val) :
    ValidCache F u ∧ Extends s u ∧
    Menu.rootRequest g entry u = rootQuery pos (BitVec.ofNat 64 o.val)
      (expected F (.half o 0 l)).1 (expected F (.half o 1 r)).1 := by
  obtain ⟨keep,h0,h1⟩ := after_two x y
  refine ⟨y.valid,keep,?_⟩
  rw [Menu.rootRequest,left,right,packet,position,owner]
  exact congrArg₂ (rootQuery pos (BitVec.ofNat 64 o.val)) h0.2.1 h1.2.1

/-- Ordinary stores may write links of a still cold half between
quarter calls. Only flags and live records need to be preserved. -/
structure Quiet (s t : MachineState) : Prop where
  flags : ∀ k, (read t k).flag = (read s k).flag
  keeps : Extends s t

theorem quiet (v : ValidCache F s) (h : Quiet s t) : ValidCache F t := by
  intro j
  rcases v j with cold | ⟨old,d⟩
  · exact Or.inl ((h.flags j).trans cold)
  · exact Or.inr ⟨by rw [h.keeps j old.1]; exact old,keep_deps h.keeps d⟩

theorem Ensured.move (e : Ensured F k s t) (h : Quiet t u) : Ensured F k s u :=
  ⟨quiet e.valid h,e.keeps.trans h.keeps,by
    rw [h.keeps k e.exactSlot.1]
    exact e.exactSlot⟩

theorem Ensured.prepend (e : Ensured F k t u) (h : Quiet s t) : Ensured F k s u :=
  ⟨e.valid,h.keeps.trans e.keeps,e.exactSlot⟩

/-- A trace can interleave keys from different owners. There is no
requirement to fill a predetermined list or to drain a subtree. -/
inductive Requests (F : Ref) : MachineState → List Key → MachineState → Prop where
  | nil (s : MachineState) : Requests F s [] s
  | cons {s t u : MachineState} {k : Key} {ks : List Key} (one : Ensured F k s t) (rest : Requests F t ks u) :
      Requests F s (k::ks) u

theorem requests {ks : List Key} (v : ValidCache F s) (path : Requests F s ks t) :
    ValidCache F t ∧ Extends s t ∧ ∀ j ∈ ks, Exact F j (read t j) := by
  induction path with
  | nil => exact ⟨v,fun _ _ => rfl,by simp⟩
  | cons one _ ih =>
    obtain ⟨ok,keep,slots⟩ := ih one.valid
    refine ⟨ok,one.keeps.trans keep,?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [keep _ one.exactSlot.1]
      exact one.exactSlot
    · exact slots j tail

#print axioms quarter_ptr
#print axioms half_ptr
#print axioms index_inj
#print axioms address
#print axioms empty
#print axioms hit
#print axioms Extends.trans
#print axioms keep_deps
#print axioms other
#print axioms preserve
#print axioms fill
#print axioms warm
#print axioms quarter
#print axioms after_two
#print axioms half
#print axioms packet
#print axioms tip
#print axioms quiet
#print axioms Ensured.move
#print axioms Ensured.prepend
#print axioms requests
end Alias29.U2752.Signer.ReaderMenu
