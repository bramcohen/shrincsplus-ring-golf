import Uniform2754ChainServiceNewImages
import Alias29SrChain
import Uniform2754ChainServiceGroupNewLeaf

/- The tree/state types of Alias29SrSpec are unchanged. Here b and T.bt are the
actual moduli. The descriptor stride can be larger than this number of buckets.
A nonce tip may use two hashes and reads the cached, uncompressed endpoints. -/
namespace Alias29.Images.FieldTree.Sr.Next
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree
open Alias29.U2753
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
noncomputable section

structure Ctx extends Sr.Ctx where
  tip : ℕ → ℕ → ℕ → OracleComp HashSpec Node
instance : Coe Ctx Sr.Ctx := ⟨Ctx.toCtx⟩

def agree (b : ℕ) (x y : Node) : Bool := x.toNat % b == y.toNat % b

def newP (b : Nat) (X Y : List PEnt) (s : Nat) : List (Nat × Nat) :=
  if s % 2 = 0 then
    match X[s / 2]? with
    | none => []
    | some x => ((List.range (min (s / 2) Y.length)).filter fun j => agree b x.v (Y.getD j default).v).map fun j => (s / 2, j)
  else
    match Y[s / 2]? with
    | none => []
    | some y => ((List.range (min (s / 2 + 1) X.length)).filter fun j => agree b (X.getD j default).v y.v).map fun j => (j, s / 2)


def fillP (b : Nat) (nl nr : PSt → OracleComp HashSpec (Bool × PSt)) : Nat → HalfP → OracleComp HashSpec (Bool × HalfP)
  | 0, h => pure (!h.q.isEmpty, h)
  | fuel + 1, h =>
    if !h.q.isEmpty then pure (true, h)
    else if h.s % 2 = 0 then do
      let (ok, l') ← nl h.l
      if ok then fillP b nl nr fuel ⟨l', h.r, h.s + 1, newP b l'.es h.r.es h.s⟩ else pure (false, { h with l := l' })
    else do
      let (ok, r') ← nr h.r
      if ok then fillP b nl nr fuel ⟨h.l, r', h.s + 1, newP b h.l.es r'.es h.s⟩ else pure (false, { h with r := r' })


def tipP (c : Ctx) (k i n : ℕ) : OracleComp HashSpec PEnt := do
  let x ← c.tip k i n
  return ⟨x,0,0⟩

def nextP (c : Ctx) : Tr → Nat → Nat → PSt → OracleComp HashSpec (Bool × PSt)
  | .tip r, k, i, .tip es =>
    if es.length < r then do
      let e ← tipP c k i es.length
      pure (true, .tip (es ++ [e]))
    else pure (false, .tip es)
  | .join b n tl tr, k, i, .join es l r s q =>
    if es.length < n then do
      let (ok, h) ← fillP b (nextP c tl (k - 1) (2 * i)) (nextP c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l, r, s, q⟩
      match ok, h.q with
      | true, p :: q' => do
          let e ← askP c k i h.l h.r p
          pure (true, .join (es ++ [e]) h.l h.r h.s q')
      | _, _ => pure (false, .join es h.l h.r h.s h.q)
    else pure (false, .join es l r s q)
  | _, _, _, st => pure (false, st)

/-! ### Second phase: children before parents, left before right -/

/-- The nonces that are left [`m2_nonce`]. -/
def tipsP (c : Ctx) (k i : Nat) : Nat → List PEnt → OracleComp HashSpec (List PEnt)
  | 0, es => pure es
  | m + 1, es => do
      let e ← tipP c k i es.length
      tipsP c k i m (es ++ [e])

/-- Complete list of a node [`m2_more`]: the lazy reads go on over the complete lists `X`, `Y` of the children. -/
def moreP (c : Ctx) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) : Nat → List PEnt → Nat → List (Nat × Nat) → OracleComp HashSpec (List PEnt)
  | 0, es, _, _ => pure es
  | fuel + 1, es, s, q =>
    if n ≤ es.length then pure es
    else match q with
      | p :: q' => do
          let e ← askP c k i l r p
          moreP c b n k i l r X Y fuel (es ++ [e]) s q'
      | [] => if s < X.length + Y.length then moreP c b n k i l r X Y fuel es (s + 1) (newP b X Y s) else pure es

/-- Pairs of usable entries `L`, `R` that match, in the order of `L`, then of `R` [`m2_x`, `m2_y`, `m2_root`]. -/
def pairsP (b : Nat) (l r : PSt) (L R : List Nat) : List (Nat × Nat) :=
  L.flatMap fun x => (R.filter fun y => agree b (l.at' x) (r.at' y)).map fun y => (x, y)

/-- Entries of the pairs `ps`: one of the complete list `F` if it has the same indices [`ms_mark`], else a new one, added to `es`. Their indices go to `out`. -/
def useP (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) : List (Nat × Nat) → List PEnt → List Nat → OracleComp HashSpec (List PEnt × List Nat)
  | [], es, out => pure (es, out)
  | p :: ps, es, out =>
    match F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some j => useP c k i l r F ps es (out ++ [j])
    | none => do
        let e ← askP c k i l r p
        useP c k i l r F ps (es ++ [e]) (out ++ [es.length])


def batchP (c : Ctx) : Tr → Nat → Nat → PSt → OracleComp HashSpec (PSt × Nat × List Nat)
  | .tip r, k, i, .tip es => do
      let es ← tipsP c k i (r - es.length) es
      pure (.tip es, es.length, loneP es (List.range es.length))
  | .join b n tl tr, k, i, .join es l r s q => do
      let (l, nl, ul) ← batchP c tl (k - 1) (2 * i) l
      let (r, nr, ur) ← batchP c tr (k - 1) (2 * i + 1) r
      let F ← moreP c b n k i l r (l.es.take nl) (r.es.take nr) (n + nl + nr) es s q
      let (es, out) ← useP c k i l r F ((pairsP b l r ul ur).take n) F []
      pure (.join es l r s q, F.length, loneP es out)
  | _, _, _, st => pure (st, 0, [])

/-- **The search of the program.** -/
def searchP (c : Ctx) : Tr → Nat → OracleComp HashSpec (Option (VT × VT))
  | .tip _, _ => pure none
  | .join b _ tl tr, k => do
      let (_, h) ← fillP b (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩
      match h.q, h.l.twins || h.r.twins with
      | p :: _, false => pure (some (h.l.pick p.1, h.r.pick p.2))
      | _, _ => do
          let (l, _, ul) ← batchP c tl (k - 1) 0 h.l
          let (r, _, ur) ← batchP c tr (k - 1) 1 h.r
          pure ((pairsP b l r ul ur).head?.map fun p => (l.pick p.1, r.pick p.2))



structure Tab where
  tip0 : Nat
  R : Nat
  few : Bool
  w : Nat → Nat → Word
  eb : Nat → Nat
  lb : Nat → Nat
  ub : Nat → Nat
  bt : Nat → Nat
  cap : Nat → Nat
  F : Nat
  tb : Nat
  hp : Nat
  x2 : Word
  layer : Fin 4
  tree : Nat
  input : Nat → List Node

namespace Tab
variable (T : Tab)
/-- Heap nodes of the tree without the root. -/
def Nd (i : Nat) : Prop := 2 ≤ i ∧ i < 2 * T.tip0
/-- Places for entries. -/
def room (i : Nat) : Nat := if i < T.tip0 then 2 * T.cap i else T.R
/-- Row address. -/
def row (i : Nat) : Nat := T.tb + 64 * i.log2
/-- State of a node. -/
def sa (i : Nat) : Nat := 0x110000 + 32 * i
/-- Header and second word of the calls of a node. -/
def hdJ (i : Nat) : Word := (BitVec.ofNat 64 i <<< 16) + T.w i.log2 6
/-- Header of a nonce call: the nonce in `step` (layer trees, `i` in `idx1`), or in `idx1` (few-time tops, `wireRootN`). -/
def hdT (i n : Nat) : Word := T.w i.log2 6 + (if T.few then BitVec.ofNat 64 n <<< 16 else BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 i <<< 16)
def w1T (i : Nat) : Word := if T.few then T.x2 ||| ((BitVec.ofNat 64 i - BitVec.ofNat 64 T.tip0) <<< 48) else T.x2
end Tab

/-- Memory of node `j`: state, entries, both kinds of buckets. -/
def Own (T : Tab) (j a : Nat) : Prop :=
  (Tab.sa j ≤ a ∧ a < Tab.sa j + 32) ∨
  (T.Nd j ∧ ((T.eb j ≤ a ∧ a < T.eb j + 24 * T.room j) ∨ (T.lb j ≤ a ∧ a < T.lb j + 8 * T.bt j) ∨ (T.ub j ≤ a ∧ a < T.ub j + 8 * T.bt j)))

/-- Hash buffer, and the frame words 112 to 143 that the routines use. -/
def Scr (T : Tab) (a : Nat) : Prop := (960 ≤ a ∧ a < 0x1060) ∨ (T.F + 112 ≤ a ∧ a < T.F + 144)

def depthRows (n : ℕ) := if n ≤ 512 then 10 else 11
def scale (n : ℕ) := if n ≤ 512 then 512 else 1024
def actual (n i : ℕ) := if i < scale n then i+n-scale n else i-scale n

def capAt (n i v : ℕ) :=
  if n = 412 ∧ 206 ≤ i then if i < 256 then 14 else 13
  else if n = 992 ∧ 496 ≤ i then 9 else v

def maskAt (n i : ℕ) (w : Word) :=
  if (n = 412 ∧ 206 ≤ i ∧ i < 256) ∨ (n = 992 ∧ 496 ≤ i) then 0#64 else w

structure TabOK (T : Tab) : Prop where
  tip0 : 2 ≤ T.tip0 ∧ T.tip0 ≤ 1024
  R : 1 ≤ T.R ∧ T.R < 128
  F : T.F % 8 = 0 ∧ srTabHi ≤ T.F ∧ T.F + 144 ≤ MEMORY_BYTES
  tb : T.tb % 8 = 0 ∧ T.tb + 64 * depthRows T.tip0 ≤ MEMORY_BYTES
  hp : T.hp % 8 = 0 ∧ T.hp + 64 * T.tip0 ≤ 0x110000
  eb : ∀ i, T.Nd i → T.w i.log2 1 * BitVec.ofNat 64 i + T.w i.log2 0 = BitVec.ofNat 64 (T.eb i) ∧ T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ 0x58c000
  cap : ∀ i, T.Nd i → capAt T.tip0 i (T.w i.log2 2).toNat = T.cap i ∧ 1 ≤ T.room i ∧ T.room i < 2 ^ 16
  bt : ∀ i, T.Nd i → 1 ≤ T.bt i ∧ T.bt i ≤ 2^20 ∧ T.bt (i ^^^ 1) = T.bt i ∧ maskAt T.tip0 i (T.w i.log2 3) = BitVec.ofNat 64 (T.bt i - 1)
  sh : ∀ i, T.Nd i → (T.w i.log2 5).toNat < 64
  lb : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 4 = BitVec.ofNat 64 (T.lb i) ∧ T.lb i % 8 = 0 ∧ 0x5b4000 ≤ T.lb i ∧ T.lb i + 8 * T.bt i ≤ srTabHi
  ub : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 7 = BitVec.ofNat 64 (T.ub i) ∧ T.ub i % 8 = 0 ∧ 0x5b4000 ≤ T.ub i ∧ T.ub i + 8 * T.bt i ≤ srTabHi
  /-- No address belongs to two nodes. The two bucket tables of a node are apart below depth 1 (nodes 2 and 3 use one table for both). -/
  sep : ∀ i j a, 1 ≤ i → i < 2 * T.tip0 → 1 ≤ j → j < 2 * T.tip0 → Own T i a → Own T j a → i = j
  lu : ∀ i, T.Nd i → 4 ≤ i → T.lb i + 8 * T.bt i ≤ T.ub i ∨ T.ub i + 8 * T.bt i ≤ T.lb i
  /-- The table is not in the memory of the search. -/
  tbo : ∀ a, T.tb ≤ a → a < T.tb + 64 * depthRows T.tip0 → ¬ Scr T a ∧ (a < 0x110000 ∨ srTabHi ≤ a)
  hpo : 0x1060 ≤ T.hp
  high : T.F + 144 ≤ T.tb
  hpc : T.hp + 64 * T.tip0 ≤ 0x70000 ∨ 0x80000 ≤ T.hp
  ordinary : T.few = false
  flag : T.w 0 2 = 0#64
  balanced : scale T.tip0 ≤ 2*T.tip0
  scratch : ∀ i, T.Nd i → T.eb i + 24 * T.room i ≤ (if T.tip0 = 412 then 0x588000 else 0x58c000)

/-- What stays the same in every part: registers, the table, the inputs of the nonce nodes. -/
structure Env (T : Tab) (s : MachineState) : Prop where
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s2 : s.getReg .x18 = T.x2
  s3 : s.getReg .x19 = BitVec.ofNat 64 T.hp
  s4 : s.getReg .x20 = BitVec.ofNat 64 T.tip0
  s5 : s.getReg .x21 = BitVec.ofNat 64 T.R
  s6 : s.getReg .x22 = BitVec.ofNat 64 0x110000
  s7 : s.getReg .x23 = if T.few then 127#64 else 0#64
  tab : ∀ d < depthRows T.tip0, ∀ k < 8, s.getMem (BitVec.ofNat 64 (T.tb + 64 * d + 8 * k)) = T.w d k
  inp : ∀ i < T.tip0, ∀ j < 8, s.getMem (BitVec.ofNat 64 (0x70000+64*i+8*j)) =
    unpackWord (Leaf.first T.layer T.tree i 0 (T.input i)).2 j
  home : s.getMem (BitVec.ofNat 64 (T.F+104)) = BitVec.ofNat 64 T.tb




def AtN (T : Tab) (s : MachineState) (i : Nat) : Prop := s.getReg .x8 = BitVec.ofNat 64 i ∧ s.getReg .x9 = BitVec.ofNat 64 (T.row i)
/-- Also s8 and s9. -/
def AtS (T : Tab) (s : MachineState) (i n : Nat) : Prop := AtN T s i ∧ s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) ∧ s.getReg .x25 = BitVec.ofNat 64 n


def Fits (T : Tab) (c : Ctx) : Tr → Nat → Nat → Nat → Prop
  | .tip r, i, k, x => T.tip0 ≤ i ∧ i < 2 * T.tip0 ∧ r = T.R ∧ ∀ n < T.R,
      c.tip k x n = Leaf.tip T.layer T.tree (actual T.tip0 i) n (T.input (actual T.tip0 i))
  | .join b n l r, i, k, x => 1 ≤ i ∧ i < T.tip0 ∧ (i ≠ 1 → n = T.cap i ∧ IsAsk (c.ask k x 0) (T.hdJ i) T.x2) ∧ T.bt (2 * i) = b ∧ l.cap = r.cap ∧
      Fits T c l (2 * i) (k - 1) (2 * x) ∧ Fits T c r (2 * i + 1) (k - 1) (2 * x + 1)


def inB (b : Nat) (es : List PEnt) (L : List Nat) (x : Nat) : List Nat := L.filter fun j => (es.getD j default).v.toNat % b == x
def Bkts (f : Nat) (s : MachineState) (a eb b : Nat) (es : List PEnt) (L : List Nat) : Prop := ∀ x < b, Bkt f s (a + 8 * x) eb (inB b es L x)


structure NodeL (T : Tab) (s : MachineState) (i rd : Nat) (es : List PEnt) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  room : es.length ≤ T.room i
  le : rd ≤ es.length
  ents : EntsAt s (T.eb i) es
  nx : ∀ j < es.length, rd ≤ j → fld 32 s (T.eb i) j = 0
  us : ∀ j < es.length, fld 48 s (T.eb i) j = 0 ∨ fld 48 s (T.eb i) j = 1 ∧ Twin es j
  bk : Bkts 32 s (T.lb i) (T.eb i) (T.bt i) es (List.range rd)

/-- The pairs `q` wait at node `i` after `st` half-steps: last read entry, then the partners in the list of the sibling. -/
def WaitAt (T : Tab) (s : MachineState) (i st : Nat) (q : List (Nat × Nat)) : Prop :=
  ∃ e ps, q = ps.map (fun j => if st % 2 = 1 then (e, j) else (j, e)) ∧ s.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 e ∧
    s.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 ps) ∧ Chain 32 s (T.eb (2 * i + st % 2)) ps

/-- `rd` is for the parent of `i`. The root has no entries of its own: `NodeL` only below it. -/
def LazyAt (T : Tab) (s : MachineState) : Tr → Nat → Nat → PSt → Prop
  | .tip r, i, rd, .tip es => NodeL T s i rd es ∧ es.length ≤ r ∧ ∀ e ∈ es, e.li = 0 ∧ e.ri = 0
  | .join _ _ tl tr, i, rd, .join es l r st q => (i ≠ 1 → NodeL T s i rd es) ∧
      s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st ∧ WaitAt T s i st q ∧
      (∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length) ∧ (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧
      LazyAt T s tl (2 * i) (min ((st + 1) / 2) l.es.length) l ∧ LazyAt T s tr (2 * i + 1) (min (st / 2) r.es.length) r
  | _, _, _, _ => False


structure DoneAt (T : Tab) (s : MachineState) (i : Nat) (es : List PEnt) (nF : Nat) (us : List Nat) : Prop where
  cnt : s.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 es.length
  full : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF
  room : es.length ≤ T.room i
  le : nF ≤ es.length
  ents : EntsAt s (T.eb i) es
  lt : ∀ j ∈ us, j < es.length
  bk : Bkts 48 s (T.ub i) (T.eb i) (T.bt i) es us


def Chg (T : Tab) (S : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a < MEMORY_BYTES, ¬ Scr T a → (∀ j, 1 ≤ j → j < 2 * T.tip0 → S j → ¬ Own T j a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)


def AtJ (T : Tab) (s : MachineState) (i n : Nat) : Prop := ∃ n', AtS T s i n' ∧ (i ≠ 1 → n' = n)

/-- State of the loop of `fillP`. -/
structure HalfOK (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s : MachineState) : Prop where
  lazy : LazyAt T s (.join β n tl tr) i rd (.join es h.l h.r h.s h.q)
  ll : h.l.es.length = (h.s + 1) / 2
  lr : h.r.es.length = h.s / 2
  el : Even tl h.l
  er : Even tr h.r



theorem equalAt (b : ℕ) (x y : Node) :
    agree b x y = true ↔ x.toNat % b = y.toNat % b := by simp [agree]


def Sub (i j : Nat) : Prop := ∃ k, j / 2 ^ k = i

def KidsSpec (image : Image) (b : Word) (T : Tab) : Prop := ∀ (s : MachineState) (i x y : Nat), s.pc = ad b 366 → Env T s → 1 ≤ i → i < T.tip0 → AtN T s i → s.getReg .x10 = BitVec.ofNat 64 x → s.getReg .x11 = BitVec.ofNat 64 y →
  ∃ t, Run image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
    t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a


variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem Own.rangeZM (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : 0x110000 ≤ a ∧ a < srTabHi := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem own_scrZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ Scr T a ∧ a < MEMORY_BYTES := by
  have := Own.rangeZM hT hj h
  have := hT.F
  unfold Scr MEMORY_BYTES; omega

theorem NodeL.frameZM {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i) (hm : ∀ a, Own T i a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    refine ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)).trans h1, ?_⟩
    have key : ∀ l : List Nat, (∀ j ∈ l, j < es.length) → Chain 32 s (T.eb i) l → Chain 32 t (T.eb i) l := by
      intro l; induction l with
      | nil => exact fun _ _ => trivial
      | cons j l ih => exact fun hl ⟨a, b⟩ => ⟨(hf _ j (hl j List.mem_cons_self)).trans a, ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩
    refine key _ (fun j hj => ?_) h2
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    exact lt_of_lt_of_le this h.le

theorem _root_.Alias29.Images.FieldTree.Sr.Chain.frameNext {s t : MachineState} {f eb n : Nat} (hm : ∀ j < n, t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) :
    ∀ l : List Nat, (∀ j ∈ l, j < n) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | j :: l, hl, ⟨a, b⟩ => ⟨by rw [← a]; unfold fld lw; rw [hm j (hl j List.mem_cons_self)], Chain.frameNext hm l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩

theorem WaitAt.frameZM {s t : MachineState} {i st : Nat} {q : List (Nat × Nat)} {nl nr : Nat} (h : WaitAt T s i st q) (hq : ∀ p ∈ q, p.1 < nl ∧ p.2 < nr)
    (h1 : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h2 : ∀ j < nl, t.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)))
    (h3 : ∀ j < nr, t.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16))) : WaitAt T t i st q := by
  obtain ⟨e, ps, rfl, a, b, d⟩ := h
  refine ⟨e, ps, rfl, (h1 _ (by omega) (by omega)).trans a, (h1 _ (by omega) (by omega)).trans b, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · rw [h0] at d ⊢
    exact Chain.frameNext h2 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) d
  · rw [h0] at d ⊢
    exact Chain.frameNext h3 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) d

theorem Sub.reflZM (i : Nat) : Sub i i := ⟨0, by simp⟩
theorem Sub.upZM {i j e : Nat} (he : e < 2) (h : Sub (2 * i + e) j) : Sub i j := by
  obtain ⟨k, h⟩ := h
  exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega⟩
theorem Sub.geZM {i j : Nat} (h : Sub i j) : i ≤ j := by obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self _ _

theorem Sub.neZM {i j : Nat} (hi : 1 ≤ i) (h : Sub (2 * i) j) (h' : Sub (2 * i + 1) j) : False := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  rcases lt_trichotomy k m with hk | rfl | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show k + d + 1 = k + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h] at h'
    have := Nat.div_le_self (2 * i) (2 ^ (d + 1)); omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show m + d + 1 = m + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h', pow_succ'] at h
    have : (2 * i + 1) / (2 * 2 ^ d) ≤ (2 * i + 1) / 2 := Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := d); omega) (by decide)
    omega

theorem LazyAt.nodeZM {s : MachineState} {t : Tr} {i rd : Nat} {st : PSt} (h : LazyAt T s t i rd st) (hi : i ≠ 1) : NodeL T s i rd st.es := by
  cases t <;> cases st <;> first | exact h.elim | exact h.1 | exact h.1 hi

theorem Fits.ltZM {t : Tr} {i k x : Nat} (h : Fits T c t i k x) : i < 2 * T.tip0 := by
  cases t with
  | tip r => exact h.2.1
  | join b n l r => have := h.2.1; omega

theorem LazyAt.frameZM (hT : TabOK T) {s u : MachineState} : ∀ {t : Tr} {i rd k x : Nat} {st : PSt}, Fits T c t i k x → 1 ≤ i →
    (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) → LazyAt T s t i rd st → LazyAt T u t i rd st
  | .tip r, i, rd, k, x, .tip es, hF, hi, hm, ⟨h1, h2, h3⟩ => by
      have := hT.tip0.1
      have := hF.1
      exact ⟨h1.frameZM ⟨by omega, hF.2.1⟩ (hm i (Sub.reflZM i) hF.2.1), h2, h3⟩
  | .join b n tl tr, i, rd, k, x, .join es l r st q, hF, hi, hm, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have g := hm i (Sub.reflZM i) (by omega)
      have n6 := h6.nodeZM (by omega)
      have n7 := h7.nodeZM (by omega)
      refine ⟨fun h => (h1 h).frameZM ⟨by omega, by omega⟩ g, (g _ (Or.inl ⟨by omega, by omega⟩)).trans h2, h3.frameZM h5 (fun a h h' => g a (Or.inl ⟨by omega, by omega⟩)) ?_ ?_, h4, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (Sub.upZM (e := 0) (by omega) (Sub.reflZM _)) f6.ltZM _ (Or.inr ⟨⟨by omega, f6.ltZM⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (Sub.upZM (e := 1) (by omega) (Sub.reflZM _)) f7.ltZM _ (Or.inr ⟨⟨by omega, f7.ltZM⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · exact LazyAt.frameZM hT f6 (by omega) (fun j hj => hm j (Sub.upZM (e := 0) (by omega) hj)) h6
      · exact LazyAt.frameZM hT f7 (by omega) (fun j hj => hm j (Sub.upZM (e := 1) (by omega) hj)) h7
  | .tip _, _, _, _, _, .join .., _, _, _, h => h.elim
  | .join .., _, _, _, _, .tip _, _, _, _, h => h.elim



structure Base (image : Image) (b : Word) : Prop where
  base : CodeAt image (ad b 361) CODE_ms_base
  kids : CodeAt image (ad b 366) CODE_ms_kids

theorem log2_lt {T : Tab} (h : TabOK T) {i : Nat} (hi : T.Nd i) : i.log2 < depthRows T.tip0 := by
  have := h.tip0.2
  have := hi.2
  have := hi.1
  apply (Nat.log2_lt (by omega)).mpr
  unfold depthRows
  split <;> norm_num <;> omega

/-- Word `k` of the row of node `i`. -/
theorem rowW {T : Tab} (h : TabOK T) {s : MachineState} (e : Env T s) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : s.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k :=
  e.tab _ (log2_lt h hi) k hk

theorem rowOk {T : Tab} (h : TabOK T) {i k : Nat} (hi : T.Nd i) (hk : k < 8) : Ok (BitVec.ofNat 64 (T.row i + 8 * k)) := by
  have h1 := log2_lt h hi
  have h2 := h.tb
  exact ok (by unfold Tab.row; omega) (by unfold Tab.row; omega)

theorem base_core (hc : Base image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (hi : T.Nd i) (w0 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 0)) = T.w i.log2 0)
    (w1 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 1)) = T.w i.log2 1) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, Steps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have v0 := rowOk h hi (k := 0) (by omega)
  have v1 := rowOk h hi (k := 1) (by omega)
  rw [Nat.mul_zero, Nat.add_zero] at v0 w0
  rw [Nat.mul_one, ← ad8] at v1 w1
  rw [← hA.2] at v0 w0 v1 w1
  have r := symRun_reloc baS rfl (CodeAt.sub hc.base 0 4 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, baS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨v0, v1⟩)
  have p : baS.res.pc.eval s + (ad b 361 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 361) 4 := by dsimp only [baS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  refine ⟨_, r.trans (Steps.of_ret hc.base 4 rfl _ p), ?_, rfl, SymState.regsPreserved (clob := [.x5, .x6, .x13]) rfl s _, fun a => rfl⟩
  rw [← (h.eb i hi).1, ← w0, ← w1, ← hA.1]; rfl

/-- **`ms_base`.** -/
theorem base_spec (hc : Base image b) {T : Tab} (h : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 361) :
    ∃ t, Steps image s 5 8 t ∧ t.getReg .x13 = BitVec.ofNat 64 (T.eb i) ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x5, .x6, .x13] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  base_core hc h hi (rowW h e hi (by omega)) (rowW h e hi (by omega)) hA hpc

theorem kidNd {i : Nat} (h1 : 1 ≤ i) (h2 : i < T.tip0) (k : Nat) (hk : k < 2) : T.Nd (2 * i + k) := ⟨by omega, by omega⟩

theorem row_kid {i k : Nat} (h1 : 1 ≤ i) (hk : k < 2) : T.row (2 * i + k) = T.row i + 64 := by
  unfold Tab.row; rw [log2_half (by omega : 2 ≤ 2 * i + k), show (2 * i + k) / 2 = i by omega]; ring

/-- `ms_kids`, from the two table words that it reads. -/
theorem kids_core (hc : Base image b) (h : TabOK T) {s : MachineState} {i x y : Nat} (hpc : s.pc = ad b 366) (h1 : 1 ≤ i) (h2 : i < T.tip0)
    (w0 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 0)) = T.w (2 * i + 0).log2 0) (w1 : s.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * 1)) = T.w (2 * i + 0).log2 1)
    (hA : AtN T s i) (r10 : s.getReg .x10 = BitVec.ofNat 64 x) (r11 : s.getReg .x11 = BitVec.ofNat 64 y) :
    ∃ t, Run image s t 18 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * x) ∧ t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * y) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved [.x6, .x10, .x11, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  have v0 := rowOk h hN (k := 0) (by omega)
  have v1 := rowOk h hN (k := 1) (by omega)
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 0 = T.row i + 64 by omega, ← ad8, ← hA.2] at v0 w0
  rw [row_kid h1 (by omega), show T.row i + 64 + 8 * 1 = T.row i + 72 by omega, ← ad8, ← hA.2] at v1 w1
  have r := symRun_reloc kdS rfl (CodeAt.sub hc.kids 0 14 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, kdS.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact ⟨v0, v1⟩)
  have p : kdS.res.pc.eval s + (ad b 366 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 366) 14 := by dsimp only [kdS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have el : (2 * i + 1).log2 = (2 * i + 0).log2 := by rw [log2_half (by omega), log2_half (by omega : 2 ≤ 2 * i + 0)]; congr 2; omega
  have b0 := (h.eb _ hN).1
  have b1 := (h.eb _ hN').1
  rw [el] at b1
  have o1 : BitVec.ofNat 64 (2 * i + 1) = BitVec.ofNat 64 (2 * i) + 1#64 := (ad8 _ 1).symm
  rw [Nat.add_zero] at b0 w0 w1 b1
  refine ⟨_, ⟨15, 18, by omega, le_rfl, r.trans (Steps.of_ret hc.kids 14 rfl _ p)⟩, ?_, ?_, rfl, SymState.regsPreserved (clob := [.x6, .x10, .x11, .x28, .x29]) rfl s _, fun a => rfl⟩
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + (s.getReg .x10 <<< 1 + s.getReg .x10) <<< 3 = _
    rw [w0, w1, hA.1, r10, t24, shl1, BitVec.mul_comm, b0, ad8]
  · change (s.getReg .x8 <<< 1 * s.getMem (s.getReg .x9 + 72#64) + s.getMem (s.getReg .x9 + 64#64)) + (s.getReg .x11 <<< 1 + s.getReg .x11) <<< 3 + s.getMem (s.getReg .x9 + 72#64) = _
    rw [w0, w1, hA.1, r11, t24, shl1, ← ad8, ← b1, o1, BitVec.mul_add, BitVec.mul_one, BitVec.mul_comm]
    ac_rfl

/-- **`ms_kids`.** -/
theorem kids_spec (hc : Base image b) (h : TabOK T) : KidsSpec image b T := fun _ _ _ _ hpc e h1 h2 hA r10 r11 =>
  kids_core hc h hpc h1 h2 (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) (rowW h e (kidNd h1 h2 0 (by omega)) (by omega)) hA r10 r11

open Uniform2753.Service.Machine
theorem keygenBase : Base keygenImage 4312#64 := by
  constructor
  · have eq : Uniform2753.Service.Machine.slice keygenCode 415 5 = CODE_ms_base := by decide +kernel
    rw [←eq]
    unfold keygenImage
    exact packedAt keygenCode (contents 8 768 Uniform2753.Service.Machine.keygenData) keygenWords 5756#64 415 5
      (by decide) (by decide) (by decide)
  · have eq : Uniform2753.Service.Machine.slice keygenCode 420 15 = CODE_ms_kids := by decide +kernel
    rw [←eq]
    unfold keygenImage
    exact packedAt keygenCode (contents 8 768 Uniform2753.Service.Machine.keygenData) keygenWords 5776#64 420 15
      (by decide) (by decide) (by decide)
theorem signBase : Base signImage 5372#64 := by
  constructor
  · have eq : Uniform2753.Service.Machine.slice signCode 680 5 = CODE_ms_base := by decide +kernel
    rw [←eq]
    unfold signImage
    exact packedAt signCode (contents 8 40960 Uniform2753.Service.Machine.signData) signWords 6816#64 680 5
      (by decide) (by decide) (by decide)
  · have eq : Uniform2753.Service.Machine.slice signCode 685 15 = CODE_ms_kids := by decide +kernel
    rw [←eq]
    unfold signImage
    exact packedAt signCode (contents 8 40960 Uniform2753.Service.Machine.signData) signWords 6836#64 685 15
      (by decide) (by decide) (by decide)

#print axioms signBase
#print axioms keygenBase
#print axioms equalAt
#print axioms LazyAt.frameZM
#print axioms kids_spec
end
end Alias29.Images.FieldTree.Sr.Next

namespace Alias29.Images.FieldTree.Sr.Next
structure Lim (T : Tab) : Prop where
  kid : ∀ i, T.Nd i → 4 ≤ i → T.room i ≤ 6144
  cap : ∀ i, T.Nd i → i < T.tip0 → T.cap i ≤ 11264
end Alias29.Images.FieldTree.Sr.Next
