import Uniform2754ChainPrefixProofSparseHigherRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
open Finset Contacts Paths
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

structure Page where
  len : ℕ
  keyBits : ℕ
  valueBits : ℕ
  keys : ℕ
  values : ℕ

def digit (bits z j : ℕ) := (z >>> (j*bits)) % (1 <<< bits)
def Page.key (t : Page) (j : ℕ) := digit t.keyBits t.keys j
def Page.atRow (t : Page) (j : ℕ) := digit t.valueBits t.values j

def locate (t : Page) (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,lo,_ => lo
  | f+1,lo,hi =>
    let mid := (lo+hi)/2
    if hi≤lo then lo else
    if t.key mid < x then locate t x f (mid+1) hi else locate t x f lo mid

def query {α : Type} [DecidableEq α] (t : Page) (decode : ℕ → α)
    (addr : α → ℕ) (a : α) : Cell :=
  let j := locate t (addr a) (t.len.log2 + 1) 0 t.len
  if j < t.len ∧ decode (t.key j) = a then some (t.atRow j) else none

def Valid {α : Type} (t : Page) (decode : ℕ → α) (f : α → Cell) :=
  ∀ j < t.len, f (decode (t.key j)) = some (t.atRow j)
instance {α : Type} (t : Page) (decode : ℕ → α) (f : α → Cell) :
    Decidable (Valid t decode f) := by unfold Valid;infer_instance

theorem queryOK {α : Type} [DecidableEq α] {t : Page} {decode : ℕ → α}
    {f : α → Cell} {g : α → ℕ} (h : ∀ a, Sound (f a) (g a)) (v : Valid t decode f)
    (addr : α → ℕ) (a : α) : Sound (query t decode addr a) (g a) := by
  unfold query
  dsimp only
  split
  · rename_i e
    exact fun x hx => h a x ((congrArg f e.2).symm.trans ((v _ e.1).trans hx))
  exact fun _ e => nomatch e

abbrev Key := Bool × Window
abbrev Other := Bool × ℕ × ℕ
def point (v : ℕ) : Key :=
  let r := v/2
  (decide (v%2=1),⟨r%32,r/32%32,r/1024%32,r/32768%32,r/1048576%3,r/3145728%3,r/9437184%3⟩)
def rank (a : Key) : ℕ :=
  let w := a.2
  a.1.toNat + 2*(w.k+32*(w.x+32*(w.y+32*(w.z+32*(w.tx+3*(w.ty+3*w.tz))))))
def pair (v : ℕ) : Other := (decide (v%2=1),v/2%32,v/64)
def pairRank (a : Other) : ℕ := a.1.toNat + 2*(a.2.1+32*a.2.2)

structure Block where
  fine : Page
  pool : Page
def readRows (b : Block) : PartialPage :=
  ⟨fun i w => query b.fine point rank (i,w),fun i k r => query b.pool pair pairRank (i,k,r)⟩

def Accepted (b : Block) (P : PartialPage) :=
  Valid b.fine point (fun a => P.kept a.1 a.2) ∧
  Valid b.pool pair (fun a => P.other a.1 a.2.1 a.2.2)
instance (b : Block) (P : PartialPage) : Decidable (Accepted b P) := by
  unfold Accepted;infer_instance

theorem readOK {P : PartialPage} {S : Sheet} (h : Checks P S) {b : Block}
    (v : Accepted b P) : Checks (readRows b) S :=
  ⟨fun i w => queryOK (g:=fun a : Key => S.kept a.1 a.2)
     (fun a => h.left a.1 a.2) v.1 rank (i,w),
   fun i k r => queryOK (g:=fun a : Other => S.other a.1 a.2.1 a.2.2)
     (fun a => h.right a.1 a.2.1 a.2.2) v.2 pairRank (i,k,r)⟩
#print axioms readOK
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index
