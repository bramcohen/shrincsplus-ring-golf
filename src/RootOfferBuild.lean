import RootSampling
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer
open ShrincsGolfCandidate.CodeW Placement.Decode
open RootPrice
set_option maxHeartbeats 750000
set_option maxRecDepth 2500

theorem bounded (c : Choice) (r d : ℕ) : c.digit r d ≤ cap r d := by
  unfold Choice.digit Choice.digits
  split
  next h =>
    let i := (c.wd ⟨r,h⟩).val
    have hi : i < (words r).length := by rw [words_length r h]; exact (c.wd ⟨r,h⟩).isLt
    change (digitsOf r i).getD d 0 ≤ _
    have hm : digitsOf r i ∈ words r := by
      simp only [digitsOf,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
        Option.getD_some]
      exact List.getElem_mem _
    by_cases hd : d < (digitsOf r i).length
    · exact (words_spec r h _ hm).2.2 d hd
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_lt hd)]
  next => simp [List.getD_eq_getElem?_getD]

abbrev N := BitVec 129
abbrev Pair := N × N
-- A fixed seed and position are implicit in the table. Indexing is by physical
-- round, depth and child vertex. In the flare, x includes the terminal owner.
structure Table where
  seed : ℕ → N
  hash : ℕ → ℕ → ℕ → ℕ → N → N
  join : ℕ → ℕ → ℕ → Pair → N

def chain (f : ℕ → N → N) (s : ℕ) (n : ℕ) (x : N) : N :=
  match n with
  | 0 => x
  | m+1 => chain f (s+1) m (f s x)

theorem append (f : ℕ → N → N) (s m n : ℕ) (x : N) :
    chain f (s+m) n (chain f s m x) = chain f s (m+n) x := by
  induction m generalizing s x with
  | zero => simp [chain]
  | succ m ih =>
    rw [Nat.succ_add,chain,chain,← Nat.add_assoc, Nat.add_right_comm]
    exact ih (s+1) (f s x)

def save (f : ℕ → N → N) (c : Choice) (k d : ℕ) (x : N) : Pair :=
  let e := c.digit k d
  let mid := chain f 0 (cap k d - e) x
  (chain f (cap k d - e) e mid, mid)

theorem saved (f : ℕ → N → N) (c : Choice) (k d : ℕ) (x : N) :
    (save f c k d x).1 = chain f 0 (cap k d) x := by
  have q := append f 0 (cap k d - c.digit k d) (c.digit k d) x
  rw [Nat.zero_add, Nat.sub_add_cancel (bounded c k d)] at q
  exact q

abbrev Level := ℕ × ℕ
def levels (U : ℕ) : List Level :=
  (List.range 15).flatMap fun r => (List.range (width U r)).map fun d => (r,d)

def down (U : ℕ) (a : Level) (x b : ℕ) :=
  if a.1 = 14 then 2*x+b else step U a.1 a.2 x b

def adjacent (U : ℕ) (c : Choice) (a : Level) :=
  if a.1 = 14 then
    (2^(a.2+1))*ownerAt U c 14 + ((c.leaf 14 / 2^(1-a.2)) ^^^ 1)
  else RootPrice.sib U c a.1 a.2

def guardAt (T : Table) (c : Choice) (x : ℕ) :=
  save (T.hash 14 2 x) c 14 2 (T.seed x)

def edge (T : Table) (U : ℕ) (c : Choice) (a : Level) (below : ℕ → Pair) (x : ℕ) :=
  let start := if a = (14,1) then (guardAt T c x).1 else T.join a.1 a.2 x (below x)
  save (T.hash a.1 a.2 x) c (code U a.1) a.2 start

def build (T : Table) (U : ℕ) (c : Choice) : List Level → (ℕ → Pair) × List N
  | [] => (fun _ => (0,0), [])
  | a :: rest =>
    let b := build T U c rest
    let e := edge T U c a b.1
    (fun x => ((e (down U a x 0)).1,(e (down U a x 1)).1),
      (e (adjacent U c a)).2 :: b.2)

theorem edge_eq (T : Table) (U : ℕ) (c c' : Choice) (a : Level) (below : ℕ → Pair) (x : ℕ) :
    (edge T U c a below x).1 = (edge T U c' a below x).1 := by
  simp only [edge,saved,guardAt]

theorem build_eq (T : Table) (U : ℕ) (c c' : Choice) (ls : List Level) :
    (build T U c ls).1 = (build T U c' ls).1 := by
  induction ls with
  | nil => rfl
  | cons a rest ih =>
    funext x
    simp only [build, ih, edge_eq T U c c']

def tops (T : Table) (U : ℕ) (c : Choice) :=
  (List.range U).map (build T U c (levels U)).1

def opening (T : Table) (U : ℕ) (c : Choice) :=
  ((guardAt T c (4*ownerAt U c 14 + c.leaf 14)).2, (build T U c (levels U)).2)

theorem tops_eq (T : Table) (U : ℕ) (c c' : Choice) :
    tops T U c = tops T U c' := by
  unfold tops
  rw [build_eq T U c c']

#print axioms tops_eq
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Offer
