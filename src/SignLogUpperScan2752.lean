import SignLogUpperWords2752
import SignLogA5RecordBounds2752
import SignLogCapDescendant2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

open LowerFrames (header origin level)

theorem tip_header_base (l : Layer) (j : ℕ) (lo : count l / 2 ≤ j) (hi : j < count l) :
    (header l j (origin l j) (level l j)).toNat =
      256 + 4096*(layerNumber l).val + 65536*LowerFrames.leafIndex l j := by
  rw [header, if_neg (Nat.not_lt.mpr lo), LowerFrames.leaf_index lo hi,BitVec.or_comm]
  have tag : (choose l 0x100 0x1100 (0x2100 : Word)).toNat = 256 + 4096*(layerNumber l).val := by
    cases l <;> rfl
  have lt := LowerFrames.leafIndex_lt lo hi
  have lim : count l / 2 ≤ 1024 := by cases l <;> decide
  have site : (w (LowerFrames.leafIndex l j)).toNat = LowerFrames.leafIndex l j :=
    Nat.mod_eq_of_lt (by omega)
  rw [join_word _ _ 16 (by rw [tag]; omega) (by rw [site]; omega),tag,site]
  omega

theorem insert_flags (x a b c : Word) (n : ℕ) (small : x.toNat < 2^33)
    (hn : n < 8) (ha : a.toNat < 2) (hb : b.toNat < 2) (hc : c.toNat < 2) :
    (x ||| (w n <<< (33 : ℕ)) ||| (a <<< (40 : ℕ)) ||| (b <<< (41 : ℕ)) |||
      (c <<< (42 : ℕ))).toNat =
    x.toNat + 2^33*n + 2^40*(a.toNat + 2*b.toNat + 4*c.toNat) := by
  have e : (w n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have e1 := join_word x (w n) 33 small (by rw [e]; omega)
  have e2 := join_word (x ||| (w n <<< (33 : ℕ))) a 40 (by rw [e1,e]; omega) (by omega)
  have e3 := join_word (x ||| (w n <<< (33 : ℕ)) ||| (a <<< (40 : ℕ))) b 41
    (by rw [e2,e1,e]; omega) (by omega)
  rw [join_word _ c 42 (by rw [e3,e2,e1,e]; omega) (by omega),e3,e2,e1,e]
  omega

theorem repeat_header (x : Word) (l : UpperModel.Inputs) (k : Fin 3) (j : Fin 1024)
    (n : Fin 8) (a : Ans) (eq : x.toNat = (Atom.first j n).word l k) :
    (Signer.Scan.Attached.Route.LowerCall.Tip.tag x).toNat = (Atom.again j n a).word l k := by
  rw [Signer.Scan.Attached.Route.LowerCall.Tip.tag,BitVec.toNat_add,
    bv_shl_shr_toNat _ _ (by decide), show (2048 : Word).toNat = 2048 from rfl,eq]
  simp only [Atom.word]
  omega

theorem merge_word (x y z : Word) (hx : x.toNat < 1024) (hy : y.toNat < 10)
    (hz : z.toNat < 65536) :
    ((x <<< (16 : ℕ)) ||| (y <<< (28 : ℕ)) ||| z).toNat =
      z.toNat + 65536*x.toNat + 2^28*y.toNat := by
  rw [BitVec.or_assoc, BitVec.or_comm (y <<< (28 : ℕ)), ← BitVec.or_assoc,
    BitVec.or_comm (x <<< (16 : ℕ))]
  have e := join_word z x 16 hz (by omega)
  rw [join_word _ y 28 (by rw [e]; omega) (by omega), e]
  omega

theorem merge_header (l : Layer) (j d : ℕ) (hd : d < height l) (internal : j < count l / 2)
    (lo : 2^d ≤ j) (hi : j < 2^(d+1)) :
    (header l j (origin l j) (level l j)).toNat =
      512 + 4096*(layerNumber l).val + 65536*(j-2^d) + 2^28*(height l-1-d) := by
  obtain ⟨orig,lev⟩ := row_position l d j hd lo hi
  have tag : (choose l 0x200 0x1200 (0x2200 : Word)).toNat = 512 + 4096*(layerNumber l).val := by
    cases l <;> rfl
  have lim : count l / 2 ≤ 1024 := by cases l <;> decide
  have hb := (height_bounds l).2
  have sub : (w j - w (2^d)).toNat = j-2^d := by
    rw [BitVec.toNat_sub]
    simp only [w,BitVec.toNat_ofNat]
    omega
  have h : (w (height l-1-d)).toNat = height l-1-d := Nat.mod_eq_of_lt (by omega)
  rw [header,if_pos internal,orig,lev,merge_word _ _ _ (by rw [sub]; omega)
    (by rw [h]; omega) (by rw [tag]; omega),tag,sub,h]
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Uniform2752.Digest (Place)
open Uniform2752.GiveUp.LogRows (upperDigits)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom)
open Alias29.Shortage (Ans)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 600

open Signer.Scan.Attached.Route.LowerCall.Tip (query words reply)

variable {l : Layer} {I : Inputs} {H : Heap} {p : Place} {s : MachineState}

structure Loaded (l : Layer) (I : Inputs) (p : Place) : Prop where
  tree : I.tree.toNat = upperDigits p (layerNumber l).castSucc
  bits : ∀ j, j < leaves l → ∀ k ∈ [2,5,8], (I.triple j k).toNat < 2

def leaf (a : TipAt l I H s) : Fin 1024 :=
  ⟨tipLeaf l H, Nat.lt_of_lt_of_le a.leaf_lt (by cases l <;> decide)⟩

def nonce (a : TipAt l I H s) : Fin 8 :=
  ⟨H.top.recs.length,by
    have room := a.room
    rw [Traverse.tip_capacity a.tip a.here.active.2] at room
    exact Nat.lt_of_lt_of_le room (by cases l <;> decide)⟩

theorem first_word (u : Loaded l I p) (a : TipAt l I H s) :
    (tipHeaderH l I H).toNat = (Atom.first (leaf a) (nonce a)).word (load I) (layerNumber l) := by
  have base := tip_header_base l _ a.tip a.here.active.2
  have bits := u.bits _ a.leaf_lt
  have lt : tipLeaf l H < 1024 := (leaf a).isLt
  have small : (LowerFrames.header l H.active (LowerFrames.origin l H.active)
      (LowerFrames.level l H.active)).toNat < 2^33 := by
    rw [base]
    unfold tipLeaf at lt
    omega
  rw [tipHeaderH,insert_flags _ _ _ _ _ small (nonce a).isLt (bits 2 (by simp))
    (bits 5 (by simp)) (bits 8 (by simp)),base]
  rw [Atom.word,flags I (leaf a) bits] <;> rfl

theorem first_query (u : Loaded l I p) (a : TipAt l I H s) :
    TopHash.packet (tipWordsH l I H) =
      (Atom.first (leaf a) (nonce a)).query (load I) (layerNumber l) p :=
  read_query (tipWordsH l I H) I (layerNumber l) p (.first (leaf a) (nonce a))
    (first_word u a) u.tree rfl

theorem second_query (u : Loaded l I p) (a : TipAt l I H s) (v : Ans) :
    query (tipHeaderH l I H) I.tree v =
      (Atom.again (leaf a) (nonce a) v).query (load I) (layerNumber l) p :=
  read_query (Signer.Scan.Attached.Route.LowerCall.Tip.words (tipHeaderH l I H) I.tree v) I (layerNumber l) p (.again (leaf a) (nonce a) v)
    (repeat_header _ _ _ _ _ v (first_word u a)) u.tree (six_answer v)

def readTip (k : Fin 3) (z : Atom → Ans) (j : Fin 1024) (n : Fin 8) : Ans :=
  let a := z (.first j n)
  if k = 0 then a else z (.again j n a)

theorem tip_answer (u : Loaded l I p) (a : TipAt l I H s) (h : Hash) :
    tipAnswerH l I h H = readTip (layerNumber l) (h ∘ Atom.query (load I) (layerNumber l) p)
      (leaf a) (nonce a) := by
  rw [tipAnswerH,first_query u a]
  cases l with
  | ht0 => rfl
  | ht1 => simp only [reply,second_query u a] <;> rfl
  | ht2 => simp only [reply,second_query u a] <;> rfl

theorem pair_query (u : Loaded l I p) (H : Heap) (i j d : ℕ) (hd : d < height l)
    (internal : H.active < count l / 2) (lo : 2^d ≤ H.active) (hi : H.active < 2^(d+1))
    (h : Fin 10) (f : Fin 1024) (eh : h.val = height l-1-d) (ef : f.val = H.active-2^d)
    (x y : Label) (ex : value (H.leftRec i) = x.val) (ey : value (H.rightRec j) = y.val) :
    pairQuery l I H i j = (Atom.merge h f x y).query (load I) (layerNumber l) p := by
  refine read_query (pairWord l I H i j) I (layerNumber l) p (.merge h f x y) ?_ u.tree ?_
  · rw [pairWord, merge_header l _ d hd internal lo hi, Atom.word, eh, ef]
  · exact (six_pair (H.leftRec i) (H.rightRec j)).trans (by rw [ex,ey] <;> rfl)
end
section
open Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolfCandidate.Match (disc newp disc_prefix)
set_option autoImplicit false
variable {V W : Type}

structure Line (V : Type) where
  test : V → V → Bool
  left : List V
  right : List V

def Line.limit (q : Line V) := stopStep q.left q.right
def Line.past (q : Line V) := disc q.test q.left q.right
def Line.row (q : Line V) := newp q.test q.left q.right
def Line.allPairs (q : Line V) := q.past q.limit

def Front (q : Line V) (n t : ℕ) (rest : List (V × V)) : Prop :=
  t ≤ q.limit ∧ ∃ used, used.length = n ∧ q.past t = used ++ rest

variable {q : Line V} {n t cap : ℕ} {e : V × V} {rest : List (V × V)}

theorem Front.zero (q : Line V) : Front q 0 0 [] := ⟨Nat.zero_le _,[],rfl,rfl⟩

theorem Front.next (a : Front q n t []) (need : n < q.allPairs.length) : t < q.limit := by
  obtain ⟨le,used,len,eq⟩ := a
  apply Nat.lt_of_le_of_ne le
  intro done
  rw [done,List.append_nil] at eq
  rw [Line.allPairs,eq,len] at need
  omega

theorem Front.draw (a : Front q n t []) (need : n < q.allPairs.length) :
    t / 2 < (if t % 2 = 0 then q.left else q.right).length ∧
    t / 2 + t % 2 ≤ (if t % 2 = 0 then q.right else q.left).length := by
  have h := a.next need
  unfold Line.limit stopStep at h
  split <;> omega

theorem Front.charge (a : Front q n t []) (need : n < q.allPairs.length) :
    Front q n (t+1) (q.row t) := by
  refine ⟨a.next need,?_⟩
  obtain ⟨_,used,len,eq⟩ := a
  rw [List.append_nil] at eq
  exact ⟨used,len,by rw [← eq]; rfl⟩

theorem Front.hit (a : Front q n t (e::rest)) :
    Front q (n+1) t rest ∧ q.allPairs[n]? = some e := by
  obtain ⟨le,used,len,eq⟩ := a
  refine ⟨⟨le,used ++ [e],by simp [len],by simp [eq]⟩,?_⟩
  have pre : q.past t <+: q.allPairs := disc_prefix q.test q.left q.right le
  obtain ⟨tail,full⟩ := pre
  rw [← full,eq,List.append_assoc,← len,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem Front.record (a : Front q n t (e::rest)) (room : n < cap) (f : V × V → W) :
    ((q.allPairs.take cap).map f)[n]? = some (f e) := by
  rw [List.getElem?_map,List.getElem?_take_of_lt room,a.hit.2]
  rfl

def Demand (q : Line V) (f : V × V → W) (n : ℕ) (xs : List W) : Prop :=
  xs <+: (q.allPairs.drop n).map f

variable {f : V × V → W} {x : W} {xs : List W}

theorem Demand.need (d : Demand q f n (x::xs)) : n < q.allPairs.length := by
  have len := List.IsPrefix.length_le d
  rw [List.length_cons,List.length_map,List.length_drop] at len
  omega

theorem Demand.emit (d : Demand q f n (x::xs)) (a : Front q n t (e::rest)) :
    x = f e ∧ Demand q f (n+1) xs := by
  have head := a.hit.2
  have h : (q.allPairs.drop n)[0]? = some e := by rw [List.getElem?_drop,Nat.add_zero,head]
  obtain ⟨ys,eq⟩ : ∃ ys, q.allPairs.drop n = e::ys := by
    cases u : q.allPairs.drop n with
    | nil => rw [u] at h; cases h
    | cons y ys =>
      rw [u] at h
      exact ⟨ys,by cases h; rfl⟩
  obtain ⟨tail,pre⟩ := d
  rw [eq,List.map_cons,List.cons_append,List.cons.injEq] at pre
  exact ⟨pre.1,tail,by rw [← List.drop_drop,eq]; exact pre.2⟩
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def picks (p : ℕ → Bool) (c n : ℕ) := (List.range' c n).filter p

variable {p : ℕ → Bool} {c n i : ℕ}

theorem picks_empty (skip : ∀ j < n, p (c+j) = false) : picks p c n = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp ha
  rw [Nat.one_mul,skip j hj]
  decide

theorem picks_miss (miss : firstHit (fun j => p (c+j)) n = none) : picks p c n = [] :=
  picks_empty ((firstHit_none _ _).mp miss)

theorem picks_hit (hit : firstHit (fun j => p (c+j)) (n-c) = some i) :
    picks p c (n-c) = (c+i) :: picks p (c+i+1) (n-(c+i+1)) := by
  obtain ⟨lt,skip,yes⟩ := (firstHit_some _ _ _).mp hit
  have eq : List.range' c (n-c) =
      List.range' c i ++ (c+i) :: List.range' (c+i+1) (n-(c+i+1)) := by
    rw [show n-c = i + (n-(c+i+1)+1) by omega,← List.range'_append_1]
    rfl
  unfold picks
  rw [eq,List.filter_append,show (List.range' c i).filter p = [] from picks_empty skip,
    List.filter_cons,if_pos yes]
  rfl

def slot (rs : List Rec) (i : ℕ) := rs.getD i ⟨0,0,0,0,0,0⟩
def valOf (r : Rec) : Label := ⟨value r,by unfold value; omega⟩
def shade (m : ℕ) (x : Label) := x.val % 2^120 % m
def color (m : ℕ) (x : Label) := BitVec.ofNat 32 (shade m x)
structure Shows (m : ℕ) (rs : List Rec) (xs : List Label) : Prop where
  values : rs.map valOf = xs
  tags : ∀ i, i < rs.length → (slot rs i).tag = color m (valOf (slot rs i))

variable {m : ℕ} {rs : List Rec} {xs : List Label}

theorem slot_eq (lt : i < rs.length) : slot rs i = rs[i] := by
  simp [slot,List.getD,List.getElem?_eq_getElem lt]

theorem slots_range (rs : List Rec) : (List.range rs.length).map (slot rs) = rs := by
  apply List.ext_getElem (by simp)
  intro j _ hj
  rw [List.getElem_map,List.getElem_range,slot_eq hj]

theorem Shows.length (a : Shows m rs xs) : rs.length = xs.length := by
  rw [← a.values,List.length_map]

theorem Shows.read (a : Shows m rs xs) (lt : i < xs.length) :
    valOf (slot rs i) = xs[i] := by
  obtain ⟨rfl,tags⟩ := a
  rw [List.getElem_map,slot_eq (by simpa using lt)]

theorem Shows.filter (a : Shows m rs xs) (b : BitVec 32) :
    (picks (fun j => (slot rs j).tag == b) 0 rs.length).map (fun j => valOf (slot rs j)) =
      xs.filter (fun x => color m x == b) := by
  have eq : (List.range rs.length).map (fun j => valOf (slot rs j)) = xs := by
    change (List.range rs.length).map (valOf ∘ slot rs) = xs
    rw [← List.map_map (f := slot rs) (g := valOf),slots_range,a.values]
  rw [← eq,List.filter_map,picks,← List.range_eq_range']
  congr 1
  apply List.filter_congr
  intro i hi
  rw [a.tags i (List.mem_range.mp hi)]
  rfl
end
end Alias29.U2752.LogHeap.Logical.Upper
