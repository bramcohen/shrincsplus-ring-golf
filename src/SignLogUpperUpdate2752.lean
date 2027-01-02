import SignLogUpperScan2752
import SignLogUpperFirst2752
namespace Alias29.U2752.LogHeap.Logical.Upper
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open ShrincsGolfCandidate.Match (newp)

def agrees (m : ℕ) (x y : Label) : Bool := color m x == color m y

def orient (t : ℕ) (x y : Label) : Label × Label :=
  if t % 2 = 1 then (y,x) else (x,y)

def candidate (t : ℕ) (d r : List Rec) (i : ℕ) :=
  orient t (valOf (slot d (t/2))) (valOf (slot r i))

def partners (t : ℕ) (d r : List Rec) (c : ℕ) :=
  (picks (fun i => (slot r i).tag == (slot d (t/2)).tag) c (r.length-c)).map (candidate t d r)

variable {m t c i : ℕ} {d r : List Rec} {xs ys : List Label}

theorem partners_miss (miss : firstHit
    (fun j => (slot r (c+j)).tag == (slot d (t/2)).tag) (r.length-c) = none) :
    partners t d r c = [] := by
  unfold partners
  rw [picks_miss (p := fun j => (slot r j).tag == (slot d (t/2)).tag) (c := c) miss]
  rfl

theorem partners_hit (hit : firstHit
    (fun j => (slot r (c+j)).tag == (slot d (t/2)).tag) (r.length-c) = some i) :
    partners t d r c = candidate t d r (c+i) :: partners t d r (c+i+1) := by
  unfold partners
  rw [picks_hit (p := fun j => (slot r j).tag == (slot d (t/2)).tag) (c := c)
    (n := r.length) hit]
  rfl

theorem partners_start (a : Shows m d (xs.take (t/2+1))) (b : Shows m r ys)
    (draw : t/2 < xs.length) :
    partners t d r 0 = (ys.filter (fun y => agrees m y xs[t/2])).map (orient t xs[t/2]) := by
  have lt : t/2 < (xs.take (t/2+1)).length := by rw [List.length_take]; omega
  have eq := a.read lt
  rw [List.getElem_take] at eq
  have tag := a.tags (t/2) (by rw [a.length]; exact lt)
  rw [eq] at tag
  unfold partners candidate agrees
  rw [Nat.sub_zero,tag,eq,← b.filter,List.map_map]
  rfl

theorem partners_row
    (a : Shows m d ((if t % 2 = 0 then xs else ys).take (t/2+1)))
    (b : Shows m r ((if t % 2 = 0 then ys else xs).take (t/2+t%2)))
    (draw : t/2 < (if t % 2 = 0 then xs else ys).length) :
    partners t d r 0 = newp (agrees m) xs ys t := by
  rw [partners_start a b draw]
  rcases Nat.mod_two_eq_zero_or_one t with e|e
  · have h : t/2 < xs.length := by simpa [e] using draw
    have eq := newp_even_eq (agrees m) xs ys h
    rw [show 2 * (t/2) = t by omega] at eq
    rw [eq]
    have symm : ∀ x y, agrees m x y = agrees m y x := fun x y => by
      apply Bool.eq_iff_iff.mpr
      unfold agrees
      rw [beq_iff_eq,beq_iff_eq]
      exact eq_comm
    simp only [e,if_true,Nat.add_zero]
    rw [show (fun y => agrees m y xs[t/2]) = (fun y => agrees m xs[t/2] y) from
      funext (fun _ => symm _ _)]
    congr 1
    funext y
    simp [orient,e]
  · have h : t/2 < ys.length := by simpa [e] using draw
    have eq := newp_odd_eq (agrees m) xs ys h
    rw [show 2 * (t/2) + 1 = t by omega] at eq
    rw [eq]
    simp [e,orient]
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
variable {m i : ℕ} {rs : List Rec} {xs : List Label} {F : Frame}

theorem Shows.snoc (a : Shows m rs xs) (r : Rec) (tag : r.tag = color m (valOf r)) :
    Shows m (rs ++ [r]) (xs ++ [valOf r]) := by
  refine ⟨by simp [a.values],?_⟩
  intro j hj
  rw [slot_eq hj]
  by_cases lt : j < rs.length
  · rw [List.getElem_append_left lt,← slot_eq lt]
    exact a.tags j lt
  · simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have e : j = rs.length := by omega
    subst j
    simpa using tag

theorem Shows.link (a : Shows m rs xs) (j : ℕ) (p : Word) :
    Shows m (rs.set j ((slot rs j).linked p)) xs := by
  by_cases lt : j < rs.length
  · rw [slot_eq lt]
    constructor
    · rw [List.map_set,show valOf (rs[j].linked p) = valOf rs[j] from rfl,
        ← List.getElem_map valOf (l := rs) (i := j) (h := by simpa using lt),List.set_getElem_self,a.values]
    · intro k hk
      have bound : k < rs.length := by simpa using hk
      have old := a.tags k bound
      rw [slot_eq bound] at old
      rw [slot_eq hk,List.getElem_set]
      split
      · subst k
        exact old
      · exact old
  · rw [List.set_eq_of_length_le (by omega)]
    exact a

theorem Shows.unique (a : Shows m rs xs) {r : Rec} (fresh : valOf r ∉ xs) :
    value r ∉ rs.map value := by
  intro mem
  obtain ⟨s,hs,eq⟩ := List.mem_map.mp mem
  apply fresh
  rw [← a.values]
  exact List.mem_map.mpr ⟨s,hs,Fin.ext eq⟩

theorem shade_lt (x : Label) (pos : 0 < m) : shade m x < m := Nat.mod_lt _ pos

theorem color_eq (x : Label) (b : ℕ) (lt : b < m) (small : m ≤ 128) :
    (color m x == BitVec.ofNat 32 b) = decide (shade m x = b) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro e
    have bound := shade_lt x (by omega : 0 < m)
    have h := congrArg BitVec.toNat e
    rw [color,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at h
    omega
  · intro e
    rw [color,e]

theorem Shows.bucket (a : Shows m F.recs xs) (b : ℕ) (lt : b < m) (small : m ≤ 128) :
    (tagIdx F b).length = (xs.filter (fun x => decide (shade m x = b))).length := by
  have e := congrArg List.length (a.filter (BitVec.ofNat 32 b))
  rw [List.length_map,picks,← List.range_eq_range'] at e
  have same : tagIdx F b = (List.range F.recs.length).filter
      (fun i => (slot F.recs i).tag == BitVec.ofNat 32 b) := by
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp [slot]
  rw [same,e]
  exact congrArg List.length (List.filter_congr (fun x _ => color_eq x b lt small))

theorem Shows.space (a : Shows m F.recs xs) (x : Label) (pos : 0 < m) (small : m ≤ 128)
    (bound : ((xs ++ [x]).filter (fun y => decide (shade m y = shade m x))).length ≤ 256) :
    (tagIdx F (shade m x)).length < 256 := by
  rw [a.bucket _ (shade_lt x pos) small]
  simp [List.filter_append] at bound
  omega
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count choose)
open Alias29.Shortage (Ans)
open Uniform2752.JoinLabel (Fits divisor rem_val)
open OwnerModel (labelDec label_mod)
open Traverse

variable {l : Layer} {H : Heap} {xs : List Label} {v : Ans}

def tipDec (l : Layer) (v : Ans) : Label :=
  if layerNumber l = 0 then labelDec v else UpperModel.shortDec v

theorem tip_dec (l : Layer) (v : Ans) (j t f : BitVec 32) :
    valOf (tipRec l v j t f) = tipDec l v := by
  apply Fin.ext
  rw [valOf,tip_value,tipDec]
  split <;> rfl

theorem pair_dec (l : Layer) (H : Heap) (i j : ℕ) (v : Ans) (m : ℕ) (flag : BitVec 32) :
    valOf (pairRec l H i j v m flag) = labelDec v := Fin.ext (pair_value l H i j v m flag)

theorem pair_tag (l : Layer) (H : Heap) (i j : ℕ) (v : Ans) (m : ℕ) (flag : BitVec 32) :
    (pairRec l H i j v m flag).tag = color m (valOf (pairRec l H i j v m flag)) := by
  rw [pair_dec,color,shade,label_mod]
  rfl

theorem tip_modulus (l : Layer) (j : ℕ) (low : count l / 2 ≤ j) (hi : j < count l) :
    LogHeap.modulus l (j/2) = 1 := by
  cases l <;> simp only [LogHeap.modulus,LogHeap.schedule,count,choose] at low hi ⊢ <;>
    split_ifs <;> first | rfl | omega

theorem tip_tag (low : count l / 2 ≤ H.active) (hi : H.active < count l) (v : Ans)
    (lk f : BitVec 32) :
    tipLabel l H v = color (LogHeap.modulus l (H.active/2))
      (valOf (tipRec l v lk (tipLabel l H v) f)) := by
  have rem (x : Word) : rv64_remu x (divisor 1) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [rem_val (by decide : Fits 1),Nat.mod_one]
    rfl
  rw [tip_dec,tipLabel,TopHash.residue,color,shade,tip_modulus l _ low hi,rem,Nat.mod_one]
  rfl

theorem Shows.tip (a : Shows (LogHeap.modulus l (H.active/2)) H.top.recs xs)
    (low : count l / 2 ≤ H.active) (hi : H.active < count l) (fresh : tipDec l v ∉ xs) :
    firstTwin H.top.recs (v.extractLsb' 0 64) (Signer.Scan.Attached.Route.LowerCall.Tip.high l v) = none ∧
    Shows (LogHeap.modulus l (H.active/2)) (tipFrame l H v none).recs (xs ++ [tipDec l v]) := by
  let lk := (w H.top.recs.length).truncate 32
  let r := tipRec l v lk (tipLabel l H v) 0
  have eq : valOf r = tipDec l v := tip_dec _ _ _ _ _
  have next := a.snoc r (tip_tag low hi v lk 0)
  rw [eq] at next
  exact ⟨fresh_twin _ r (a.unique (by rw [eq]; exact fresh)),next⟩

theorem Shows.merge (a : Shows (LogHeap.modulus l (H.active/2)) H.top.recs xs)
    (i j : ℕ) (fresh : labelDec v ∉ xs) :
    firstTwin H.top.recs (v.extractLsb' 0 64) (TopHash.high v) = none ∧
    Shows (LogHeap.modulus l (H.active/2)) (matchedFrame l H i j v none).recs
      (xs ++ [labelDec v]) := by
  let r := pairRec l H i j v (LogHeap.modulus l (H.active/2)) 0
  have eq : valOf r = labelDec v := pair_dec _ _ _ _ _ _ _
  have next := a.snoc r (pair_tag _ _ _ _ _ _ _)
  rw [eq] at next
  exact ⟨fresh_twin _ r (a.unique (by rw [eq]; exact fresh)),next⟩

def Bounded (m : ℕ) (xs : List Label) : Prop :=
  ∀ b < m, (xs.filter (fun y => decide (shade m y = b))).length ≤ 256

theorem Shows.child (a : Shows (LogHeap.modulus l (H.active/2)) H.top.recs xs)
    (i j : ℕ) (child : H.active / 2 = 1) (fresh : labelDec v ∉ xs)
    (bound : Bounded (LogHeap.modulus l (H.active/2)) (xs ++ [labelDec v])) :
    Fresh l H v ∧ Shows (LogHeap.modulus l (H.active/2)) (appendedFrame l H i j v).recs
      (xs ++ [labelDec v]) := by
  let m := LogHeap.modulus l (H.active/2)
  have limits : 0 < m ∧ m ≤ 128 := by unfold m; rw [child]; exact modulus_root l
  have space := a.space (F := H.top) (labelDec v) limits.1 limits.2
    (bound _ (shade_lt _ limits.1))
  rw [shade,label_mod] at space
  refine ⟨⟨space,?_⟩,?_⟩
  · intro k hk _
    apply or_iff_not_imp_left.mpr
    intro lo hi
    apply fresh
    rw [← a.values]
    refine List.mem_map.mpr ⟨slot H.top.recs k,by rw [slot_eq hk]; exact List.getElem_mem _,?_⟩
    rw [← pair_dec l H i j v m 0]
    apply Fin.ext
    exact (value_eq (slot H.top.recs k) (pairRec l H i j v m 0)).mpr ⟨not_not.mp lo,hi⟩
  · have old : Shows m (oldRecs l H v) xs := by
      unfold oldRecs
      split
      · exact a
      · exact a.link _ _
    have next := old.snoc _ (pair_tag l H i j v m 0)
    rw [pair_dec] at next
    rw [appended_recs]
    exact next
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

def line (l : Layer) (M : ℕ → List Label) (j : ℕ) : Line Label :=
  ⟨agrees (LogHeap.modulus l j),M (2*j),M (2*j+1)⟩

def indices (t : ℕ) (d r : List Rec) :=
  picks (fun i => (slot r i).tag == (slot d (t/2)).tag) 0 r.length

def Track (l : Layer) (q : Line Label) (j n t : ℕ) (cu : BitVec 32)
    (d r : List Rec) : Prop :=
  let p := 2*j + (1 - t%2)
  if cu = 0 then Front q n t []
  else if j = 1 then
    ∃ pre i tail, indices t d r = pre ++ i :: tail ∧
      cu = (recAddr l p i + 28).truncate 32 ∧
      Front q n (t+1) (tail.map (candidate t d r))
  else Front q n (t+1) (partners t d r ((cu.toNat - (lists l p).toNat)/32))

def counter (H : Heap) (n u j : ℕ) :=
  if j = 1 then n else (H.frame j).recs.length + (if j = u then 1 else 0)

def OnTrack (l : Layer) (M : ℕ → List Label) (H : Heap) (n u j : ℕ) :=
  Track l (line l M j) j (counter H n u j) (H.frame j).step (H.frame j).cur
    (H.frame (H.dr j)).recs (H.frame (H.pa j)).recs

def DataAt (l : Layer) (M : ℕ → List Label) (j : ℕ) (rs : List Rec) : Prop :=
  rs.length ≤ (M j).length ∧
    Shows (LogHeap.modulus l (j/2)) rs ((M j).take rs.length)

structure Board (l : Layer) (M : ℕ → List Label) (H : Heap) (n u : ℕ) : Prop where
  clear : H.veto = false
  data : ∀ j, 2 ≤ j → j < count l → DataAt l M j (H.frame j).recs
  track : ∀ j, 1 ≤ j → j < count l / 2 → OnTrack l M H n u j

def Need (M : ℕ → List Label) (H : Heap) (a : ℕ) : Prop :=
  ∀ j, UpPath a j → 2 ≤ j → (H.frame j).recs.length < (M j).length

theorem board_initial (l : Layer) (M : ℕ → List Label) : Board l M (initial l).H 0 0 := by
  refine ⟨rfl,?_,?_⟩
  · intro j _ _
    exact ⟨Nat.zero_le _,rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · intro j lo _
    have z : counter (initial l).H 0 0 j = 0 := by
      unfold counter
      rw [if_neg (show j ≠ 0 by omega)]
      split <;> rfl
    rw [OnTrack,z]
    exact Front.zero _

theorem need_initial (l : Layer) (pos : ∀ j, 2 ≤ j → j < count l → 0 < (M j).length) :
    Need M (initial l).H (cut l) := by
  intro j up lo
  exact pos j lo (Nat.lt_of_le_of_lt up.le (by cases l <;> decide))

theorem Board.shift (b : Board l M H n u) (a : ℕ) :
    Board l M { H with active := a } n u :=
  ⟨b.clear,b.data,b.track⟩

theorem Need.shift (d : Need M H a) (k : ℕ) : Need M { H with active := k } a := d

theorem Need.restate (d : Need M H a) (t : ℕ) (cu : BitVec 32) :
    Need M (H.restate t cu) a := by
  intro j up lo
  rw [restate_recs]
  exact d j up lo

theorem OnTrack.zero (tr : OnTrack l M H n u j) (z : (H.frame j).cur = 0) :
    Front (line l M j) (counter H n u j) (H.frame j).step [] := by
  unfold OnTrack Track at tr
  simpa only [z,if_true] using tr

theorem OnTrack.move (tr : OnTrack l M H n u j) {n' u' : ℕ}
    (cnt : counter G n' u' j = counter H n u j)
    (st : (G.frame j).step = (H.frame j).step)
    (cu : (G.frame j).cur = (H.frame j).cur)
    (children : (H.frame j).cur ≠ 0 →
      (G.frame (H.dr j)).recs = (H.frame (H.dr j)).recs ∧
      (G.frame (H.pa j)).recs = (H.frame (H.pa j)).recs) : OnTrack l M G n' u' j := by
  have dr : G.dr j = H.dr j := by rw [Heap.dr,Heap.dr,st]
  have pa : G.pa j = H.pa j := by rw [Heap.pa,Heap.pa,st]
  rw [OnTrack,cnt,st,cu,dr,pa]
  by_cases z : (H.frame j).cur = 0
  · simpa only [Track,z,if_true] using tr.zero z
  · rw [(children z).1,(children z).2]
    exact tr
end
section
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

theorem Board.restate (b : Board l M H n 0) {n' : ℕ}
    (root : H.active ≠ 1 → n' = n) (pend : u = 0 ∨ u = H.active)
    (localStep : OnTrack l M (H.restate t cu) n' u H.active) :
    Board l M (H.restate t cu) n' u := by
  refine ⟨b.clear,?_,?_⟩
  · intro j lo hi
    rw [restate_recs]
    exact b.data j lo hi
  intro j lo hi
  by_cases eq : j = H.active
  · rw [eq]; exact localStep
  have fr := (restate_frame H t cu j).trans (if_neg eq)
  have ne : j ≠ u := by rcases pend with rfl | rfl <;> omega
  apply (b.track j lo hi).move
  · unfold counter
    rw [fr,if_neg ne,if_neg (show j ≠ 0 by omega)]
    split
    · exact root (by omega)
    · rfl
  · rw [fr]
  · rw [fr]
  · exact fun _ => ⟨restate_recs _ _ _ _,restate_recs _ _ _ _⟩

structure Grow (H G : Heap) : Prop where
  two : 2 ≤ H.active
  active : G.active = H.active
  veto : G.veto = H.veto
  st : (G.frame H.active).step = H.top.step
  cu : (G.frame H.active).cur = H.top.cur
  len : (G.frame H.active).recs.length = H.top.recs.length+1
  same : ∀ j, j ≠ H.active → G.frame j = H.frame j

theorem Grow.need (g : Grow H G) (d : Need M H H.active) : Need M G (G.active/2) := by
  rw [g.active]
  intro j up lo
  have := up.le
  rw [g.same j (by omega)]
  exact d j up.of_parent lo

theorem Grow.children (g : Grow H G) (zero : (H.frame (H.active/2)).cur = 0)
    (ne : (H.frame j).cur ≠ 0) :
    (G.frame (H.dr j)).recs = (H.frame (H.dr j)).recs ∧
      (G.frame (H.pa j)).recs = (H.frame (H.pa j)).recs := by
  have diff : H.active / 2 ≠ j := fun e => ne (e ▸ zero)
  rw [g.same (H.dr j) (by intro e; exact diff (by rw [← e,dr_half])),
      g.same (H.pa j) (by intro e; exact diff (by rw [← e,pa_half]))]
  exact ⟨rfl,rfl⟩

theorem Board.grow (b : Board l M H n u) (g : Grow H G)
    (pending : u = H.active ∨ (u = 0 ∧ count l / 2 ≤ H.active))
    (zero : (H.frame (H.active/2)).cur = 0)
    (data : DataAt l M H.active (G.frame H.active).recs) : Board l M G n 0 := by
  refine ⟨g.veto.trans b.clear,?_,?_⟩
  · intro j lo hi
    by_cases eq : j = H.active
    · rw [eq]; exact data
    · rw [g.same j eq]; exact b.data j lo hi
  intro j lo hi
  apply (b.track j lo hi).move
  · have two := g.two
    unfold counter
    by_cases eq : j = H.active
    · subst j
      have ua : u = H.active := by rcases pending with e | e <;> omega
      simp only [g.len,if_neg (show H.active ≠ 1 by omega),if_neg (show H.active ≠ 0 by omega),
        if_pos ua.symm]
      rfl
    · have ne : j ≠ u := by rcases pending with e | e <;> omega
      rw [g.same _ eq,if_neg (show j ≠ 0 by omega),if_neg ne]
  · by_cases eq : j = H.active
    · rw [eq]; exact g.st
    · rw [g.same _ eq]
  · by_cases eq : j = H.active
    · rw [eq]; exact g.cu
    · rw [g.same _ eq]
  · exact g.children zero
end
end Alias29.U2752.LogHeap.Logical.Upper
