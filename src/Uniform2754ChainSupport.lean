import Uniform2754ChainCompactFullSupply

/-! Group successor checks by (k,x,y). For m=t+l and C=cap-k-x-y,
the successor has w'=h-l and (after the first two blocks) span C-m.
A low tag can be needed only if h<C or m=C. A high tag requires h>0
and m<C. The two addresses are independent of both h and w. -/
namespace Uniform2754.ChainCompact.Full.Batch
open Uniform2754.Small
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

namespace Successor

def free (q k x y : ℕ) := Page.cap q - k - x - y

def tagged (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  decide (2^52 ≤ Page.code p q b s high)

def heads (p : Page.Store) (q b k x y : ℕ) :=
  (List.range (if b ≤ 1 then 1 else free q k x y + 1)).filter fun h =>
    let s : Mix.State := ⟨k,x,y,h,0⟩
    tagged p q b s false || (decide (3 ≤ b) && tagged p q b s true)

theorem head_mem (p : Page.Store) (q b : ℕ) (s : Mix.State)
    (hs : Page.support p q b s) (hb : b < 11) :
    s.h ∈ heads p q b s.k s.x s.y := by
  have cnt := hs.2.1
  unfold Mix.count at cnt
  have live := hs.2.2.2.2.2 (by omega)
  refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩
  · have early := hs.2.2.2.1
    unfold free
    split <;> omega
  simp only [Bool.or_eq_true,Bool.and_eq_true,tagged,decide_eq_true_eq]
  by_cases hw : s.w = 0
  · exact .inl (live.1 (.inl hw))
  have early := hs.2.2.2.2.1
  exact .inr ⟨by omega,live.2 (by omega)⟩

/-- One sparse list for the union of all five roles. Test the plain
row first, so a plain hit needs no lookups of marked rows. -/
def outcomes (blob : Blob) (j k m : ℕ) :=
  let n := k+m
  let nonzero := fun a c r => End.rawAt n (blob j k r m) a c != 0
  ((List.range (n+1)).flatMap fun a =>
    (List.range (n+1-a)).map fun c => (a,c)).filter fun z =>
      nonzero z.1 z.2 0 || nonzero z.1 z.2 1 || nonzero z.1 z.2 2 ||
      nonzero z.1 z.2 5 || nonzero z.1 z.2 6

theorem outcome_mem (blob : Blob) (j k m r : ℕ) (o : Mix.Outcome)
    (hr : r=0 ∨ ChainDetailed.marker r)
    (ho : o ∈ End.cells (k+m) (blob j k r m)) :
    (o.a,o.b) ∈ outcomes blob j k m := by
  obtain ⟨le,eq,ne⟩ := (End.member ..).mp ho
  rw [eq] at ne
  apply List.mem_filter.mpr
  constructor
  · refine List.mem_flatMap.mpr ⟨o.a,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨o.b,List.mem_range.mpr (by omega),rfl⟩
  simp only [Bool.or_eq_true,bne_iff_ne]
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> tauto

def check (p : Page.Store) (q b k x y m : ℕ) (lo hi : Bool) (z : ℕ × ℕ) :=
  let next : Mix.State := ⟨k+m-z.1-z.2,y+z.2,z.1,x,0⟩
  (!lo || tagged p q (b+1) next false) && (!hi || tagged p q (b+1) next true)

def bound (q b k x y : ℕ) :=
  if b=0 then 0 else min 4 (min (8-k) (free q k x y))

def needLow (hs : List ℕ) (C m : ℕ) :=
  decide (m=C) || hs.any fun h => decide (h<C)

def needHigh (hs : List ℕ) (C m : ℕ) :=
  decide (m<C) && hs.any fun h => decide (0<h)

end Successor

open Successor

def groupSupport (blob : Full.Blob) (p : Page.Store) (q u b k x y : ℕ) : Bool :=
  if b=10 then true else
  let hs := heads p q b k x y
  if hs=[] then true else
  let C := free q k x y
  (List.range (Successor.bound q b k x y+1)).all fun m =>
    (outcomes blob (Packed.shape u b) k m).all
      (check p q b k x y m (needLow hs C m) (needHigh hs C m))

namespace Successor

theorem next_tags (blob : Full.Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (hs : Page.support p q b s) (hb : b<11)
    (ok : groupSupport blob p q u b s.k s.x s.y = true)
    (t l r : ℕ) (hl : l ≤ s.h) (hd : detailed q b s t l)
    (hr : r=0 ∨ ChainDetailed.marker r) (o : Mix.Outcome)
    (ho : o ∈ End.cells (s.k+(t+l)) (blob (Packed.shape u b) s.k r (t+l))) :
    Page.support p q (b+1) (Mix.next s t l o) := by
  have size := (End.member ..).mp ho |>.1
  obtain ⟨hk,hm,hc,hz⟩ := hd
  have he := hs.2.2.1
  have hh := hs.2.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [Mix.next]; omega
  · rw [Mix.next_count _ _ _ _ hl (by omega)]
    omega
  · omega
  · simp only [Mix.next]; omega
  · simp only [Mix.next]; omega
  intro last
  let C := free q s.k s.x s.y
  let H := heads p q b s.k s.x s.y
  have mem : s.h ∈ H := head_mem p q b s hs hb
  have ne : H ≠ [] := by intro e; rw [e] at mem; simp at mem
  have le : t+l ≤ bound q b s.k s.x s.y := by
    unfold bound free
    split <;> omega
  unfold H at ne
  simp only [groupSupport,if_neg (show b ≠ 10 by omega),if_neg ne] at ok
  have selected := List.all_eq_true.mp ok (t+l) (List.mem_range.mpr (by omega))
  have e := List.all_eq_true.mp selected _ (outcome_mem _ _ _ _ _ o hr ho)
  simp only [check,Bool.and_eq_true] at e
  have span : Page.span q (b+1) (Mix.next s t l o) =
      if b<2 then 0 else C-(t+l) := by
    simp only [Page.span,End.endWidth,End.used,Mix.next,C,free]
    split_ifs <;> omega
  have tags (high : Bool) (h : tagged p q (b+1)
      ⟨s.k+(t+l)-o.a-o.b,s.y+o.b,o.a,s.x,0⟩ high = true) :
      Page.present p q (b+1) (Mix.next s t l o) high := by
    simp only [Mix.next,Nat.add_assoc]
    unfold Page.present
    exact of_decide_eq_true h
  constructor
  · intro low
    rw [span] at low
    simp only [Mix.next] at low
    have need : t+l=C ∨ s.h<C := by
      simp only [C,free] at low ⊢
      split at low <;> omega
    have active : needLow H C (t+l) = true := by
      simp only [needLow,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq]
      exact need.imp_right fun a => ⟨s.h,mem,a⟩
    apply tags
    have h := e.1
    unfold H C at active
    rw [active] at h
    exact h
  · intro high
    simp only [Mix.next] at high
    have lt : t+l<C := by unfold C free; omega
    have active : needHigh H C (t+l) = true := by
      simp only [needHigh,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
      exact ⟨lt,s.h,mem,by omega⟩
    apply tags
    have h := e.2
    unfold H C at active
    rw [active] at h
    exact h

end Successor

theorem groupSupport_ok (blob : Full.Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (hs : Page.support p q b s) (hb : b<11)
    (ok : groupSupport blob p q u b s.k s.x s.y = true) :
    ChainDetailed.Available blob p q u b s := by
  intro t _ l hl hd
  have load (r : ℕ) (hr : r=0 ∨ ChainDetailed.marker r) :
      ChainDetailed.loaded blob p q u b s t l r := by
    apply Full.loaded
    apply List.all_eq_true.mpr
    intro o ho
    exact decide_eq_true (next_tags blob p q u b s hs hb ok t l r hl hd hr o ho)
  exact ⟨fun _ _ => load 0 (.inl rfl),fun _ r hr => load r (.inr hr),
    fun _ _ _ => load 1 (.inr (.inl rfl))⟩

#print axioms groupSupport_ok
end Uniform2754.ChainCompact.Full.Batch
