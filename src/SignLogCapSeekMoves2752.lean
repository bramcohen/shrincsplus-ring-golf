import SignLogCapSeekInvariant2752
import SignLogCapSeekWords2752
import SignLogCapSeekTwinMove2752
import SignLogCapSeekCacheMove2752

/-! Proofs of the move propositions of the S11 seek invariant
(docs/reduction/SignLogSeekInvariant2752.md on bramcohen/astra-w18-seek): ports and
installed fields. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

private theorem fixed_word {s t : M} (fix : Fixed s t) (q : Word) (b : q.toNat < 0x18f8) :
    t.getMem q = s.getMem q :=
  fix q (by unfold fixedAddr; omega)

theorem ports_move_holds (s t : M) : ports_move s t := by
  unfold ports_move Ports Keep
  rintro ⟨sp,r27,_,_,_,_,_,m100008⟩ ⟨fix,_,_,k4,_⟩ e2 e27 h5 h10 h11 h12 m
  have k4320 : t.getMem 4320 = s.getMem 4320 := fixed_word fix 4320 (by decide)
  refine ⟨e2.trans sp,e27.trans r27,h5,h10,h11,h12,?_,?_⟩
  · rw [m,m100008,k4320]
  · rw [k4,m100008,k4320]

private theorem height_le (l : Tree) : 2^(height l+1) ≤ 128 := by
  cases l <;> decide

theorem installed_move_holds (l : Tree) (u s t : M) : installed_move l u s t := by
  unfold installed_move Installed Keep
  rintro ⟨pool,p4320,p5120,b0,b1,tb,ix,rows,frames⟩ ⟨fix,k2,k3,_,_⟩
  refine ⟨pool,(fixed_word fix 4320 (by decide)).trans p4320,
    (fixed_word fix 5120 (by decide)).trans p5120,b0,b1,tb,ix,?_,?_⟩
  · intro q hq
    rcases hq with r|r
    · exact (k3 q r.1 r.2).trans (rows q (.inl r))
    · exact (fix q (by unfold fixedAddr; omega)).trans (rows q (.inr r))
  · intro i lo hi
    have h128 : i < 128 := lt_of_lt_of_le hi (height_le l)
    obtain ⟨a0,a8,a12,a20,rest⟩ := frames i lo hi
    have R (c : ℕ) (hc : c < 64) (av : i ≠ 1 ∨ c < 24 ∨ 32 ≤ c) :=
      rd_frame k2 i c lo h128 hc av
    refine ⟨(rd_frame0 k2 i lo h128).trans a0,(R 8 (by decide) (by omega)).trans a8,
      (R 12 (by decide) (by omega)).trans a12,(R 20 (by decide) (by omega)).trans a20,?_⟩
    by_cases top : i < 2^height l
    · rw [if_pos top] at rest ⊢
      exact ⟨(R 16 (by decide) (by omega)).trans rest.1,
        (mem_frame k2 i 32 lo h128 (by decide) (by decide) (by omega)).trans rest.2⟩
    · rw [if_neg top] at rest ⊢
      exact ⟨(R 16 (by decide) (by omega)).trans rest.1,(R 40 (by decide) (by omega)).trans rest.2⟩

/-- Keep gives the slot-and-frame keep: Fixed covers memory from 0x104000 up. -/
theorem Keep.slot {s t : M} (k : Keep s t) : SlotKeep s t :=
  ⟨fun q b => k.1 q (by unfold fixedAddr; omega),k.2.1⟩

theorem suspended_move_holds (l : Tree) (n : Counts) (s t : M) : suspended_move l n s t :=
  fun hs k => Suspended.move k.slot hs

theorem twins_move_holds (l : Tree) (n : Counts) (s t : M) : twins_move l n s t :=
  fun hs tw k => Twins.move k.slot k.2.2.2.2 hs tw

theorem Keep.window {s t : M} (k : Keep s t) : WindowKeep s t :=
  fun q lo hi => k.1 q (by unfold fixedAddr; omega)

/-! cache_move and trees_move as stated in the note are missing a premise: the index
bytes of the installed table bound where cache records lie. `Installed l u s` carries
them and is part of J, so the moves below take it. -/

theorem cache_move_inst (l : Tree) (h : Hash) (u s t : M) (inst : Installed l u s) :
    cache_move l h u s t :=
  fun c k => Cache.move k.window inst.2.2.2.2.2.2.1 c

theorem trees_move_inst (l : Tree) (h : Hash) (u : M) (n : Counts) (s t : M)
    (inst : Installed l u s) : trees_move l h u n s t := by
  intro pool hs tr k
  have frame := k.1.framePool pool
  intro i hn j hj
  have hc := (hs i hn).1
  obtain ⟨et,al,tg,rest⟩ := tr i hn j hj
  obtain ⟨et',al'⟩ := frame.move et al
  refine ⟨et',al',?_,?_⟩
  · show tag l t i j = w (valueAt t (slot l i j) % md l (i/2))
    rw [tag_keep k.slot.slots hn.2 (show j < cap l i by omega),valueAt_keep k.slot hn.2 (show j < cap l i by omega)]
    exact tg
  · by_cases top : i < 2^height l
    · rw [if_pos top] at rest ⊢
      have h2 : 2*i+1 < 2^(height l+1) := by rw [Nat.pow_succ]; omega
      have cl := (hs (2*i) ⟨by have := hn.1; omega,by omega⟩).1
      have cr := (hs (2*i+1) ⟨by have := hn.1; omega,h2⟩).1
      exact joinEq_keep k.slot top (by omega) cl cr rest
    · rw [if_neg top] at rest ⊢
      have lo : 2^height l ≤ i := by omega
      have ct := cap_tip l lo hn.2
      exact tipEq_keep k.slot k.window hn.2 (by omega) (tip_small l lo hn.2)
        inst.2.2.2.2.2.1 (by omega) rest

private theorem records_keep {s t : M} {ps : List Word} {xs : List RowLabel}
    (same : ∀ q ∈ ps, t.getMem q = s.getMem q ∧ t.getMem (q+8) = s.getMem (q+8))
    (r : List.Forall₂ (Record s) ps xs) : List.Forall₂ (Record t) ps xs := by
  induction r with
  | nil => exact .nil
  | @cons q x qs ys hd _ ih =>
    refine .cons ?_ (ih (fun y hy => same y (List.mem_cons_of_mem _ hy)))
    obtain ⟨e0,e8⟩ := same q List.mem_cons_self
    unfold Record at hd ⊢
    rw [e0,e8]
    exact hd

theorem chainAt_keep {l : Tree} {n : Counts} {s t : M} (k : SlotKeep s t) {i : ℕ}
    (hi : i < 2^(height l+1)) (hc : n i ≤ cap l i) (z : Word) :
    chainAt l t n i z = chainAt l s n i z := by
  unfold chainAt entries
  apply List.filter_congr
  intro q hq
  simp only [List.mem_map,List.mem_range] at hq
  obtain ⟨a,ha,rfl⟩ := hq
  have e : rd t (slot l i a + 24) = rd s (slot l i a + 24) :=
    rd_slot k.slots l hi (show a < cap l i by omega) (by decide)
  rw [e]

theorem planted_keep {l : Tree} {p : Place} {s t : M} {b : Bool} {xs : List RowLabel}
    {base : Word} {ps : Fin 128 → List Word} {ends : Fin 128 → Word}
    (k : Keep s t) (pool : Pool (area l)) (a : Planted (area l) l p s b xs base ps ends) :
    Planted (area l) l p t b xs base ps ends := by
  have high : FixedFrom (Site.owner l).floorAddr s t := fun q hq =>
    k.2.1 q (by simp only [Site.floorAddr] at hq; omega)
      (by rintro rfl; simp only [Site.floorAddr] at hq; exact absurd hq (by decide))
  refine ⟨?_,a.bank.move high,a.trees.move (k.1.framePool pool),a.cells⟩
  rw [← a.ptr]
  apply rd_congr
  apply k.2.1
  · cases l <;> cases b <;> decide
  · cases l <;> cases b <;> decide

/-! banks_move as stated needs the two root children's counts within capacity, which
`Suspended` gives; J carries it. -/
theorem banks_move_susp (l : Tree) (p : Place) (n : Counts) (k : Nat) (s t : M)
    (hs : Suspended l n s) : banks_move l p n k s t := by
  intro pool bk kp
  have node2 : node l 2 := ⟨le_rfl,by cases l <;> decide⟩
  have node3 : node l 3 := ⟨by decide,by cases l <;> decide⟩
  refine ⟨bk.1,fun b => ?_⟩
  obtain ⟨xs,ds,rec,pl,len⟩ := bk.2 b
  have side : ∀ i, node l i → n i ≤ cap l i → ∀ (pl' : Planted (area l) l p s b xs (lim l i)
      (fun z => chainAt l s n i (w z.val)) ds) (rec' : List.Forall₂ (Record s) (entries l n i) xs)
      (len' : ∀ z : Fin 128, (chainAt l s n i (w z.val)).length ≤ 256),
      List.Forall₂ (Record t) (entries l n i) xs ∧
      Planted (area l) l p t b xs (lim l i) (fun z => chainAt l t n i (w z.val)) ds ∧
      ∀ z : Fin 128, (chainAt l t n i (w z.val)).length ≤ 256 := by
    intro i hn hc pl' rec' len'
    have same : (fun z : Fin 128 => chainAt l t n i (w z.val)) =
        (fun z => chainAt l s n i (w z.val)) :=
      funext fun z => chainAt_keep kp.slot hn.2 hc _
    refine ⟨records_keep ?_ rec',?_,?_⟩
    · intro q hq
      unfold entries at hq
      simp only [List.mem_map,List.mem_range] at hq
      obtain ⟨a,ha,rfl⟩ := hq
      have h0 := mem_slot kp.slots l hn.2 (show a < cap l i by omega) (c := 0) (by decide) (by decide)
      have h8 : t.getMem (slot l i a + 8) = s.getMem (slot l i a + 8) :=
        mem_slot kp.slots l hn.2 (show a < cap l i by omega) (c := 8) (by decide) (by decide)
      exact ⟨by simpa only [show BitVec.ofNat 64 0 = (0 : Word) from rfl,add_zero] using h0,h8⟩
    · rw [same]; exact planted_keep kp pool pl'
    · intro z; rw [chainAt_keep kp.slot hn.2 hc]; exact len' z
  cases b
  · exact side 3 node3 (hs 3 node3).1 pl rec len
  · exact side 2 node2 (hs 2 node2).1 pl rec len

#print axioms ports_move_holds
#print axioms cache_move_inst
#print axioms trees_move_inst
#print axioms banks_move_susp
#print axioms suspended_move_holds
#print axioms twins_move_holds
#print axioms installed_move_holds
end Alias29.U2752.LogHeads.Bucket.Site.S11
