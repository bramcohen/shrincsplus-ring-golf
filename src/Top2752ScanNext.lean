import Top2752ScanFill
import Top2752ScanTip

/-!
# Every subtree visit simulates `nextP`

For each represented subtree a visit spends at most the remaining step and
block allowances. When it appends an entry, the unused allowances cover
the next visit. This is the nonroot induction of KeygenFuel2752.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

private theorem big : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem loc18 (b : Word) : TopCombine.loc b 159 = TopSeek.loc (TopCombine.loc b 141) 18 := by
  rw [TopSeek.loc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off,
    BitVec.add_assoc]; rfl

theorem loc99 (b : Word) : TopCombine.loc b 240 = TopSeek.loc (TopCombine.loc b 141) 99 := by
  rw [TopSeek.loc, TopCombine.loc, TopCombine.loc, TopCombine.off, TopCombine.off,
    BitVec.add_assoc]; rfl

theorem visit_mono {im : Image} {base : Word} {T : Leaves} {S : Shape} {V V' : Nat}
    (h : Visit im base T S V) (hV : V ≤ V') : Visit im base T S V' :=
  fun s st E a b c d e => (h s st E a b c d e).conseq hV (fun _ _ _ h _ => h)

theorem nodup_snoc_iff (L : List FieldTree.Node) (a : FieldTree.Node) :
    (L ++ [a]).Nodup ↔ L.Nodup ∧ a ∉ L := by
  rw [List.nodup_append]; simp
  intro _
  exact ⟨fun h ha => h a ha rfl, fun h b hb e => h (e ▸ hb)⟩

theorem tw_snoc (L : List FieldTree.Node) (a : FieldTree.Node) (B : Bool) :
    (if a ∈ L then (1 : Word) else twinWord (!decide L.Nodup || B)) =
      twinWord (!decide (L ++ [a]).Nodup || B) := by
  have iff := nodup_snoc_iff L a
  by_cases ha : a ∈ L
  · have h : ¬ (L ++ [a]).Nodup := fun h => (iff.1 h).2 ha
    simp [twinWord, ha, h]
  · rw [if_neg ha]
    by_cases hn : L.Nodup
    · have h : (L ++ [a]).Nodup := iff.2 ⟨hn, ha⟩
      simp [hn, h]
    · have h : ¬ (L ++ [a]).Nodup := fun h => hn (iff.1 h).1
      simp [hn, h]

theorem tw_snoc3 (L : List FieldTree.Node) (a : FieldTree.Node) (x y e : Bool) :
    (if a ∈ L then (1 : Word) else twinWord (x || y || (!decide L.Nodup || e))) =
      twinWord (!decide (L ++ [a]).Nodup || x || y || e) := by
  have h := tw_snoc L a (x || y || e)
  have e1 : (x || y || (!decide L.Nodup || e)) = (!decide L.Nodup || (x || y || e)) := by
    cases x <;> cases y <;> cases e <;> cases (decide L.Nodup) <;> rfl
  have e2 : (!decide (L ++ [a]).Nodup || x || y || e) = (!decide (L ++ [a]).Nodup || (x || y || e)) := by
    cases x <;> cases y <;> cases e <;> cases (decide (L ++ [a]).Nodup) <;> rfl
  rw [e1, e2]; exact h

theorem tw_join (n a b e : Bool) : twinWord (n || a || b || e) = twinWord (a || b || (n || e)) := by
  cases n <;> cases a <;> cases b <;> cases e <;> rfl

theorem node_keep {m m' : MachineState} {j c : Nat} {es : List Ent} {lr : Nat → Ent → Nat × Nat}
    (h0 : m'.getMem (frameAt j 0) = m.getMem (frameAt j 0))
    (hs : ∀ i < c, ∀ k < 4, m'.getMem (slotAt j i + BitVec.ofNat 64 (8 * k)) =
      m.getMem (slotAt j i + BitVec.ofNat 64 (8 * k)))
    (h : Node m j es lr c) : Node m' j es lr c :=
  ⟨by rw [startOf, half, h0]; exact h.start, by rw [endOf, half, h0]; exact h.finish, h.bound,
    h.small, fun i hi => slot_congr (fun k hk => hs i (lt_of_lt_of_le hi h.bound) k hk) (h.slots i hi)⟩

theorem own_touch {S : Shape} (w : Wf S) {j c : Nat} (hj : 1 ≤ j) (hj' : j < 824)
    (d : j ∉ S.nodes) (hc : c ≤ HT3.Frames.capacity j) {p : Word} (h : Own j c p) : ¬ Touch S p := by
  rintro (b | ⟨i, hi, a⟩)
  · exact (own_area hj' (show 0 < 824 by decide) (by omega) hc h).2 b
  · exact (own_area hj' (wf_nodes S w i hi).2 (fun e => d (e ▸ hi)) hc h).1 a

theorem writes_touch {S : Shape} {j c : Nat} (hj : j ∈ S.nodes) (hc : c ≤ HT3.Frames.capacity j)
    {p : Word} (h : Writes j c p) : Touch S p := by
  rcases h with b | e | ⟨a1, a2⟩
  · exact Or.inl b
  · exact Or.inr ⟨j, hj, Or.inl e⟩
  · exact Or.inr ⟨j, hj, Or.inr (Or.inr ⟨a1, by omega⟩)⟩

theorem writes_foot {S : Shape} (w : Wf S) {j c : Nat} (hj : j < 824) (d : j ∉ S.nodes)
    (hc : c ≤ HT3.Frames.capacity j) {p : Word} (h : Writes j c p) (f : Foot S p) : False := by
  obtain ⟨na, nb⟩ := foot_out hj S w d p f
  rcases h with b | e | ⟨a1, a2⟩
  · exact nb b
  · exact na (Or.inl e)
  · exact na (Or.inr (Or.inr ⟨a1, by have := hc; omega⟩))

theorem writes24 {j c : Nat} (hj : j < 824) :
    ¬ Writes j c (frameAt j 24) := by
  have f := frame_nat hj (show 24 < 64 by decide)
  obtain ⟨L1, -⟩ := big j hj
  rintro (⟨-, b⟩ | e | ⟨a1, -⟩)
  · omega
  · have := congrArg BitVec.toNat e; rw [f, addr_nat' hj] at this; omega
  · omega

theorem fair_cost {a b c d : Nat} (h1 : b ≤ 4 * a + 130 * c) (h2 : c ≤ a) :
    Fair ⟨a, b, c, d⟩ := ⟨h1, h2⟩

variable {im : Image} {b : Word}

/-! ### A tip -/

theorem visit_tip (c : HT3.Matched.Blocks im b) (T : Leaves) {j : Nat} (w : Wf (.tip j)) :
    PricedVisit im (TopCombine.loc b 141) T (.tip j) := by
  intro s st E pc p4 ctx rep tw
  have hj : 412 ≤ j := w.1
  have hj' : j < 824 := w.2
  cases st with
  | join _ _ _ _ _ => exact rep.elim
  | tip es =>
  have node : Node s j es tipLR 5 := rep
  obtain ⟨L1, L3⟩ := big j hj'
  rw [cap_tip hj] at L3
  simp only [nextP]
  by_cases len : es.length < 5
  · rw [if_pos len]
    have run := tip_step c T hj hj' pc p4 ctx.root ctx.mode ctx.ports node len
      (ctx.statics j (by omega) hj') (ctx.statics (j / 2) (by omega) (by omega))
      (ctx.leaves j hj hj') ctx.tree
    refine (SimRun.bind run (P₂ := fun _ e _ t r c => VisitOut (TopCombine.loc b 141)
        T (.tip j) (.tip es) E s t r ∧ Fair c ∧ c.blocks = 0 ∧
        r = (true, .tip (es ++ [e]))) (m₂ := 0) ?_).conseq (by rw [fuelV]; omega) ?_
    · rintro t e c₁ ⟨tpc, ins, -⟩ -
      refine (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl ?_
      rintro u r cost ⟨hu, hr, rfl⟩ -
      refine ⟨?_, fair_zero, rfl, hr⟩
      rw [hu, hr]
      have tw' : ∀ p, ¬ Touch (.tip j) p → ¬ Writes j 5 p := fun p hp hw =>
        hp (writes_touch (List.mem_singleton_self j) (by rw [cap_tip hj]) hw)
      have regs : RegsPreserved visitRegs s t :=
        fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
      refine ⟨Ctx.keep w ctx regs (fun p hp => ins.mem p (tw' p hp)) (ins.tree.trans ctx.tree), regs,
        fun p hp => ins.mem p (tw' p hp), ins.node, ?_, by simp [St.es],
        fun _ => ⟨by rw [tpc, loc18], ins.frame⟩, fun h => by simp at h⟩
      rw [ins.twins, tw]
      show _ = twinWord (!decide ((es ++ [e]).map Ent.v).Nodup || E)
      rw [List.map_append, List.map_cons, List.map_nil]
      exact tw_snoc _ _ E
    · rintro t r cost ⟨u, e, c₁, c₂, ⟨-, -, kk, hk, ce⟩, -, ⟨h, f2, zero, rfl⟩, hs, e2⟩ -
      rw [e2, ce]
      refine ⟨h, (Fair.add (Fair.add (fair_cost (by omega) (by omega))
        (Fair.add (fair_cost (by omega) (by omega)) (fair_cost (by omega) (by omega)))) f2), ?_⟩
      simp only [Credit, fuelV, fuelQ, ExecCost.add, List.length_append, List.length_cons,
        List.length_nil]
      omega
  · rw [if_neg len]
    have nb := node.bound
    obtain ⟨u, run, upc, u4, k⟩ := seek_full c.scan pc (by omega) hj' p4 ctx.root
      (ctx.statics j (by omega) hj') node.finish (by omega)
      (by rw [Uniform2752.Top.cap, if_neg (by omega)]; omega)
    refine (SimRun.of_steps_val _ run).conseq (by rw [fuelV]; omega) ?_
    rintro t r cost ⟨hu, hr, rfl⟩ -
    refine ⟨?_, fair_steps run, by rw [hr]; exact ⟨Nat.zero_le _, fun h => by cases h⟩⟩
    rw [hu, hr]
    have m := getMem_of_mem k.mem
    have regs : RegsPreserved visitRegs s u :=
      fun r hr => k.regs r (fun h => hr (List.mem_append_right _ h))
    exact ⟨Ctx.keep w ctx regs (fun p _ => m p) ((m _).trans ctx.tree), regs, fun p _ => m p,
      Rep.congr _ _ (fun p _ => m p) rep, (k.regs .x26 (by decide)).trans tw, by simp,
      fun h => by simp at h, fun _ => upc⟩

/-! ### A join -/

theorem touch_sub {j : Nat} {l r : Shape} {p : Word} :
    (Touch l p ∨ Touch r p ∨ p = frameAt j 24) → Touch (.join j l r) p := by
  rintro (h | h | rfl)
  · rcases h with b | ⟨i, hi, a⟩
    · exact Or.inl b
    · exact Or.inr ⟨i, List.mem_cons_of_mem _ (List.mem_append_left _ hi), a⟩
  · rcases h with b | ⟨i, hi, a⟩
    · exact Or.inl b
    · exact Or.inr ⟨i, List.mem_cons_of_mem _ (List.mem_append_right _ hi), a⟩
  · exact Or.inr ⟨j, List.mem_cons_self, Or.inr (Or.inl rfl)⟩

/-- The continuation of a fill uses at most one block. A successful fill
is the only way to insert a new entry at this join. -/
def InsertPrice (es : List Ent) (a : Bool × Half) (y : Bool × St) (c : ExecCost) : Prop :=
  c.blocks ≤ 1 ∧ (y.1 = true → a.1 = true ∧
    ∃ e q, y.2 = .join (es ++ [e]) a.2.l a.2.r a.2.s q)

private theorem join_credit {j : Nat} {l r : Shape} {es : List Ent}
    {x : Half} {a : Bool × Half} {y : Bool × St} {c₁ c₂ : ExecCost}
    (len : es.length < capAt j)
    (fill : Credit (idleV l r x + drawPrice l r) (idleQ l r x) a.1
      (idleV l r a.2) (idleQ l r a.2) c₁)
    (insert : InsertPrice es a y c₂) (cost : c₂.steps ≤ pairPrice j) :
    Credit (fuelV (.join j l r) (.join es x.l x.r x.s x.q))
      (fuelQ (.join j l r) (.join es x.l x.r x.s x.q)) y.1
      (fuelV (.join j l r) y.2) (fuelQ (.join j l r) y.2) (c₁.add c₂) := by
  obtain ⟨fb, ff⟩ := fill
  obtain ⟨ib, ii⟩ := insert
  change Credit (idleV l r x + (capAt j - es.length) * (drawPrice l r + pairPrice j))
    (idleQ l r x + (capAt j - es.length)) _ _ _ _
  refine ⟨by simp only [ExecCost.add]; omega, fun hit => ?_⟩
  obtain ⟨ok, e, q, hy⟩ := ii hit
  obtain ⟨fs, fq⟩ := ff ok
  rw [hy, fuelV, fuelQ, List.length_append, List.length_singleton]
  have pay : (capAt j - es.length) * (drawPrice l r + pairPrice j) =
      (capAt j - (es.length + 1)) * (drawPrice l r + pairPrice j) +
        (drawPrice l r + pairPrice j) := by
    rw [← Nat.succ_mul, show (capAt j - (es.length + 1)).succ = capAt j - es.length by omega]
  simp only [ExecCost.add, idleV, idleQ, room] at fs fq ⊢
  omega

theorem visit_join (c : HT3.Matched.Blocks im b) (T : Leaves) {j : Nat} {l r : Shape}
    (w : Wf (.join j l r)) (nd : (Shape.join j l r).nodes.Nodup)
    (vl : PricedVisit im (TopCombine.loc b 141) T l)
    (vr : PricedVisit im (TopCombine.loc b 141) T r) :
    PricedVisit im (TopCombine.loc b 141) T (.join j l r) := by
  intro s st E pc p4 ctx rep tw
  obtain ⟨hj, hj2, tl, tr, wl, wr⟩ := id w
  rw [Shape.nodes, List.nodup_cons, List.nodup_append] at nd
  obtain ⟨ni, -, -, dis⟩ := nd
  have k : Kids j l r := ⟨by omega, hj2, wl, wr, tl, tr,
    fun h => ni (List.mem_append_left _ h), fun h => ni (List.mem_append_right _ h),
    fun i hl hr => dis i hl i hr rfl⟩
  cases st with
  | tip _ => exact rep.elim
  | join es lst rst ss q =>
  obtain ⟨node, rl, rr, cur⟩ := rep
  obtain ⟨L1, L3⟩ := big j (by omega)
  have cj : HT3.Frames.capacity j = capAt j := capacity_eq hj
  rw [cj] at L3
  have nb := node.bound
  simp only [nextP]
  by_cases len : es.length < capAt j
  · rw [if_pos len]
    rw [← fillP_succ T j l r (l.cap + r.cap) ⟨lst, rst, ss, q⟩ (by unfold room; dsimp only; omega)]
    have a : At (TopCombine.loc b 141) T j l r (!decide (es.map Ent.v).Nodup || E) s
        ⟨lst, rst, ss, q⟩ :=
      ⟨pc, p4, ctx, rl, rr, cur, by rw [tw]; exact tw_join _ _ _ _,
        Or.inr ⟨hj, es.length, node.finish, len⟩⟩
    have fr := fill_run c.scan k vl vr a (f := l.cap + r.cap) (by unfold room; dsimp only; omega)
    refine (SimRun.bind fr (P₂ := fun _ a _ t y c => VisitOut (TopCombine.loc b 141) T
        (.join j l r) (.join es lst rst ss q) E s t y ∧ Fair c ∧ InsertPrice es a y c)
        (m₂ := pairPrice j) ?_).conseq ?_ ?_
    · rintro t y c₁ ⟨h, -⟩ _
      obtain ⟨yb, x⟩ := y
      have memT (p : Word) (hp : ¬ Touch (.join j l r) p) : t.getMem p = s.getMem p :=
        h.mem p (fun h' => hp (touch_sub (Or.inl h'))) (fun h' => hp (touch_sub (Or.inr (Or.inl h'))))
          (fun e => hp (touch_sub (Or.inr (Or.inr e))))
      have own (p : Word) (ho : Own j (capAt j) p) (h24 : p ≠ frameAt j 24) :
          t.getMem p = s.getMem p :=
        h.mem p (own_touch wl (by omega) (by omega) k.dl (by rw [cj]) ho)
          (own_touch wr (by omega) (by omega) k.dr (by rw [cj]) ho) h24
      have f24 : frameAt j 0 ≠ frameAt j 24 := fun e => by
        have := congrArg BitVec.toNat e
        rw [frame_nat (by omega) (by decide), frame_nat (by omega) (by decide)] at this; omega
      have nodeT : Node t j es (joinLR j) (capAt j) := node_keep (own _ (Or.inl rfl) f24)
        (fun i hi k' hk => own _ (Or.inr (Or.inr ⟨i, hi, k', hk, rfl⟩)) (fun e => by
          have := congrArg BitVec.toNat e
          rw [slot_nat (by omega) (by omega), frame_nat (by omega) (by decide)] at this
          have := addr_lt (j := j) (by omega)
          rw [addr_nat' (by omega)] at this
          omega)) node
      cases yb
      · obtain ⟨tpc, curT, -⟩ := h.miss rfl
        split
        · rename_i heq _; simp at heq
        · refine (SimRun.of_steps_val _ (Steps.refl t)).conseq (Nat.zero_le _) ?_
          rintro u y cost ⟨hu, hy, rfl⟩ -
          refine ⟨?_, fair_zero, by rw [hy]; exact ⟨by decide, fun h => by cases h⟩⟩
          rw [hu, hy]
          exact ⟨h.ctx, h.regs, memT, ⟨nodeT, h.left, h.right, curT⟩,
            by rw [h.twins]; exact (tw_join _ _ _ _).symm, by simp [St.es],
            fun h' => by simp at h', fun _ => tpc⟩
      · obtain ⟨p, q', hq, hpc, h4, h17, h18, p1, p2, curT⟩ := h.hit rfl
        dsimp only at p1 p2 hq
        split
        · rename_i p0 q0 _ heq
          dsimp only at heq
          rw [hq] at heq
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          obtain ⟨_, nX⟩ := rep_node l x.l h.left
          obtain ⟨_, nY⟩ := rep_node r x.r h.right
          rw [tl] at nX
          rw [tr] at nY
          have bX := nX.bound
          have bY := nY.bound
          have eX : x.l.at' p.1 = x.l.es[p.1].v := by
            unfold St.at'; rw [List.getD_eq_getElem _ _ p1]
          have eY : x.r.at' p.2 = x.r.es[p.2].v := by
            unfold St.at'; rw [List.getD_eq_getElem _ _ p2]
          have run := pair_step c hj hj2 (by rw [loc99]; exact hpc) h4 h.ctx.root h.ctx.mode
            h.ctx.ports nodeT len (h.ctx.statics j (by omega) (by omega))
            (h.ctx.statics (j / 2) (by omega) (by omega)) h.ctx.tree x.l x.r
            (by rw [← tl, cap_top l wl]; omega) (by rw [← tr, cap_top r wr]; omega) h17 h18
            (by rw [eX]; exact nX.small _ (List.getElem_mem p1))
            (by rw [eY]; exact nY.small _ (List.getElem_mem p2))
            (by rw [eX]; exact (nX.slots p.1 p1).lo) (by rw [eX]; exact (nX.slots p.1 p1).hi)
            (by rw [eY]; exact (nY.slots p.2 p2).lo) (by rw [eY]; exact (nY.slots p.2 p2).hi)
          refine (SimRun.bind run (P₂ := fun _ e _ t y c => VisitOut (TopCombine.loc b 141) T
              (.join j l r) (.join es lst rst ss q) E s t y ∧ Fair c ∧ c.blocks = 0 ∧
              y = (true, .join (es ++ [e]) x.l x.r x.s q')) (m₂ := 0) ?_).conseq
            (by unfold pairPrice; omega) ?_
          · rintro u e c₂ ⟨upc, ins, -⟩ -
            refine (SimRun.of_steps_val _ (Steps.refl u)).conseq le_rfl ?_
            rintro v y cost ⟨hv, hy, rfl⟩ -
            refine ⟨?_, fair_zero, rfl, hy⟩
            rw [hv, hy]
            have nw : ∀ p, ¬ Touch (.join j l r) p → ¬ Writes j (capAt j) p := fun p hp hw =>
              hp (writes_touch List.mem_cons_self (by rw [cj]) hw)
            have regs : RegsPreserved visitRegs t u :=
              fun r hr => ins.regs r (fun h => hr (List.mem_append_left _ h))
            have keepF {S : Shape} (wS : Wf S) (dS : j ∉ S.nodes) {st' : St} (hS : Rep t S st') :
                Rep u S st' :=
              Rep.congr S st' (fun p hp => ins.mem p (fun hw =>
                writes_foot wS (by omega) dS (by rw [cj]) hw hp)) hS
            refine ⟨Ctx.keep w h.ctx regs (fun p hp => ins.mem p (nw p hp))
                (ins.tree.trans h.ctx.tree), h.regs.trans regs (fun _ h => h) (fun _ h => h),
              fun p hp => (ins.mem p (nw p hp)).trans (memT p hp),
              ⟨ins.node, keepF wl k.dl h.left, keepF wr k.dr h.right,
                cursor_congr (ins.mem _ (writes24 (by omega))) curT⟩, ?_, by simp [St.es],
              fun _ => ⟨by rw [upc, loc18], ins.frame⟩, fun h' => by simp at h'⟩
            rw [ins.twins, h.twins]
            show _ = twinWord (!decide ((es ++ [e]).map Ent.v).Nodup || x.l.twins || x.r.twins || E)
            rw [List.map_append, List.map_cons, List.map_nil]
            exact tw_snoc3 _ _ _ _ _
          · rintro u y cost ⟨v, e, c₂, c₃, ⟨-, -, kk, -, ce⟩, -, ⟨hh, f3, zero, rfl⟩, -, e3⟩ -
            rw [e3, ce]
            exact ⟨hh, Fair.add (fair_cost (by omega) (by omega)) f3,
              by simp only [ExecCost.add]; omega, fun _ => ⟨rfl, e, q', rfl⟩⟩
        · rename_i hno
          exact (hno p q' rfl hq).elim
    · change _ ≤ idleV l r ⟨lst, rst, ss, q⟩ +
        (capAt j - es.length) * (drawPrice l r + pairPrice j)
      have h := Nat.mul_le_mul_right (drawPrice l r + pairPrice j)
        (show 1 ≤ capAt j - es.length by omega)
      rw [one_mul] at h
      omega
    · rintro u y cost ⟨t, a', c₁, c₂, ⟨-, f1, bill⟩, -, ⟨hh, f2, ins⟩, price, e⟩ -
      rw [e]
      exact ⟨hh, f1.add f2, join_credit (x := ⟨lst, rst, ss, q⟩) len bill ins price⟩
  · rw [if_neg len]
    obtain ⟨u, run, upc, u4, kp⟩ := seek_full c.scan pc hj (by omega) p4 ctx.root
      (ctx.statics j (by omega) (by omega)) node.finish (by omega) (by unfold capAt at len; omega)
    refine (SimRun.of_steps_val _ run).conseq ?_ ?_
    · have hV := idleV_min l r ⟨lst, rst, ss, q⟩
      unfold drawPrice at hV
      change _ ≤ idleV l r ⟨lst, rst, ss, q⟩ +
        (capAt j - es.length) * (drawPrice l r + pairPrice j)
      omega
    rintro t y cost ⟨hu, hy, rfl⟩ -
    refine ⟨?_, fair_steps run, by rw [hy]; exact ⟨Nat.zero_le _, fun h => by cases h⟩⟩
    rw [hu, hy]
    have m := getMem_of_mem kp.mem
    have regs : RegsPreserved visitRegs s u :=
      fun r hr => kp.regs r (fun h => hr (List.mem_append_right _ h))
    exact ⟨Ctx.keep w ctx regs (fun p _ => m p) ((m _).trans ctx.tree), regs, fun p _ => m p,
      ⟨node_congr (fun p _ => m p) node, Rep.congr _ _ (fun p _ => m p) rl,
        Rep.congr _ _ (fun p _ => m p) rr, cursor_congr (m _) cur⟩,
      (kp.regs .x26 (by decide)).trans tw, by simp [St.es], fun h => by simp at h, fun _ => upc⟩

theorem visit_priced (c : HT3.Matched.Blocks im b) (T : Leaves) :
    ∀ (S : Shape), Wf S → S.nodes.Nodup → PricedVisit im (TopCombine.loc b 141) T S
  | .tip _, w, _ => visit_tip c T w
  | .join j l r, w, nd => by
    have nd' := nd
    rw [Shape.nodes, List.nodup_cons, List.nodup_append] at nd'
    obtain ⟨-, nl, nr, -⟩ := nd'
    have vl := visit_priced c T l w.2.2.2.2.1 nl
    have vr := visit_priced c T r w.2.2.2.2.2 nr
    exact visit_join c T w nd vl vr

/-- The state-independent visit bound is the price of a fully empty subtree. -/
theorem visit (c : HT3.Matched.Blocks im b) (T : Leaves) (S : Shape)
    (w : Wf S) (nd : S.nodes.Nodup) : Visit im (TopCombine.loc b 141) T S (vcost S) := by
  intro s st E pc p4 ctx rep tw
  exact (visit_priced c T S w nd s st E pc p4 ctx rep tw).conseq (fuel_price_le S st).1
    (fun _ _ _ h _ => ⟨h.1, h.2.1⟩)

#print axioms visit_priced
#print axioms visit_tip
#print axioms visit_join
#print axioms visit

end Alias29.U2752.Top.Mem
