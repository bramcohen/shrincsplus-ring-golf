import Top2752ScanPairIdx
import Top2752ScanNext
import SignLogCapMeterFill2752

/-! Cycle accounting for Top2752ScanNext.
See docs/reduction/LogCapMeter2752.md. -/
namespace Alias29.U2752.Top.Mem.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

theorem exact_mk {a b c d : Nat} (eq : b = a + 147*c) (small : 6*c ≤ a) :
    ExactCost ⟨a,b,c,d⟩ := ⟨eq,small⟩

#print axioms exact_mk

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
  obtain ⟨L1, L3⟩ := meter_lists j hj'
  rw [cap_tip hj] at L3
  simp only [nextP]
  by_cases len : es.length < 5
  · rw [if_pos len]
    have run := tip_step c T hj hj' pc p4 ctx.root ctx.mode ctx.ports node len
      (ctx.statics j (by omega) hj') (ctx.statics (j / 2) (by omega) (by omega))
      (ctx.leaves j hj hj') ctx.tree
    refine (SimRun.bind run (P₂ := fun _ e _ t r c => VisitOut (TopCombine.loc b 141)
        T (.tip j) (.tip es) E s t r ∧ ExactCost c ∧ c.blocks = 0 ∧
        r = (true, .tip (es ++ [e]))) (m₂ := 0) ?_).conseq (by rw [fuelV]; omega) ?_
    · rintro t e c₁ ⟨tpc, ins, -⟩ -
      refine (SimRun.of_steps_val _ (Steps.refl t)).conseq le_rfl ?_
      rintro u r cost ⟨hu, hr, rfl⟩ -
      refine ⟨?_, empty_cost, rfl, hr⟩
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
      refine ⟨h, (ExactCost.add (ExactCost.add (exact_mk (by omega) (by omega))
        (ExactCost.add (exact_mk (by omega) (by omega)) (exact_mk (by omega) (by omega)))) f2), ?_⟩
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
    refine ⟨?_, straight run, by rw [hr]; exact ⟨Nat.zero_le _, fun h => by cases h⟩⟩
    rw [hu, hr]
    have m := getMem_of_mem k.mem
    have regs : RegsPreserved visitRegs s u :=
      fun r hr => k.regs r (fun h => hr (List.mem_append_right _ h))
    exact ⟨Ctx.keep w ctx regs (fun p _ => m p) ((m _).trans ctx.tree), regs, fun p _ => m p,
      Rep.congr _ _ (fun p _ => m p) rep, (k.regs .x26 (by decide)).trans tw, by simp,
      fun h => by simp at h, fun _ => upc⟩

/-! ### A join -/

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
  obtain ⟨L1, L3⟩ := meter_lists j (by omega)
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
        (.join j l r) (.join es lst rst ss q) E s t y ∧ ExactCost c ∧ InsertPrice es a y c)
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
          refine ⟨?_, empty_cost, by rw [hy]; exact ⟨by decide, fun h => by cases h⟩⟩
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
              (.join j l r) (.join es lst rst ss q) E s t y ∧ ExactCost c ∧ c.blocks = 0 ∧
              y = (true, .join (es ++ [e]) x.l x.r x.s q')) (m₂ := 0) ?_).conseq
            (by unfold pairPrice; omega) ?_
          · rintro u e c₂ ⟨upc, ins, -⟩ -
            refine (SimRun.of_steps_val _ (Steps.refl u)).conseq le_rfl ?_
            rintro v y cost ⟨hv, hy, rfl⟩ -
            refine ⟨?_, empty_cost, rfl, hy⟩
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
            exact ⟨hh, ExactCost.add (exact_mk (by omega) (by omega)) f3,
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
    refine ⟨?_, straight run, by rw [hy]; exact ⟨Nat.zero_le _, fun h => by cases h⟩⟩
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

#print axioms visit_tip
#print axioms visit_join
#print axioms visit_priced
end Alias29.U2752.Top.Mem.Meter

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.Images.FieldTree (nodeLo0 nodeLo1 InMerkle)
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

variable {im : Image} {base b : Word}
theorem visit_priced (c : HT3.Matched.Blocks im b) (T : Leaves) :
    ∀ (S : Shape), Wf S → S.nodes.Nodup →
      Meter.PricedVisit im (TopCombine.loc b 141) T S := Meter.visit_priced c T

theorem fill_run (c : CodeAt im base TopSeek.code) {T : Leaves} {P : Nat} {sl sr : Shape}
    (k : Kids P sl sr) (vl : Meter.PricedVisit im base T sl)
    (vr : Meter.PricedVisit im base T sr) {f : Nat}
    {s : MachineState} {x : Half} {E : Bool} (a : At base T P sl sr E s x) (hr : room sl sr x ≤ f) :
    SimRun im s (fillP P (nextP T sl) (nextP T sr) (f + 1) x)
      (idleV sl sr x + drawPrice sl sr)
      (fun t y c => FillOut base T P sl sr E s t y ∧ Fair c ∧
        Credit (idleV sl sr x + drawPrice sl sr) (idleQ sl sr x) y.1
          (idleV sl sr y.2) (idleQ sl sr y.2) c) := by
  refine (Meter.fill_run c k vl vr a hr).conseq le_rfl ?_
  rintro _ _ _ ⟨out,exactCost,credit⟩ _
  exact ⟨out,exactCost.fair,credit⟩

/-- The state-independent visit bound is the price of a fully empty subtree. -/
theorem visit (c : HT3.Matched.Blocks im b) (T : Leaves) (S : Shape)
    (w : Wf S) (nd : S.nodes.Nodup) : Visit im (TopCombine.loc b 141) T S (vcost S) := by
  intro s st E pc p4 ctx rep tw
  exact (visit_priced c T S w nd s st E pc p4 ctx rep tw).conseq (fuel_price_le S st).1
    (fun _ _ _ h _ => ⟨h.1, h.2.1.fair⟩)


#print axioms fill_run
#print axioms visit_priced
#print axioms visit
end Alias29.U2752.Top.Mem
