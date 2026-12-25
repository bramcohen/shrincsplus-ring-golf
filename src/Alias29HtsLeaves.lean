import Alias29HtsGroup
/- Adapted from the 2756 upper tree loop to the Alias29 signing image. -/
namespace Alias29.Images.FieldTree.Hts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside Ret)
open Alias29.Images.Tree (coefBufA coefBufB htN htHeight htDeep shallow leafIdx below_sp shl_ofNat rv64_remu_ofNat leafPos_spec)
open Alias29.Images.FieldTree.Pre (ADDR_AUTH0)
set_option maxRecDepth 6400
set_option maxHeartbeats 325000
set_option linter.unusedSimpArgs false
section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : Layout image T pad) {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C hT
/-- One group of up to twelve leaves. -/
theorem group_step (route : FullRoute image T l) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l) (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t)
    (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) 906514 (fun u ys c =>
      u.pc = T.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c 1098550 (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  refine (SimRun.bind_flat (m₂ := 12 * 58041) (group_head hT C g xs t hg I hpc) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
  have loop := seqM_run (image := image) (f := fun j => leaf1M l tree pre ds co (12 * g + j)) (n := grpLeaves l g) (m := 58041) (K := 74044) (B := htL l * (htW l - 1) + 2 + dblN l)
    (I := fun j ys u => u.pc = T.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 12 * g + j < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
    (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  · have hb1 : grpLeaves l g * 58041 ≤ 12 * 58041 := Nat.mul_le_mul_right _ (by omega)
    refine loop.conseq hb1 ?_
    rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
    rw [if_neg (by omega)] at q1
    have hb2 : grpLeaves l g * 74044 ≤ 12 * 74044 := Nat.mul_le_mul_right _ (by omega)
    have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2 + dblN l) ≤ 12 * (htL l * (htW l - 1) + 2 + dblN l) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by omega) (by omega)⟩
  · rintro j ys u hj ⟨q1, q2, q3, q4⟩
    rw [if_pos hj] at q1
    refine (SimRun.then_steps_var (M := 3) (leaf_step hT C route co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4) ?_).conseq le_rfl (fun _ _ _ h _ => h)
    rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
    rw [List.append_assoc] at e2
    by_cases hj' : j + 1 < grpLeaves l g
    · rw [if_pos (by omega)] at e1
      obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_spec hT v e1 e2.regs (by have := htN_bd C.hl; omega)
      rw [if_neg (by omega)] at b2
      refine ⟨3, 6, w, le_rfl, b1, ⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩,
        cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩
      have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
      exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
        e2.len, e2.lt, fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩
    · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, cost_mono (cost_add e5 (cost_steps _ _)) (by omega) (by omega)⟩

theorem leaves_run (route : FullRoute image T l) (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = T.ht_tree + 0x50#64) :
    SimRun image t (htLeavesM seed l tree pre ds) (nGrps l * 906514) (fun u xs c => u.pc = T.ht_tree + 0x118#64 ∧
      LeavesInv F l tree H M pr op opn s (htN l) xs u ∧ Cost c (nGrps l * 1098550) (nGrps l * (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13))) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]
      split_ifs <;> rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have loop := seqM_run (image := image) (n := nGrps l) (m := 906514) (K := 1098550) (B := 12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = T.ht_tree + (if 12 * g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map List.flatten).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, q2, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step hT C route g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]
      by_cases h : 12 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]
      exact e2

end

#print axioms leaves_run
end Alias29.Images.FieldTree.Hts
