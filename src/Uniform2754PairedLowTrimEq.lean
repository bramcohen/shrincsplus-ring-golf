import Uniform2754PairedLowLayer
import Uniform2754PairedLowTrim
import Uniform2754PairedLowCompactEq
namespace Alias29.PairLite.Tape.P1.Compact
open FastRows
set_option maxHeartbeats 3000000
theorem trimHighEq (T : Data) (q b : ℕ) (B : Rates) (f k d : ℕ) :
    trimHigh T q b B f k d = highPay T q b B f k d := by
  simp only [trimHigh,highPay,canonEq,sixEq,simpleEq,nr,stride]
theorem trimStageEq (T : Data) (q D b : ℕ) (B : Rates) :
    trimStage T q D b B = stage T q D b B := by
  have hi : trimHigh T q b B = highPay T q b B :=
    funext fun _ => funext fun _ => funext fun _ => trimHighEq _ _ _ _ _ _ _
  simp only [trimStage,stage,hi,trimmedEq]
theorem trimLe {T : Data} {q D b Q DD : ℕ} {B : Rates}
    (v : Verified b Q DD T) (hq : q ≤ Q) (hd : D ≤ DD)
    (h : b≠10 → Bounded B q) :
    Below (step registered 16 b q D B) (trimStage T q D b B) := by
  rw [trimStageEq]
  exact stageLe v hq hd h
#print axioms trimLe
theorem stepBelow {T : Data} {q D m Q DD V : ℕ} {B : Rates} {C : Columns} {K : Program}
    (e : Below (play K q D m) B) (v : Verified (10 - m) Q DD T) (hb : Bounded B q)
    (h : ∀ i : Fin 9, test (trimStage T q D (10 - m) B) C i.val 1 = true)
    (w : wideTest q (trimStage T q D (10 - m) B) V = true)
    (hm : m ≤ 10 := by decide) (hq : q ≤ Q := by decide) (hd : D ≤ DD := by decide) :
    Below (play (slot K (10 - m) C) q D (m + 1)) (layer q (trimStage T q D (10 - m) B) C V) :=
  layerLe hm e (trimLe v hq hd fun _ => hb) h w

abbrev StepOK (q D m : ℕ) (B : Rates) : Prop :=
  ∃ K : Program, Below (play K q D m) B ∧ Bounded B q

theorem initOK (q D : ℕ) {T : Data} {Q DD V : ℕ} {C : Columns}
    (v : Verified 10 Q DD T)
    (h : wideTest q (trimStage T q D 10 (memo (fastFinish q))) V = true ∧
         test (trimStage T q D 10 (memo (fastFinish q))) C 0 9 = true ∧
         coherentCheck C = true)
    (hq : q ≤ Q := by decide) (hd : D ≤ DD := by decide) :
    StepOK q D 1 (layer q (trimStage T q D 10 (memo (fastFinish q))) C V) :=
  ⟨slot beginPlan 10 C,
    layerLe (q:=q) (D:=D) (m:=0) (V:=V) (B:=memo (fastFinish q))
      (E:=trimStage T q D 10 (memo (fastFinish q))) (C:=C) (K:=beginPlan)
      (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
      (trimLe (q:=q) (D:=D) (B:=memo (fastFinish q)) v hq hd (fun h0 => False.elim (h0 rfl)))
      (cut_all h.2.1) h.1,
    layerBound _ _ _ _ (coherentOfCheck h.2.2)⟩

theorem nextOK {T : Data} {q D m Q DD V : ℕ} {B : Rates} {C : Columns}
    (e : StepOK q D m B) (v : Verified (10 - m) Q DD T)
    (h : wideTest q (trimStage T q D (10 - m) B) V = true ∧
         test (trimStage T q D (10 - m) B) C 0 9 = true ∧
         coherentCheck C = true)
    (hm : m ≤ 10 := by decide) (hq : q ≤ Q := by decide) (hd : D ≤ DD := by decide) :
    StepOK q D (m + 1) (layer q (trimStage T q D (10 - m) B) C V) :=
  let ⟨K, le, hb⟩ := e
  ⟨slot K (10 - m) C, stepBelow le v hb (cut_all h.2.1) h.1 hm hq hd,
    layerBound _ _ _ _ (coherentOfCheck h.2.2)⟩

theorem initOKS (q D : ℕ) {T : Data} {Q DD V : ℕ} {C : Columns}
    (v : Verified 10 Q DD T)
    (h : wideTest q (stage T q D 10 (memo (fastFinish q))) V = true ∧
         test (stage T q D 10 (memo (fastFinish q))) C 0 9 = true ∧
         coherentCheck C = true)
    (hq : q ≤ Q := by decide) (hd : D ≤ DD := by decide) :
    StepOK q D 1 (layer q (stage T q D 10 (memo (fastFinish q))) C V) :=
  ⟨slot beginPlan 10 C,
    layerLe (q:=q) (D:=D) (m:=0) (V:=V) (B:=memo (fastFinish q))
      (E:=stage T q D 10 (memo (fastFinish q))) (C:=C) (K:=beginPlan)
      (by decide) (by rw [← firstPlan]; exact fun _ _ _ _ _ _ => le_rfl)
      (stageLe (q:=q) (D:=D) (B:=memo (fastFinish q)) v hq hd (fun h0 => False.elim (h0 rfl)))
      (cut_all h.2.1) h.1,
    layerBound _ _ _ _ (coherentOfCheck h.2.2)⟩

theorem nextOKS {T : Data} {q D m Q DD V : ℕ} {B : Rates} {C : Columns}
    (e : StepOK q D m B) (v : Verified (10 - m) Q DD T)
    (h : wideTest q (stage T q D (10 - m) B) V = true ∧
         test (stage T q D (10 - m) B) C 0 9 = true ∧
         coherentCheck C = true)
    (hm : m ≤ 10 := by decide) (hq : q ≤ Q := by decide) (hd : D ≤ DD := by decide) :
    StepOK q D (m + 1) (layer q (stage T q D (10 - m) B) C V) :=
  let ⟨K, le, hb⟩ := e
  ⟨slot K (10 - m) C, layerLe hm le (stageLe v hq hd fun _ => hb) (cut_all h.2.1) h.1,
    layerBound _ _ _ _ (coherentOfCheck h.2.2)⟩

end Alias29.PairLite.Tape.P1.Compact
