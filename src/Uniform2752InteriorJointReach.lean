import Uniform2752InteriorTraceMenu

/-! JointReach2752. Only reached vertices need physical witnesses. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
noncomputable section

abbrev Trace11 := Program.Trace State 11
abbrev Weight := ℕ → State → State → ℚ

def reached (L : Trace11 → Prop) (b : ℕ) (s : State) :=
  ∃ u, L u ∧ ∃ i : Fin 11, i.val = b ∧ vert u.1 u.2 i.castSucc = s

def restrictRows (L : Trace11 → Prop) (w : Weight) : Weight :=
  fun b s x => if reached L b s then w b s x else 0

theorem dateTransfer {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ} {p : Inputs}
    {g g' : Program State} {b : ℕ} {s : State}
    (weight : g'.w b s = g.w b s) (marking : g'.mark b s = g.mark b s)
    (date : PhysicalDate phys H p g addr b s) : PhysicalDate phys H p g' addr b s := by
  cases date with
  | inactive dead => exact .inactive (by rw [weight]; exact dead)
  | ordinary ad atB nd hf ord un src plain step up =>
    rw [← marking] at step
    exact .ordinary ad atB nd hf ord un src plain step (by rw [weight]; exact up)
  | first ad atB nd hf fst hc r0 cap steps up =>
    rw [← marking] at steps
    exact .first ad atB nd hf fst hc r0 cap steps (by rw [weight]; exact up)

theorem restrictPos {L : Trace11 → Prop} {w : Weight}
    (nn : ∀ t, L t → ∀ i : Fin 11, ∀ x, 0 ≤ w i.val (vert t.1 t.2 i.castSucc) x)
    (b : ℕ) (s x : State) : 0 ≤ restrictRows L w b s x := by
  unfold restrictRows
  split
  · rename_i h
    obtain ⟨t,ht,i,rfl,rfl⟩ := h
    exact nn t ht i x
  · exact le_rfl

theorem restrictQuote {k : Fin 3} {q : ℕ} {S : Source k q} {c : Case}
    {g : ℕ → ℚ} {w : Weight} {t : Trace11} {L : Trace11 → Prop}
    {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (live : L t) (d : Quoted S c t g w B) :
    Nonempty (Quoted S c t g (restrictRows L w) B) := by
  refine ⟨⟨d.law,?_,d.code,d.price⟩⟩
  intro i
  have hit : reached L i.val (vert t.1 t.2 i.castSucc) := ⟨t,live,i,rfl,rfl⟩
  simpa only [rowWeight, program, restrictRows, if_pos hit] using d.fit i

theorem restrictDates {phys : PhysicalRow} {H : ℕ → ℕ → ℕ → ℚ} {p : Inputs}
    {u q : ℕ} {G : ℕ → ℕ → ℚ} {w : Weight} {L : Trace11 → Prop} {j : Fin 11}
    (paid : ∀ t, L t → ∀ i : Fin 11, PhysicalDate phys H p
      (scaled (program u q G w) j handoff) addr i.val (vert t.1 t.2 i.castSucc)) :
    (∀ s, PhysicalDate phys H p (scaled (program u q G (restrictRows L w)) j handoff)
      addr j.val s) ∧
    ∀ b, b < 11 → b ≠ j.val → ∀ s, PhysicalDate phys H p
      (program u q G (restrictRows L w)) addr b s := by
  have all (b : ℕ) (s : State) : PhysicalDate phys H p
      (scaled (program u q G (restrictRows L w)) j handoff) addr b s := by
    by_cases h : reached L b s
    · obtain ⟨t,ht,i,ib,vs⟩ := h
      subst b
      subst s
      have hit : reached L i.val (vert t.1 t.2 i.castSucc) := ⟨t,ht,i,rfl,rfl⟩
      refine dateTransfer (g := scaled (program u q G w) j handoff) ?_ rfl (paid t ht i)
      funext x
      simp only [scaled, program, restrictRows, if_pos hit]
    · exact .inactive (fun x => by simp [scaled, program, restrictRows, h])
  refine ⟨all j.val,?_⟩
  intro b _ other s
  refine dateTransfer (g := scaled (program u q G (restrictRows L w)) j handoff) ?_ rfl (all b s)
  funext x
  simp [scaled, other]

#print axioms dateTransfer
#print axioms restrictPos
#print axioms restrictQuote
#print axioms restrictDates
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
