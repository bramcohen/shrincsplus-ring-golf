import Uniform2754TransportBottomDriverVisible
namespace Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Windows RateAudit Counter92 Finset
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

variable {I : Type} [Fintype I] (μ : Law I)
variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
    (g : Game D) (d : ProbComp (Option D)) (A : I → Adv Salt Msg D)
    (q L : Nat) (w : Row) (R : I → Reward Msg D)

def current (i : I) (b e : List D) := run (config g) (A i) q L (initSt b e)
def FixedLists : Prop :=
  ∀ b e : List D, b.length = L → e.length = w.cap →
    avg μ (fun i => expectedValue (current g A q L i b e) (active g (R i) b e)) ≤
      ENNReal.ofReal (cost (price g (b++e)) q:ℝ)

def envelope (b e : List D) (s : St Salt Msg D) :=
  ENNReal.ofReal ((cost (price g (b++e)) q +
    leave g.covered q w.cap b e s.core.early.length:ℚ):ℝ)

omit [Fintype Msg] [Inhabited D] in
theorem compare_lists (fixed : FixedLists μ g A q L w R)
    (b e : List D) (hb : b.length = L) (he : e.length = w.cap) :
    avg μ (fun i => expectedValue (current g A q L i b e) (fun t => readout g (R i) t.core)) ≤
      avg μ (fun i => expectedValue (current g A q L i b e) (envelope g q w b e)) := by
  let extra := fun t : St Salt Msg D =>
    ENNReal.ofReal (leave g.covered q w.cap b e t.core.early.length:ℝ)
  refine le_trans (avg_mono μ (a:=fun i => expectedValue (current g A q L i b e)
      (fun t => readout g (R i) t.core)) (b:=fun i => expectedValue (current g A q L i b e)
      (fun t => active g (R i) b e t + extra t))
      (fun i => expectedValue_mono_of_support (output_point g (A i) q L w (R i) b e hb he))) ?_
  obtain ⟨lo,hi,_⟩ := rates g (b++e)
  unfold extra envelope
  simp only [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (bounds lo hi q).1)
    (Rat.cast_nonneg.mpr (leaveNN g.covered q w.cap b e _)),expectedValue_add,ev_const,avg_add,avg_const]
  exact add_le_add (fixed b e hb he) le_rfl

def posted (i : I) :=
  ENNReal.ofReal ((sample g (A i) q L w).law.ev (charge g (A i) q L w):ℝ)

omit [Inhabited D] in
theorem posted_eq (i : I) :
    posted g A q L w i =
      expectedValue (sampleList g.dist L) fun b =>
        expectedValue (sampleList g.dist w.cap) fun e =>
          expectedValue (current g A q L i b e) (envelope g q w b e) := by
  have eq := (sample g (A i) q L w).lift (fun t =>
      cost (price g (t.1++t.2.1)) q +
        leave g.covered q w.cap t.1 t.2.1 t.2.2.core.early.length)
    (fun t => by
      obtain ⟨lo,hi,_⟩ := rates g (t.1++t.2.1)
      exact add_nonneg (bounds lo hi q).1 (leaveNN _ _ _ _ _ _))
  simp only [blind,expectedValue_bind,expectedValue_pure] at eq
  exact eq

theorem averaged (eq : 𝒮[accDist (config g)] = 𝒮[d])
    (fixed : FixedLists μ g A q L w R) :
    avg μ (fun i => tables g d (A i) q L (R i)) ≤ avg μ (posted g A q L w) := by
  have right : posted g A q L w = fun i =>
      expectedValue (sampleList g.dist L) fun b =>
        expectedValue (sampleList g.dist w.cap) fun e =>
          expectedValue (current g A q L i b e) (envelope g q w b e) :=
    funext (posted_eq g A q L w)
  rw [right]
  simp only [visible g d _ q L w _ eq,avg_ev]
  apply expectedValue_mono_of_support
  intro b hb
  apply expectedValue_mono_of_support
  intro e he
  exact compare_lists μ g A q L w R fixed b e (sampleList_length_of_mem _ _ _ hb)
    (sampleList_length_of_mem _ _ _ he)
#print axioms averaged
end
end Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
