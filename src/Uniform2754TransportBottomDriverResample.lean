import Uniform2754TransportBottomDriverFirst
namespace Uniform2754.Compiler
noncomputable section
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type}
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (q : Query) (v : BitVec 256)

def Marked (s : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match s.1.1 with
  | .ask j _ => cached j s.1.2 = none ∧
      protectedHit w a j (p.answer s.1.2 j (PublicRun.visible x s.2)).toFin
  | _ => False

theorem origin (ret : Retained w a u T draw) (ht : w.FromTable a u T) (n : ℕ)
    (h : Event.read q v ∈ (((install w a u draw p).machine t).run (original (w.build a u)) n).1.2)
    (hit : protectedHit w a q v.toFin) :
    let x := original (w.build a u)
    let run := (install w a u draw p).machine t
    ∃ i : Fin n, Marked w a u p (run.run x i.val) ∨
      ∃ o : Output K, pin a o = o ∧
        w.Recognized a u (run.run x i.val).2
          (PublicRun.visible x (run.run x i.val).2) (addr q) o := by
  intro x run
  obtain ⟨i,hi,k,es,r,he,fresh,ans⟩ := first_answer (install w a u draw p) t x q v n h
  refine ⟨⟨i,hi⟩,?_⟩
  change run.run x i = ((.ask q k,es),r) at he
  have hr : Forward r := by
    have same : (run.run x i).2 = publicSet p.grant (run.run x i).1.2 :=
      released w a u draw p t x i
    rw [he] at same
    exact (show r = publicSet p.grant es from same).symm ▸ public_forward p.grant es
  change Marked w a u p (run.run x i) ∨ ∃ o, pin a o = o ∧
    w.Recognized a u (run.run x i).2 (PublicRun.visible x (run.run x i).2) (addr q) o
  rw [he]
  rw [←ans] at hit
  rcases output_step w a u T draw q r ret hr ht
      (p.answer es q (PublicRun.visible x r)).toFin hit with h|h
  · exact Or.inl ⟨fresh,h⟩
  exact Or.inr h
end
noncomputable section
open ShrincsGolf Finset
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550

abbrev Tape (n : ℕ) := Fin n → Answer

namespace Tape
variable {n : ℕ} (i : Fin n)

def swap (p : Tape n × Answer) : Tape n × Answer :=
  (Function.update p.1 i p.2,p.1 i)
theorem undo : Function.Involutive (swap i) := by
  rintro ⟨t,z⟩
  simp [swap]

theorem resample (f : Tape n → ℚ) :
    (∑ t, f t) = ∑ t : Tape n, (∑ z : Answer, f (Function.update t i z)) / (2^256:ℚ) := by
  have eq : (∑ p : Tape n × Answer, f (swap i p).1) = ∑ p : Tape n × Answer, f p.1 :=
    Equiv.sum_comp (show Tape n × Answer ≃ Tape n × Answer from
      ⟨swap i,swap i,undo i,undo i⟩) (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [swap,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at eq
  rw [← sum_div,eq,← mul_sum]
  norm_num

variable {K : Type} (w : Layout K) (a : K → Accepted)

def flag (p : Prop) : ℚ := if p then 1 else 0

theorem raw_flag (q : Query) :
    (∑ z : Answer, flag (protectedHit w a q z)) / (2^256:ℚ) ≤ Menu.m := by
  simp only [flag,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact raw_bound w a q

theorem active_loss (s : Tape n → ℚ) (nn : ∀ t, 0 ≤ s t)
    (stable : ∀ t z, s (Function.update t i z) = s t)
    (hit : Tape n → Prop)
    (predictable : ∀ t, ∃ q, ∀ z, hit (Function.update t i z) → protectedHit w a q z) :
    (∑ t, s t * flag (hit t)) ≤ ∑ t, s t * Menu.m := by
  rw [resample i (fun t => s t * flag (hit t))]
  refine sum_le_sum ?_
  intro t _
  obtain ⟨q,h⟩ := predictable t
  simp only [stable,←mul_sum,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (raw_flag w a q)) (nn t)
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by decide +kernel)
  intro z _
  unfold flag
  split
  · rename_i e
    rw [if_pos (h z e)]
  split <;> decide

end Tape
end
end Uniform2754.Compiler
