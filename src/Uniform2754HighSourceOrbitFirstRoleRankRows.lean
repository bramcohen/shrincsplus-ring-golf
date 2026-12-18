import Uniform2754HighSourceOrbitFirstRoleRefresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 3000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
abbrev Population (n : ℕ) := Ticket × Bucket n
abbrev DrawRanks (n : ℕ) := Rank × (Fin n → Rank)

def rerankAll (d : ℕ) (p : Population n) (y : DrawRanks n) : Population n :=
  (rerank d p.1 y.1,fun i => rerank d (p.2 i) (y.2 i))

def tradeAll (d : ℕ) (p : Population n × DrawRanks n) : Population n × DrawRanks n :=
  (rerankAll d p.1 p.2,
   (refresh d p.2.1 p.1.1.2,fun i => refresh d (p.2.2 i) (p.1.2 i).2))

theorem tradeBack (d : ℕ) : Function.Involutive (tradeAll (n:=n) d) := by
  rintro ⟨⟨x,b⟩,⟨r,v⟩⟩
  simp only [tradeAll,rerankAll,rerank,revertRank]

def common (Q : Ticket → Prop) (A : Family n) (p : Population n) :=
  Q p.1 ∧ history A p.2

theorem commonMass (Q : Ticket → Prop) (A : Family n) :
    probability (common Q A) = probability Q * probability (history A) := by
  have fact (x : Ticket) (b : Bucket n) : Masks.ind (common Q A (x,b)) =
      Masks.ind (Q x) * Masks.ind (history A b) := by
    unfold common Masks.ind
    split_ifs <;> norm_num <;> tauto
  unfold probability
  rw [←swapIntegral (fun x b => Masks.ind (common Q A (x,b)))]
  simp_rw [fact,Return.avgMultiple]
  unfold avg
  rw [←sum_mul];ring

theorem commonStay {Q : Ticket → Prop} {A : Family n} {d : ℕ}
    (q : loose d Q) (a : ∀ i,loose d (A i)) (z : Population n × DrawRanks n) :
    common Q A (tradeAll d z).1 ↔ common Q A z.1 := by
  refine and_congr (stable q z.1.1 z.2.1) ?_
  exact forall_congr' fun i => stable (a i) (z.1.2 i) (z.2.2 i)

theorem refreshed {Q : Ticket → Prop} {A : Family n} {d : ℕ}
    (q : loose d Q) (a : ∀ i,loose d (A i)) (F : Population n → ℚ) {K : ℚ}
    (price : ∀ z, common Q A z → avg (fun v => F (rerankAll d z v)) ≤ K) :
    avg (fun z => Masks.ind (common Q A z)*F z) ≤ probability Q * probability (history A) * K := by
  rw [rankAverage F (tradeAll d) (tradeBack d) (commonStay q a),←commonMass,
    mul_comm (probability _),probability,←Return.avgMultiple]
  apply avgMono
  intro z
  by_cases m : common Q A z
  · rw [show Masks.ind (common Q A z)=1 by simp [Masks.ind,m],one_mul,mul_one]
    exact price z m
  simp only [Masks.ind,if_neg m,zero_mul,mul_zero,le_refl]
#print axioms refreshed
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
