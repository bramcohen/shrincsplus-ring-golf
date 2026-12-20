import Uniform2754HighSourceOrderedEventOrdLinkProduct
import Uniform2754HighSourceOrderedEventOrdLinkCell
import Uniform2754HighSourceOrderedEventOrdLinkCases

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) {n : ℕ} (z : Population n)

def atCount (k : Fin 3) (t : ℕ) {n : ℕ} (z : Population n) :=
  (List.ofFn (fun i => decide (onS k z.1 (z.2 i) t))).count true

def evaluate (P : Plan) (w : Population n) : ℚ :=
  P.pay (outcomes k w.1 (4*b.val) w.2)

theorem local_price (P : Plan) (hp : P.Valid n) :
    weight (jointCell k b z) (evaluate k b P) ≤
      weight (jointCell k b z) (fun _ => P.price k b n (atCount k (4*b.val) z)) := by
  let v : Fin n → Helper := fun i => historyHelper k b z.1 (z.2 i)
  let xs := List.ofFn v
  have hr : ∀ i ∈ xs, readyFree k z.1 b i := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact history_ready k b z.1 (z.2 j)
  have hl : xs.length = n := List.length_ofFn
  have hc : statusCount xs true = atCount k (4*b.val) z := by
    unfold statusCount atCount xs
    rw [List.map_ofFn]
    rfl
  have hu := one_block k b z.1 xs P hr (hl.symm ▸ hp)
  rw [hl,hc] at hu
  let r := P.price k b n (atCount k (4*b.val) z)
  have he : weight (helperCell k b z) (fun _ => r) =
      (xs.map (fun i => probability i.keep)).prod * r := by
    rw [←iid_const k z.1 (4*b.val),iid_vector]
    rfl
  unfold jointCell evaluate
  rw [weight_pair,weight_pair,he,weight_const]
  simp only [xs,iid_vector] at hu
  exact hu

#print axioms local_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
