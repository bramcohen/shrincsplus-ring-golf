import Uniform2754HighSourceOrderedEventOrdWindowExtend

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable (k : Fin 3) (b : Fin 11) (paid : Res) (fee : Fin 4 → ℚ)
    (v : ℕ → ℚ) (g : ℕ)

theorem ordinary_group (x : Ticket) (c n : ℕ) :
    meanTable k (4*b.val) none paid fee v g
        (List.replicate c (commonRow x b true) ++ List.replicate n (commonRow x b false)) =
      bookPay k (4*b.val) none c n paid fee v g (targetKey b (readWord b x)) := by
  have hc := common_book x b true
  have hb := common_book x b false
  rw [win_table k (4*b.val) none _ _ _ _ hc.start hb.start,
    uniform_frequency _ _ _ hc.mass hc.compare,
    uniform_frequency _ _ _ hb.mass hb.compare]
  rfl

theorem away_increasing (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ v i) (hm : ∀ i < 16, v i ≤ v (i+1))
    (c n t : ℕ) (h : n ≤ t) :
    targetMix (targetKey b) (bookPay k (4*b.val) none c n paid fee v g) ≤
    targetMix (targetKey b) (bookPay k (4*b.val) none c t paid fee v g) := by
  rw [←avg_targets,←avg_targets]
  apply avgMono
  intro u
  let x := writeWord b default u
  have hx : readWord b x = u := read_write b _ _
  rw [←hx,←ordinary_group,←ordinary_group]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.replicate_add,←List.append_assoc]
  apply extend_table k _ _ _ _ _ hf hn hm
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rw [(List.mem_replicate.mp hr).2]
      exact uniform_normal x b _
    rw [(List.mem_replicate.mp hr).2]
    exact uniform_normal x b _
  intro r hr
  rw [(List.mem_replicate.mp hr).2]
  exact uniform_normal x b _

#print axioms away_increasing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
