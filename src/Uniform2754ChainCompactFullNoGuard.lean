import Uniform2754ChainCompactFullBatch
import Uniform2754SmallLift
namespace Uniform2754.ChainCompact.Full.Batch
open Cell Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 200000

theorem edge_ok (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Mix.Outcome)
    (hm : m ≤ 4) : ok (edge p q b k x y m high o) = true := by
  unfold ok
  rw [decide_eq_true_eq]
  refine ⟨le_trans hm (by decide : 4 ≤ 6), ?_, lift49_eq _⟩
  rw [mass_eq]
  simp only [edge,fixed,Cell.coeff,one_mul]
  have h (i : ℕ) : fieldAt 160 o.raw i ≤ 2^160 := (Nat.mod_lt _ (by decide : 0<(2:ℕ)^160)).le
  have hs : ∑ j : Fin 12, fieldAt 160 o.raw (j+1) ≤ ∑ _ : Fin 12, 2^160 :=
    sum_le_sum (fun j _ => h _)
  refine lt_of_le_of_lt (Nat.add_le_add (h 0) hs) ?_
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  decide

theorem cells_count (n z : ℕ) (hn : n ≤ 8) : (End.cells n z).length ≤ 65536 := by
  unfold End.cells
  apply le_trans (List.length_filter_le ..)
  rw [List.length_flatMap]
  simp only [List.map_map,Function.comp_def,List.length_map,List.length_range]
  interval_cases n <;> decide +kernel

theorem safe (blob : Blob) (p : Page.Store) (q u b k x y m r : ℕ) (high : Bool)
    (hk : k+m ≤ 8) (hm : m ≤ 4) :
    Mix.checkList (entries blob p q u b k x y m r high) = true := by
  simp only [Mix.checkList,entries,Bool.and_eq_true,decide_eq_true_eq,List.length_map]
  refine ⟨List.all_eq_true.mpr ?_,cells_count _ _ hk⟩
  intro e he
  obtain ⟨o,_,rfl⟩ := List.mem_map.mp he
  exact edge_ok _ _ _ _ _ _ _ _ _ hm

theorem safe_fast (blob : Blob) (p : Page.Store) (q u b k x y m r : ℕ) (high : Bool)
    (hk : k+m ≤ 8) (hm : m ≤ 4) :
    Mix.fast (entries blob p q u b k x y m r high) =
      fieldAt 480 (batch (entries blob p q u b k x y m r high)) := by
  funext i
  rw [Mix.fast,if_pos (safe _ _ _ _ _ _ _ _ _ _ _ hk hm)]

#print axioms safe_fast
end Uniform2754.ChainCompact.Full.Batch
