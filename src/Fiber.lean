import RootDecode
namespace Placement.Decode.Repeat
open ShrincsGolfCandidate.CodeW Finset
set_option maxHeartbeats 5000000
variable {U n r D : ℕ}
def last (x : Routed U n r D) : Fin 2049 :=
  ⟨(4*(run x.2.2.1 (Trace.rootLanding x.1)).val + x.2.1.val)%2049,by omega⟩

def terminal (x : Routed U n r D) : ℕ :=
  (2*(last x).val + x.2.2.2.2.1.val/4)%512

-- Preserve the remaining two guard bits, dropping the final projected bit.
def tag (x : Routed U n r D) : Fin 9 × Fin 4 × (Fin r → Fin 2) × Fin D × Fin 4 × Words :=
  (⟨(last x).val/256,by omega⟩, x.2.1, x.2.2.1, x.2.2.2.1,
   ⟨x.2.2.2.2.1.val%4,by omega⟩,x.2.2.2.2.2)

theorem unique (cfg : Config U n r D) (x y : Routed U n r D)
    (h : terminal x = terminal y) (e : tag x = tag y) : x = y := by
  rcases x with ⟨a,b,c,d,e1,f⟩
  rcases y with ⟨a',b',c',d',e2,f'⟩
  simp only [tag,Prod.mk.injEq,Fin.mk.injEq] at e
  obtain ⟨hg,rfl,rfl,rfl,hi,rfl⟩ := e
  simp only [terminal] at h
  have he : e1 = e2 := Fin.ext (by omega)
  subst e2
  have ht : (last (U:=U) (n:=n) (r:=r) (D:=D) (a,b,c,d,e1,f)).val =
      (last (U:=U) (n:=n) (r:=r) (D:=D) (a',b,c,d,e1,f)).val := by omega
  simp only [last] at ht
  have hu : 4*(run c (Trace.rootLanding a)).val + b.val ≡
      4*(run c (Trace.rootLanding a')).val + b.val [MOD 2049] := ht
  have hv := (hu.add_right_cancel' b.val).mul_left 1537
  rw [Nat.ModEq] at hv
  have hk := Trace.rootInj (cfg.active.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩))
  have hh : a = a' := hk (reverses c (Fin.ext (by omega)))
  rw [hh]

theorem cap (cfg : Config U n r D) (j : ℕ) :
    umean (Routed U n r D) (fun x => if terminal x = j then 1 else 0) ≤ 9/4096 := by
  let S := univ.filter (fun x : Routed U n r D => terminal x = j)
  have h : S.card ≤ Fintype.card (Fin 9 × Fin 4 × (Fin r → Fin 2) × Fin D × Fin 4 × Words) := by
    rw [←card_univ]
    exact card_le_card_of_injOn tag (fun _ _ => mem_univ _)
      (fun a ha b hb => unique cfg a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have f : S.card * 4096 ≤ 9 * Fintype.card (Routed U n r D) := by
    apply (Nat.mul_le_mul_right 4096 h).trans
    simp only [Routed,Tape,Tail,Fintype.card_prod,Fintype.card_fin]
    rcases cfg.active with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> apply le_of_eq <;> ring
  have hd : 0 < (Fintype.card (Routed U n r D) : ℚ) := by
    simp only [Routed,Tape,Tail,Words,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    have := cfg.owner
    have hu : U > 0 := by rcases cfg.active with h|h <;> omega
    have hn : n > 0 := by rcases cfg.active with h|h <;> omega
    have hd : D > 0 := Nat.pos_of_ne_zero (by intro e; simp [e] at this)
    positivity
  unfold umean
  rw [sum_boole,div_le_div_iff₀ hd (by norm_num)]
  exact_mod_cast f
#print axioms cap
end Placement.Decode.Repeat
