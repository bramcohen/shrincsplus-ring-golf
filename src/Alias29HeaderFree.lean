import Alias29HeaderRates
namespace Alias29.Header
open Finset
variable {q : ℕ} {s : Stream q}
attribute [local irreducible] alive hit

def fullFee (w : ℕ → ℕ) (t : Tracks s) (e : Emissions s) (i : Fin q) :=
  allFee w t e i + if i ∈ pay t 5 (inside (alive s 5)) then 2*w 1 else 0

theorem free_threshold {m : ℕ} (d : Dual m) (t : Tracks s) (e : Emissions s)
    (hq : q ≤ m) (hp : 0 < q) :
    ∃ f : ℕ → Fin q, Set.InjOn f (witnessKeys s) ∧
      (∀ c ∈ witnessKeys s, key s 4 c = (t.p (f c) 4).val) ∧
      (univ \ (witnessKeys s).image f).card = q - (interiors s + ends s) ∧
      d.w 0*(alive s 5).card ≤
        (interiors s + ends s)*lateCap d.w (alive s 5).card + ends s*(2*d.w 6) +
        ∑ i ∈ univ \ (witnessKeys s).image f, fullFee d.w t e i := by
  obtain ⟨f,hf,hk,hc,h⟩ := threshold d t e hq hp
  refine ⟨f,hf,hk,hc,h.trans ?_⟩
  let W := univ \ (witnessKeys s).image f
  let P := pay t 5 (inside (alive s 5))
  have inc : inside (alive s 5) ⊆ pool s 0 ∪ shift (pool s 0) :=
    fun _ m => mem_union.mpr (.inl (mem_inter.mp m).1)
  have sub : P ⊆ W := by
    intro i hi
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro z
    obtain ⟨c,hc',rfl⟩ := mem_image.mp z
    have hl := mem_range.mp (mem_filter.mp hc').1
    have h4 := (hit_iff t 4 (f c)).mpr ⟨c,by omega,hk c hc'⟩
    exact exclusive t h4 (included t inc hi) (by decide) (by decide)
  unfold fullFee
  rw [sum_add_distrib, sum_ite_mem W P (fun _ => 2*d.w 1), inter_eq_right.mpr sub,
      sum_const,smul_eq_mul, Nat.add_assoc, Nat.add_comm (shared d.w s)]
  unfold shared
  rw [Nat.mul_comm P.card]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (pay_card t (n:=0) (by decide) inc)) _) _

theorem hits10 (t : Tracks s) {i : Fin q} {n : ℕ} (hn : n < 4)
    (hi : i ∈ pay t (5+n) (inside (pool s n))) :
    i ∉ pay t 10 (keys10 s) := by
  intro h
  obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_filter.mp hi).2
  obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_filter.mp h).2
  have hx1 := (pool_mem (mem_inter.mp hx).1).2
  have hx2 := (shift_mem.mp (mem_inter.mp hx).2).1
  have hy1 := site_range (n:=5) hy
  let k := 4-n
  have e : 5+n+(k+1)=10 := by unfold k; omega
  open Short2755.Primary.RootGame.Alias29.Geometry in
    have hh := hitReach t (n:=k+1) ex
    have hp : (x:ℤ) < Short2755.Primary.RootGame.Alias29.Geometry.size (5+n) := by
      unfold Short2755.Primary.RootGame.Alias29.Geometry.size
      exact_mod_cast (show x < 2^(5+n) by rw [Nat.pow_add]; exact hx1)
    obtain ⟨z,es,_,_,lo,hi'⟩ := enclosure hh (by omega) hp.le (size_pos _) (splitSize _ _)
    rw [e] at es hi'
    specialize lo (by omega)
    specialize hi' hp
    change z < 1024 at hi'
    exact altExclusion (a:=0) (b:=1024) es (by omega) (by omega)
      ⟨y,by omega,by omega,relative t ey⟩
end Alias29.Header
