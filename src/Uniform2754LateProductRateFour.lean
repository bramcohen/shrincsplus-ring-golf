import Uniform2754LateProductRateProject

namespace Uniform2754.LateProduct.Fast
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option exponentiation.threshold 1024

/-- Four consecutive lanes use the same survivor count and the same six
matrix slices. Each slice has 29 coefficients of 544 bits each. -/
def lanesTest (W D Z0 Z1 Z2 Z3 Z4 Z5 n : ℕ) :=
  (List.range n).all fun s =>
    let p := 544*s
    let q := 4*(n-1-s)
    let f := fun z => (z >>> p) &&& (2^544-1)
    let check := fun j x =>
      let v := read W (q+j)
      Nat.ble v (2^408) && Nat.ble (x <<< 304) (v * D)
    check 3 (f Z0) && check 2 (f Z1 + f Z2) &&
    check 1 (f Z3) && check 0 (f Z4 + f Z5)

def groupedRow (src : Slab) (A k d b : Nat) :=
  let n := k+d+1
  let L := 4*n
  let D := Dot.unit b (k+d)
  decide (A < 2^(768*((d+1)*L))) && (List.range (d+1)).all fun e =>
    let W := (A >>> (768*(e*L))) &&& (2^(768*L)-1)
    let part := fun o t => ((src e o t).2 >>> (15776*k)) &&& (2^15776-1)
    let valid := fun o t => (src e o t).1 == 2^544
    valid false 0 && valid false 1 && valid false 2 &&
    valid true 0 && valid true 1 && valid true 2 &&
    lanesTest W D (part false 0) (part false 1) (part false 2)
      (part true 0) (part true 1) (part true 2) n

private theorem extract_rate (p : ℕ × ℕ) (k s : ℕ) (h : p.1 = 2^544) :
    ((((p.2 >>> (15776*k)) &&& (2^15776-1)) >>> (544*s)) &&& (2^544-1)) =
      Raw.readRate p k s := by
  rcases p with ⟨a,z⟩
  change a = 2^544 at h
  subst a
  simp only [Raw.readRate,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,← Nat.pow_mul,
    show 544*29=15776 by decide]

theorem grouped_sound {src : Slab} {A k d b : ℕ}
    (ok : groupedRow src A k d b = true) : testRow src A k d b = true := by
  simp only [groupedRow,testRow,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    beq_iff_eq,decide_eq_true_eq] at ok ⊢
  refine ⟨ok.1,?_⟩
  intro e he r hr
  obtain ⟨⟨⟨⟨⟨⟨a,b₁⟩,c⟩,d₁⟩,f⟩,g⟩,lanes⟩ := ok.2 e he
  simp only [lanesTest,List.all_eq_true,List.mem_range] at lanes
  have v := lanes (r/4) (by omega)
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.shiftLeft_eq,extract_rate _ _ _ a,
    extract_rate _ _ _ b₁,extract_rate _ _ _ c,extract_rate _ _ _ d₁,
    extract_rate _ _ _ f,extract_rate _ _ _ g] at v
  rcases v with ⟨⟨⟨p,q⟩,x⟩,y⟩
  rcases (show r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 by omega) with z | z | z | z
  · have idx : 4*(k+d+1)-1-r = 4*(k+d+1-1-r/4)+3 := by omega
    simp only [idx,z,show r%2=0 by omega,show decide (0 ≥ (2:ℕ)) = false by decide]
    exact p
  · have idx : 4*(k+d+1)-1-r = 4*(k+d+1-1-r/4)+2 := by omega
    simp only [idx,z,show r%2=1 by omega,show decide (1 ≥ (2:ℕ)) = false by decide,if_neg (by decide : ¬ (1:ℕ)=0)]
    exact q
  · have idx : 4*(k+d+1)-1-r = 4*(k+d+1-1-r/4)+1 := by omega
    simp only [idx,z,show r%2=0 by omega,show decide (2 ≥ (2:ℕ)) = true by decide]
    exact x
  · have idx : 4*(k+d+1)-1-r = 4*(k+d+1-1-r/4)+0 := by omega
    simp only [idx,z,show r%2=1 by omega,show decide (3 ≥ (2:ℕ)) = true by decide,if_neg (by decide : ¬ (1:ℕ)=0)]
    exact y

#print axioms grouped_sound
end Uniform2754.LateProduct.Fast
