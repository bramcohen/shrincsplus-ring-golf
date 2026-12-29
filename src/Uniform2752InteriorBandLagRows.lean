import Uniform2752InteriorBandCertRate

/-! Extract the eleven input rows of one directional site price.
Taking a prefix does not truncate any donor that can reach the site. -/
namespace Uniform2752InteriorBandRates
set_option autoImplicit false

def lag (sel : List (List ℕ)) (s b f n : ℕ) :=
  if s < n then zero10 else take sel b f (s-n)

def incoming (sel : List (List ℕ)) (s b f : ℕ) (z : Bool) :=
  (if z then lag sel s b f 9 else zero10) ::
    (List.range 10).map fun i => lag sel s b f (10+i)

variable {K : Consts} {P : Uniform2752InteriorBandPrice.Consts} {I : Inputs}
    {sel : List (List ℕ)}

theorem Cert.row_size (h : Cert K P I sel) (shape : P.shape.length = 8)
    (m b f t : ℕ) : (take (sel.take m) b f t).length = 10 := by
  have zero : zero10.length = 10 := by simp [zero10]
  unfold take
  dsimp only
  split
  · exact zero
  split
  · exact zero
  by_cases lt : t < m
  · have len : t < sel.length := by rw [h.1]; omega
    have eq : (sel.take m).getD t zero10 = sel.getD t zero10 := by
      rw [List.getD_eq_getElem _ _ (by simp [lt,len]),List.getElem_take,
        List.getD_eq_getElem _ _ len]
    rw [eq]
    exact (h.covers shape (t := t) (by omega) (f := 0) (by decide)).1
  rw [List.getD,List.getElem?_eq_none (by rw [List.length_take]; omega)]
  exact zero

theorem incoming_at (v : List (List ℕ)) (s b f : ℕ) (z : Bool) (i : ℕ) (hi : i < 10) :
    (incoming v s b f z).getD (i+1) [] = lag v s b f (10+i) := by
  change ((List.range 10).map (fun j => lag v s b f (10+j))).getD i [] = _
  exact lookup_range _ _ hi

theorem Cert.incoming_size (h : Cert K P I sel) (shape : P.shape.length = 8)
    (m s b f : ℕ) (z : Bool) (i : ℕ) (hi : i < 11) :
    ((incoming (sel.take m) s b f z).getD i []).length = 10 := by
  have zero : zero10.length = 10 := by simp [zero10]
  have sz (n : ℕ) : (lag (sel.take m) s b f n).length = 10 := by
    unfold lag
    split
    · exact zero
    exact h.row_size shape _ _ _ _
  cases i with
  | zero =>
    change (if z then lag (sel.take m) s b f 9 else zero10).length = 10
    split
    · exact sz _
    exact zero
  | succ i =>
    rw [incoming_at _ _ _ _ _ _ (by omega)]
    exact sz _

#print axioms Cert.incoming_size
end Uniform2752InteriorBandRates
