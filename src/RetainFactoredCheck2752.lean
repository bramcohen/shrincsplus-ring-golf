import RetainFactored2752

namespace RetainPacked2752.Products
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536
def smallTable : Tables := ⟨fun _ _ _ _ _ _ _ => 2^45,
  fun _ _ _ _ _ _ _ => 2^45, fun _ _ _ _ v => if v = 0 then 2^500 else 0⟩
def book := [[(1020*32400^2)^79, 257*(1020*32400^2)^79, 257^2*(1020*32400^2)^79]]
theorem eq_small : factored 2 book smallTable 0 1 0 1 0 0 0 2 0 =
    priceTables 2 book smallTable 0 1 0 1 0 0 0 2 0 := by decide +kernel
theorem eq_other : factored 2 book smallTable 0 1 0 1 0 0 0 0 0 =
    priceTables 2 book smallTable 0 1 0 1 0 0 0 0 0 := by decide +kernel
end RetainPacked2752.Products
