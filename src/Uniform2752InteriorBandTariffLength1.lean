import Uniform2752InteriorBandTariffCheck

/-! For part 1 of 4 of the loads `q` and coverage `c` of an ordinary slot (all `t ≤ 35`, `q`
from 4 to 28), `polynomial` keeps every term `split` assigns: no key is
assigned twice, so `resolve` drops nothing. -/

namespace Uniform2752InteriorBandTariffLength1
open Uniform2752InteriorBandTariff Uniform2752InteriorBandTariffCheck

theorem len_4_245 : (polynomial TK 4 245).length = (split TK 4 3 [] [] 245 128).length := by decide +kernel
theorem len_4_246 : (polynomial TK 4 246).length = (split TK 4 3 [] [] 246 128).length := by decide +kernel
theorem len_4_247 : (polynomial TK 4 247).length = (split TK 4 3 [] [] 247 128).length := by decide +kernel
theorem len_4_249 : (polynomial TK 4 249).length = (split TK 4 3 [] [] 249 128).length := by decide +kernel
theorem len_4_250 : (polynomial TK 4 250).length = (split TK 4 3 [] [] 250 128).length := by decide +kernel
theorem len_4_251 : (polynomial TK 4 251).length = (split TK 4 3 [] [] 251 128).length := by decide +kernel
theorem len_4_252 : (polynomial TK 4 252).length = (split TK 4 3 [] [] 252 128).length := by decide +kernel
theorem len_5_244 : (polynomial TK 5 244).length = (split TK 5 3 [] [] 244 128).length := by decide +kernel
theorem len_5_245 : (polynomial TK 5 245).length = (split TK 5 3 [] [] 245 128).length := by decide +kernel
theorem len_5_247 : (polynomial TK 5 247).length = (split TK 5 3 [] [] 247 128).length := by decide +kernel
theorem len_5_249 : (polynomial TK 5 249).length = (split TK 5 3 [] [] 249 128).length := by decide +kernel
theorem len_5_250 : (polynomial TK 5 250).length = (split TK 5 3 [] [] 250 128).length := by decide +kernel
theorem len_5_251 : (polynomial TK 5 251).length = (split TK 5 3 [] [] 251 128).length := by decide +kernel
theorem len_6_243 : (polynomial TK 6 243).length = (split TK 6 3 [] [] 243 128).length := by decide +kernel
theorem len_6_244 : (polynomial TK 6 244).length = (split TK 6 3 [] [] 244 128).length := by decide +kernel
theorem len_6_245 : (polynomial TK 6 245).length = (split TK 6 3 [] [] 245 128).length := by decide +kernel
theorem len_6_247 : (polynomial TK 6 247).length = (split TK 6 3 [] [] 247 128).length := by decide +kernel
theorem len_6_248 : (polynomial TK 6 248).length = (split TK 6 3 [] [] 248 128).length := by decide +kernel
theorem len_6_249 : (polynomial TK 6 249).length = (split TK 6 3 [] [] 249 128).length := by decide +kernel
theorem len_6_250 : (polynomial TK 6 250).length = (split TK 6 3 [] [] 250 128).length := by decide +kernel
theorem len_7_241 : (polynomial TK 7 241).length = (split TK 7 3 [] [] 241 128).length := by decide +kernel
theorem len_7_242 : (polynomial TK 7 242).length = (split TK 7 3 [] [] 242 128).length := by decide +kernel
theorem len_7_243 : (polynomial TK 7 243).length = (split TK 7 3 [] [] 243 128).length := by decide +kernel
theorem len_7_244 : (polynomial TK 7 244).length = (split TK 7 3 [] [] 244 128).length := by decide +kernel
theorem len_7_245 : (polynomial TK 7 245).length = (split TK 7 3 [] [] 245 128).length := by decide +kernel
theorem len_7_246 : (polynomial TK 7 246).length = (split TK 7 3 [] [] 246 128).length := by decide +kernel
theorem len_7_247 : (polynomial TK 7 247).length = (split TK 7 3 [] [] 247 128).length := by decide +kernel
theorem len_7_249 : (polynomial TK 7 249).length = (split TK 7 3 [] [] 249 128).length := by decide +kernel
theorem len_8_240 : (polynomial TK 8 240).length = (split TK 8 3 [] [] 240 128).length := by decide +kernel
theorem len_8_241 : (polynomial TK 8 241).length = (split TK 8 3 [] [] 241 128).length := by decide +kernel
theorem len_8_242 : (polynomial TK 8 242).length = (split TK 8 3 [] [] 242 128).length := by decide +kernel
theorem len_8_244 : (polynomial TK 8 244).length = (split TK 8 3 [] [] 244 128).length := by decide +kernel
theorem len_8_245 : (polynomial TK 8 245).length = (split TK 8 3 [] [] 245 128).length := by decide +kernel
theorem len_8_246 : (polynomial TK 8 246).length = (split TK 8 3 [] [] 246 128).length := by decide +kernel
theorem len_8_248 : (polynomial TK 8 248).length = (split TK 8 3 [] [] 248 128).length := by decide +kernel
theorem len_9_239 : (polynomial TK 9 239).length = (split TK 9 3 [] [] 239 128).length := by decide +kernel
theorem len_9_240 : (polynomial TK 9 240).length = (split TK 9 3 [] [] 240 128).length := by decide +kernel
theorem len_9_242 : (polynomial TK 9 242).length = (split TK 9 3 [] [] 242 128).length := by decide +kernel
theorem len_9_243 : (polynomial TK 9 243).length = (split TK 9 3 [] [] 243 128).length := by decide +kernel
theorem len_9_244 : (polynomial TK 9 244).length = (split TK 9 3 [] [] 244 128).length := by decide +kernel
theorem len_9_245 : (polynomial TK 9 245).length = (split TK 9 3 [] [] 245 128).length := by decide +kernel
theorem len_9_247 : (polynomial TK 9 247).length = (split TK 9 3 [] [] 247 128).length := by decide +kernel
theorem len_10_237 : (polynomial TK 10 237).length = (split TK 10 3 [] [] 237 128).length := by decide +kernel
theorem len_10_238 : (polynomial TK 10 238).length = (split TK 10 3 [] [] 238 128).length := by decide +kernel
theorem len_10_239 : (polynomial TK 10 239).length = (split TK 10 3 [] [] 239 128).length := by decide +kernel
theorem len_10_240 : (polynomial TK 10 240).length = (split TK 10 3 [] [] 240 128).length := by decide +kernel
theorem len_10_241 : (polynomial TK 10 241).length = (split TK 10 3 [] [] 241 128).length := by decide +kernel
theorem len_10_242 : (polynomial TK 10 242).length = (split TK 10 3 [] [] 242 128).length := by decide +kernel
theorem len_10_244 : (polynomial TK 10 244).length = (split TK 10 3 [] [] 244 128).length := by decide +kernel
theorem len_10_246 : (polynomial TK 10 246).length = (split TK 10 3 [] [] 246 128).length := by decide +kernel
theorem len_11_236 : (polynomial TK 11 236).length = (split TK 11 3 [] [] 236 128).length := by decide +kernel

end Uniform2752InteriorBandTariffLength1
