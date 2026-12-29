import Uniform2752InteriorBandTariffCheck

/-! For part 4 of 4 of the loads `q` and coverage `c` of an ordinary slot (all `t ≤ 35`, `q`
from 4 to 28), `polynomial` keeps every term `split` assigns: no key is
assigned twice, so `resolve` drops nothing. -/

namespace Uniform2752InteriorBandTariffLength4
open Uniform2752InteriorBandTariff Uniform2752InteriorBandTariffCheck

theorem len_23_229 : (polynomial TK 23 229).length = (split TK 23 3 [] [] 229 128).length := by decide +kernel
theorem len_23_231 : (polynomial TK 23 231).length = (split TK 23 3 [] [] 231 128).length := by decide +kernel
theorem len_23_233 : (polynomial TK 23 233).length = (split TK 23 3 [] [] 233 128).length := by decide +kernel
theorem len_24_216 : (polynomial TK 24 216).length = (split TK 24 3 [] [] 216 128).length := by decide +kernel
theorem len_24_217 : (polynomial TK 24 217).length = (split TK 24 3 [] [] 217 128).length := by decide +kernel
theorem len_24_218 : (polynomial TK 24 218).length = (split TK 24 3 [] [] 218 128).length := by decide +kernel
theorem len_24_220 : (polynomial TK 24 220).length = (split TK 24 3 [] [] 220 128).length := by decide +kernel
theorem len_24_223 : (polynomial TK 24 223).length = (split TK 24 3 [] [] 223 128).length := by decide +kernel
theorem len_24_225 : (polynomial TK 24 225).length = (split TK 24 3 [] [] 225 128).length := by decide +kernel
theorem len_24_228 : (polynomial TK 24 228).length = (split TK 24 3 [] [] 228 128).length := by decide +kernel
theorem len_24_230 : (polynomial TK 24 230).length = (split TK 24 3 [] [] 230 128).length := by decide +kernel
theorem len_24_232 : (polynomial TK 24 232).length = (split TK 24 3 [] [] 232 128).length := by decide +kernel
theorem len_25_215 : (polynomial TK 25 215).length = (split TK 25 3 [] [] 215 128).length := by decide +kernel
theorem len_25_217 : (polynomial TK 25 217).length = (split TK 25 3 [] [] 217 128).length := by decide +kernel
theorem len_25_219 : (polynomial TK 25 219).length = (split TK 25 3 [] [] 219 128).length := by decide +kernel
theorem len_25_222 : (polynomial TK 25 222).length = (split TK 25 3 [] [] 222 128).length := by decide +kernel
theorem len_25_224 : (polynomial TK 25 224).length = (split TK 25 3 [] [] 224 128).length := by decide +kernel
theorem len_25_228 : (polynomial TK 25 228).length = (split TK 25 3 [] [] 228 128).length := by decide +kernel
theorem len_25_229 : (polynomial TK 25 229).length = (split TK 25 3 [] [] 229 128).length := by decide +kernel
theorem len_25_231 : (polynomial TK 25 231).length = (split TK 25 3 [] [] 231 128).length := by decide +kernel
theorem len_26_212 : (polynomial TK 26 212).length = (split TK 26 3 [] [] 212 128).length := by decide +kernel
theorem len_26_213 : (polynomial TK 26 213).length = (split TK 26 3 [] [] 213 128).length := by decide +kernel
theorem len_26_214 : (polynomial TK 26 214).length = (split TK 26 3 [] [] 214 128).length := by decide +kernel
theorem len_26_215 : (polynomial TK 26 215).length = (split TK 26 3 [] [] 215 128).length := by decide +kernel
theorem len_26_218 : (polynomial TK 26 218).length = (split TK 26 3 [] [] 218 128).length := by decide +kernel
theorem len_26_220 : (polynomial TK 26 220).length = (split TK 26 3 [] [] 220 128).length := by decide +kernel
theorem len_26_223 : (polynomial TK 26 223).length = (split TK 26 3 [] [] 223 128).length := by decide +kernel
theorem len_26_227 : (polynomial TK 26 227).length = (split TK 26 3 [] [] 227 128).length := by decide +kernel
theorem len_26_228 : (polynomial TK 26 228).length = (split TK 26 3 [] [] 228 128).length := by decide +kernel
theorem len_26_230 : (polynomial TK 26 230).length = (split TK 26 3 [] [] 230 128).length := by decide +kernel
theorem len_27_210 : (polynomial TK 27 210).length = (split TK 27 3 [] [] 210 128).length := by decide +kernel
theorem len_27_211 : (polynomial TK 27 211).length = (split TK 27 3 [] [] 211 128).length := by decide +kernel
theorem len_27_212 : (polynomial TK 27 212).length = (split TK 27 3 [] [] 212 128).length := by decide +kernel
theorem len_27_214 : (polynomial TK 27 214).length = (split TK 27 3 [] [] 214 128).length := by decide +kernel
theorem len_27_216 : (polynomial TK 27 216).length = (split TK 27 3 [] [] 216 128).length := by decide +kernel
theorem len_27_219 : (polynomial TK 27 219).length = (split TK 27 3 [] [] 219 128).length := by decide +kernel
theorem len_27_222 : (polynomial TK 27 222).length = (split TK 27 3 [] [] 222 128).length := by decide +kernel
theorem len_27_226 : (polynomial TK 27 226).length = (split TK 27 3 [] [] 226 128).length := by decide +kernel
theorem len_27_227 : (polynomial TK 27 227).length = (split TK 27 3 [] [] 227 128).length := by decide +kernel
theorem len_27_229 : (polynomial TK 27 229).length = (split TK 27 3 [] [] 229 128).length := by decide +kernel
theorem len_28_208 : (polynomial TK 28 208).length = (split TK 28 3 [] [] 208 128).length := by decide +kernel
theorem len_28_209 : (polynomial TK 28 209).length = (split TK 28 3 [] [] 209 128).length := by decide +kernel
theorem len_28_210 : (polynomial TK 28 210).length = (split TK 28 3 [] [] 210 128).length := by decide +kernel
theorem len_28_211 : (polynomial TK 28 211).length = (split TK 28 3 [] [] 211 128).length := by decide +kernel
theorem len_28_213 : (polynomial TK 28 213).length = (split TK 28 3 [] [] 213 128).length := by decide +kernel
theorem len_28_215 : (polynomial TK 28 215).length = (split TK 28 3 [] [] 215 128).length := by decide +kernel
theorem len_28_218 : (polynomial TK 28 218).length = (split TK 28 3 [] [] 218 128).length := by decide +kernel
theorem len_28_221 : (polynomial TK 28 221).length = (split TK 28 3 [] [] 221 128).length := by decide +kernel
theorem len_28_225 : (polynomial TK 28 225).length = (split TK 28 3 [] [] 225 128).length := by decide +kernel
theorem len_28_226 : (polynomial TK 28 226).length = (split TK 28 3 [] [] 226 128).length := by decide +kernel
theorem len_28_228 : (polynomial TK 28 228).length = (split TK 28 3 [] [] 228 128).length := by decide +kernel

end Uniform2752InteriorBandTariffLength4
