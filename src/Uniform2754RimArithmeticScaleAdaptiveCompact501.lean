import Uniform2754RimArithmeticScaleAdaptiveBuild
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support501
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def claims : List Claim := eval% buildClaims (sorted jobs01)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def rTree : RTree := eval% buildRTree claims
private def g := rTree.get 9

def right731 := g 0
def right735 := g 1
def right761 := g 2
def right762 := g 3
def right763 := g 4
def right765 := g 5
def right766 := g 6
def right767 := g 7
def right971 := g 8
def right975 := g 9
def right977 := g 10
def right978 := g 11
def right979 := g 12
def right981 := g 13
def right982 := g 14
def right983 := g 15
def right987 := g 16
def right991 := g 17
def right1001 := g 18
def right1002 := g 19
def right1003 := g 20
def right1005 := g 21
def right1006 := g 22
def right1007 := g 23
def right1008 := g 24
def right1009 := g 25
def right1010 := g 26
def right1011 := g 27
def right1012 := g 28
def right1013 := g 29
def right1014 := g 30
def right1015 := g 31
def right1017 := g 32
def right1018 := g 33
def right1019 := g 34
def right1021 := g 35
def right1022 := g 36
def right1023 := g 37
def right1243 := g 38
def right1247 := g 39
def right1273 := g 40
def right1274 := g 41
def right1275 := g 42
def right1277 := g 43
def right1278 := g 44
def right1279 := g 45
def right1483 := g 46
def right1487 := g 47
def right1489 := g 48
def right1490 := g 49
def right1491 := g 50
def right1493 := g 51
def right1494 := g 52
def right1495 := g 53
def right1499 := g 54
def right1503 := g 55
def right1513 := g 56
def right1514 := g 57
def right1515 := g 58
def right1517 := g 59
def right1518 := g 60
def right1519 := g 61
def right1520 := g 62
def right1521 := g 63
def right1522 := g 64
def right1523 := g 65
def right1524 := g 66
def right1525 := g 67
def right1526 := g 68
def right1527 := g 69
def right1529 := g 70
def right1530 := g 71
def right1531 := g 72
def right1533 := g 73
def right1534 := g 74
def right1535 := g 75
def right2651 := g 76
def right2655 := g 77
def right2681 := g 78
def right2682 := g 79
def right2683 := g 80
def right2685 := g 81
def right2686 := g 82
def right2687 := g 83
def right2699 := g 84
def right2703 := g 85
def right2705 := g 86
def right2706 := g 87
def right2709 := g 88
def right2710 := g 89
def right2715 := g 90
def right2719 := g 91
def right2729 := g 92
def right2730 := g 93
def right2731 := g 94
def right2733 := g 95
def right2734 := g 96
def right2735 := g 97
def right2736 := g 98
def right2737 := g 99
def right2738 := g 100
def right2740 := g 101
def right2741 := g 102
def right2742 := g 103
def right2745 := g 104
def right2746 := g 105
def right2747 := g 106
def right2749 := g 107
def right2750 := g 108
def right2751 := g 109
def right2779 := g 110
def right2783 := g 111
def right2809 := g 112
def right2810 := g 113
def right2811 := g 114
def right2813 := g 115
def right2814 := g 116
def right2815 := g 117
def right2891 := g 118
def right2895 := g 119
def right2897 := g 120
def right2898 := g 121
def right2899 := g 122
def right2901 := g 123
def right2902 := g 124
def right2903 := g 125
def right2907 := g 126
def right2911 := g 127
def right2921 := g 128
def right2922 := g 129
def right2923 := g 130
def right2925 := g 131
def right2926 := g 132
def right2927 := g 133
def right2928 := g 134
def right2929 := g 135
def right2930 := g 136
def right2931 := g 137
def right2932 := g 138
def right2933 := g 139
def right2934 := g 140
def right2935 := g 141
def right2937 := g 142
def right2938 := g 143
def right2939 := g 144
def right2941 := g 145
def right2942 := g 146
def right2943 := g 147
def right2945 := g 148
def right2946 := g 149
def right2947 := g 150
def right2949 := g 151
def right2950 := g 152
def right2951 := g 153
def right2955 := g 154
def right2959 := g 155
def right2961 := g 156
def right2962 := g 157
def right2963 := g 158
def right2965 := g 159
def right2966 := g 160
def right2967 := g 161
def right2971 := g 162
def right2975 := g 163
def right2976 := g 164
def right2977 := g 165
def right2978 := g 166
def right2979 := g 167
def right2980 := g 168
def right2981 := g 169
def right2982 := g 170
def right2983 := g 171
def right2985 := g 172
def right2986 := g 173
def right2987 := g 174
def right2989 := g 175
def right2990 := g 176
def right2991 := g 177
def right2992 := g 178
def right2993 := g 179
def right2994 := g 180
def right2995 := g 181
def right2996 := g 182
def right2997 := g 183
def right2998 := g 184
def right2999 := g 185
def right3001 := g 186
def right3002 := g 187
def right3003 := g 188
def right3005 := g 189
def right3006 := g 190
def right3007 := g 191
def right3019 := g 192
def right3023 := g 193
def right3025 := g 194
def right3026 := g 195
def right3027 := g 196
def right3029 := g 197
def right3030 := g 198
def right3031 := g 199
def right3035 := g 200
def right3039 := g 201
def right3049 := g 202
def right3050 := g 203
def right3051 := g 204
def right3053 := g 205
def right3054 := g 206
def right3055 := g 207
def right3056 := g 208
def right3057 := g 209
def right3058 := g 210
def right3059 := g 211
def right3060 := g 212
def right3061 := g 213
def right3062 := g 214
def right3063 := g 215
def right3065 := g 216
def right3066 := g 217
def right3067 := g 218
def right3069 := g 219
def right3070 := g 220
def right3071 := g 221
def right3163 := g 222
def right3167 := g 223
def right3193 := g 224
def right3194 := g 225
def right3195 := g 226
def right3197 := g 227
def right3198 := g 228
def right3199 := g 229
def right3211 := g 230
def right3215 := g 231
def right3217 := g 232
def right3218 := g 233
def right3221 := g 234
def right3222 := g 235
def right3227 := g 236
def right3231 := g 237
def right3241 := g 238
def right3242 := g 239
def right3243 := g 240
def right3245 := g 241
def right3246 := g 242
def right3247 := g 243
def right3248 := g 244
def right3249 := g 245
def right3250 := g 246
def right3252 := g 247
def right3253 := g 248
def right3254 := g 249
def right3257 := g 250
def right3258 := g 251
def right3259 := g 252
def right3261 := g 253
def right3262 := g 254
def right3263 := g 255
def right3291 := g 256
def right3295 := g 257
def right3321 := g 258
def right3322 := g 259
def right3323 := g 260
def right3325 := g 261
def right3326 := g 262
def right3327 := g 263
def right3403 := g 264
def right3407 := g 265
def right3409 := g 266
def right3410 := g 267
def right3411 := g 268
def right3413 := g 269
def right3414 := g 270
def right3415 := g 271
def right3419 := g 272
def right3423 := g 273
def right3433 := g 274
def right3434 := g 275
def right3435 := g 276
def right3437 := g 277
def right3438 := g 278
def right3439 := g 279
def right3440 := g 280
def right3441 := g 281
def right3442 := g 282
def right3443 := g 283
def right3444 := g 284
def right3445 := g 285
def right3446 := g 286
def right3447 := g 287
def right3449 := g 288
def right3450 := g 289
def right3451 := g 290
def right3453 := g 291
def right3454 := g 292
def right3455 := g 293
def right3457 := g 294
def right3458 := g 295
def right3459 := g 296
def right3461 := g 297
def right3462 := g 298
def right3463 := g 299
def right3467 := g 300
def right3471 := g 301
def right3473 := g 302
def right3474 := g 303
def right3475 := g 304
def right3477 := g 305
def right3478 := g 306
def right3479 := g 307
def right3483 := g 308
def right3487 := g 309
def right3488 := g 310
def right3489 := g 311
def right3490 := g 312
def right3491 := g 313
def right3492 := g 314
def right3493 := g 315
def right3494 := g 316
def right3495 := g 317
def right3497 := g 318
def right3498 := g 319
def right3499 := g 320
def right3501 := g 321
def right3502 := g 322
def right3503 := g 323
def right3504 := g 324
def right3505 := g 325
def right3506 := g 326
def right3507 := g 327
def right3508 := g 328
def right3509 := g 329
def right3510 := g 330
def right3511 := g 331
def right3513 := g 332
def right3514 := g 333
def right3515 := g 334
def right3517 := g 335
def right3518 := g 336
def right3519 := g 337
def right3531 := g 338
def right3535 := g 339
def right3537 := g 340
def right3538 := g 341
def right3539 := g 342
def right3541 := g 343
def right3542 := g 344
def right3543 := g 345
def right3547 := g 346
def right3551 := g 347
def right3561 := g 348
def right3562 := g 349
def right3563 := g 350
def right3565 := g 351
def right3566 := g 352
def right3567 := g 353
def right3568 := g 354
def right3569 := g 355
def right3570 := g 356
def right3571 := g 357
def right3572 := g 358
def right3573 := g 359
def right3574 := g 360
def right3575 := g 361
def right3577 := g 362
def right3578 := g 363
def right3579 := g 364
def right3581 := g 365
def right3582 := g 366
def right3583 := g 367

def routes := payload claims

private theorem order_ok : sorted jobs01 = lines claims := by
  apply eq_of_beq
  decide +kernel

private theorem ready_c0 : ((claims.drop 0).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c1 : ((claims.drop 32).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c2 : ((claims.drop 64).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c3 : ((claims.drop 96).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c4 : ((claims.drop 128).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c5 : ((claims.drop 160).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c6 : ((claims.drop 192).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c7 : ((claims.drop 224).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c8 : ((claims.drop 256).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c9 : ((claims.drop 288).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c10 : ((claims.drop 320).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c11 : ((claims.drop 352).take 16).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_end : (claims.drop 368).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel

private theorem ready_ok : ready claims = true :=
  ready_of_drop0 (ready_drop_step (by decide) ready_c0 (ready_drop_step (by decide) ready_c1 (ready_drop_step (by decide) ready_c2 (ready_drop_step (by decide) ready_c3 (ready_drop_step (by decide) ready_c4 (ready_drop_step (by decide) ready_c5 (ready_drop_step (by decide) ready_c6 (ready_drop_step (by decide) ready_c7 (ready_drop_step (by decide) ready_c8 (ready_drop_step (by decide) ready_c9 (ready_drop_step (by decide) ready_c10 (ready_drop_step (by decide) ready_c11 ready_end))))))))))))

theorem routes_ok : Covers [5,4,3,2] (0, 1) routes := by
  apply covered bank5 bank3 (0, 1) _ ready_ok
  rw [jobs01_eq, order_ok]

#print axioms order_ok
#print axioms routes_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support501
