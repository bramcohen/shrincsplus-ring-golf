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

def right731 : Endpoints := rTree.get 9 0
def right735 : Endpoints := rTree.get 9 1
def right761 : Endpoints := rTree.get 9 2
def right762 : Endpoints := rTree.get 9 3
def right763 : Endpoints := rTree.get 9 4
def right765 : Endpoints := rTree.get 9 5
def right766 : Endpoints := rTree.get 9 6
def right767 : Endpoints := rTree.get 9 7
def right971 : Endpoints := rTree.get 9 8
def right975 : Endpoints := rTree.get 9 9
def right977 : Endpoints := rTree.get 9 10
def right978 : Endpoints := rTree.get 9 11
def right979 : Endpoints := rTree.get 9 12
def right981 : Endpoints := rTree.get 9 13
def right982 : Endpoints := rTree.get 9 14
def right983 : Endpoints := rTree.get 9 15
def right987 : Endpoints := rTree.get 9 16
def right991 : Endpoints := rTree.get 9 17
def right1001 : Endpoints := rTree.get 9 18
def right1002 : Endpoints := rTree.get 9 19
def right1003 : Endpoints := rTree.get 9 20
def right1005 : Endpoints := rTree.get 9 21
def right1006 : Endpoints := rTree.get 9 22
def right1007 : Endpoints := rTree.get 9 23
def right1008 : Endpoints := rTree.get 9 24
def right1009 : Endpoints := rTree.get 9 25
def right1010 : Endpoints := rTree.get 9 26
def right1011 : Endpoints := rTree.get 9 27
def right1012 : Endpoints := rTree.get 9 28
def right1013 : Endpoints := rTree.get 9 29
def right1014 : Endpoints := rTree.get 9 30
def right1015 : Endpoints := rTree.get 9 31
def right1017 : Endpoints := rTree.get 9 32
def right1018 : Endpoints := rTree.get 9 33
def right1019 : Endpoints := rTree.get 9 34
def right1021 : Endpoints := rTree.get 9 35
def right1022 : Endpoints := rTree.get 9 36
def right1023 : Endpoints := rTree.get 9 37
def right1243 : Endpoints := rTree.get 9 38
def right1247 : Endpoints := rTree.get 9 39
def right1273 : Endpoints := rTree.get 9 40
def right1274 : Endpoints := rTree.get 9 41
def right1275 : Endpoints := rTree.get 9 42
def right1277 : Endpoints := rTree.get 9 43
def right1278 : Endpoints := rTree.get 9 44
def right1279 : Endpoints := rTree.get 9 45
def right1483 : Endpoints := rTree.get 9 46
def right1487 : Endpoints := rTree.get 9 47
def right1489 : Endpoints := rTree.get 9 48
def right1490 : Endpoints := rTree.get 9 49
def right1491 : Endpoints := rTree.get 9 50
def right1493 : Endpoints := rTree.get 9 51
def right1494 : Endpoints := rTree.get 9 52
def right1495 : Endpoints := rTree.get 9 53
def right1499 : Endpoints := rTree.get 9 54
def right1503 : Endpoints := rTree.get 9 55
def right1513 : Endpoints := rTree.get 9 56
def right1514 : Endpoints := rTree.get 9 57
def right1515 : Endpoints := rTree.get 9 58
def right1517 : Endpoints := rTree.get 9 59
def right1518 : Endpoints := rTree.get 9 60
def right1519 : Endpoints := rTree.get 9 61
def right1520 : Endpoints := rTree.get 9 62
def right1521 : Endpoints := rTree.get 9 63
def right1522 : Endpoints := rTree.get 9 64
def right1523 : Endpoints := rTree.get 9 65
def right1524 : Endpoints := rTree.get 9 66
def right1525 : Endpoints := rTree.get 9 67
def right1526 : Endpoints := rTree.get 9 68
def right1527 : Endpoints := rTree.get 9 69
def right1529 : Endpoints := rTree.get 9 70
def right1530 : Endpoints := rTree.get 9 71
def right1531 : Endpoints := rTree.get 9 72
def right1533 : Endpoints := rTree.get 9 73
def right1534 : Endpoints := rTree.get 9 74
def right1535 : Endpoints := rTree.get 9 75
def right2651 : Endpoints := rTree.get 9 76
def right2655 : Endpoints := rTree.get 9 77
def right2681 : Endpoints := rTree.get 9 78
def right2682 : Endpoints := rTree.get 9 79
def right2683 : Endpoints := rTree.get 9 80
def right2685 : Endpoints := rTree.get 9 81
def right2686 : Endpoints := rTree.get 9 82
def right2687 : Endpoints := rTree.get 9 83
def right2699 : Endpoints := rTree.get 9 84
def right2703 : Endpoints := rTree.get 9 85
def right2705 : Endpoints := rTree.get 9 86
def right2706 : Endpoints := rTree.get 9 87
def right2709 : Endpoints := rTree.get 9 88
def right2710 : Endpoints := rTree.get 9 89
def right2715 : Endpoints := rTree.get 9 90
def right2719 : Endpoints := rTree.get 9 91
def right2729 : Endpoints := rTree.get 9 92
def right2730 : Endpoints := rTree.get 9 93
def right2731 : Endpoints := rTree.get 9 94
def right2733 : Endpoints := rTree.get 9 95
def right2734 : Endpoints := rTree.get 9 96
def right2735 : Endpoints := rTree.get 9 97
def right2736 : Endpoints := rTree.get 9 98
def right2737 : Endpoints := rTree.get 9 99
def right2738 : Endpoints := rTree.get 9 100
def right2740 : Endpoints := rTree.get 9 101
def right2741 : Endpoints := rTree.get 9 102
def right2742 : Endpoints := rTree.get 9 103
def right2745 : Endpoints := rTree.get 9 104
def right2746 : Endpoints := rTree.get 9 105
def right2747 : Endpoints := rTree.get 9 106
def right2749 : Endpoints := rTree.get 9 107
def right2750 : Endpoints := rTree.get 9 108
def right2751 : Endpoints := rTree.get 9 109
def right2779 : Endpoints := rTree.get 9 110
def right2783 : Endpoints := rTree.get 9 111
def right2809 : Endpoints := rTree.get 9 112
def right2810 : Endpoints := rTree.get 9 113
def right2811 : Endpoints := rTree.get 9 114
def right2813 : Endpoints := rTree.get 9 115
def right2814 : Endpoints := rTree.get 9 116
def right2815 : Endpoints := rTree.get 9 117
def right2891 : Endpoints := rTree.get 9 118
def right2895 : Endpoints := rTree.get 9 119
def right2897 : Endpoints := rTree.get 9 120
def right2898 : Endpoints := rTree.get 9 121
def right2899 : Endpoints := rTree.get 9 122
def right2901 : Endpoints := rTree.get 9 123
def right2902 : Endpoints := rTree.get 9 124
def right2903 : Endpoints := rTree.get 9 125
def right2907 : Endpoints := rTree.get 9 126
def right2911 : Endpoints := rTree.get 9 127
def right2921 : Endpoints := rTree.get 9 128
def right2922 : Endpoints := rTree.get 9 129
def right2923 : Endpoints := rTree.get 9 130
def right2925 : Endpoints := rTree.get 9 131
def right2926 : Endpoints := rTree.get 9 132
def right2927 : Endpoints := rTree.get 9 133
def right2928 : Endpoints := rTree.get 9 134
def right2929 : Endpoints := rTree.get 9 135
def right2930 : Endpoints := rTree.get 9 136
def right2931 : Endpoints := rTree.get 9 137
def right2932 : Endpoints := rTree.get 9 138
def right2933 : Endpoints := rTree.get 9 139
def right2934 : Endpoints := rTree.get 9 140
def right2935 : Endpoints := rTree.get 9 141
def right2937 : Endpoints := rTree.get 9 142
def right2938 : Endpoints := rTree.get 9 143
def right2939 : Endpoints := rTree.get 9 144
def right2941 : Endpoints := rTree.get 9 145
def right2942 : Endpoints := rTree.get 9 146
def right2943 : Endpoints := rTree.get 9 147
def right2945 : Endpoints := rTree.get 9 148
def right2946 : Endpoints := rTree.get 9 149
def right2947 : Endpoints := rTree.get 9 150
def right2949 : Endpoints := rTree.get 9 151
def right2950 : Endpoints := rTree.get 9 152
def right2951 : Endpoints := rTree.get 9 153
def right2955 : Endpoints := rTree.get 9 154
def right2959 : Endpoints := rTree.get 9 155
def right2961 : Endpoints := rTree.get 9 156
def right2962 : Endpoints := rTree.get 9 157
def right2963 : Endpoints := rTree.get 9 158
def right2965 : Endpoints := rTree.get 9 159
def right2966 : Endpoints := rTree.get 9 160
def right2967 : Endpoints := rTree.get 9 161
def right2971 : Endpoints := rTree.get 9 162
def right2975 : Endpoints := rTree.get 9 163
def right2976 : Endpoints := rTree.get 9 164
def right2977 : Endpoints := rTree.get 9 165
def right2978 : Endpoints := rTree.get 9 166
def right2979 : Endpoints := rTree.get 9 167
def right2980 : Endpoints := rTree.get 9 168
def right2981 : Endpoints := rTree.get 9 169
def right2982 : Endpoints := rTree.get 9 170
def right2983 : Endpoints := rTree.get 9 171
def right2985 : Endpoints := rTree.get 9 172
def right2986 : Endpoints := rTree.get 9 173
def right2987 : Endpoints := rTree.get 9 174
def right2989 : Endpoints := rTree.get 9 175
def right2990 : Endpoints := rTree.get 9 176
def right2991 : Endpoints := rTree.get 9 177
def right2992 : Endpoints := rTree.get 9 178
def right2993 : Endpoints := rTree.get 9 179
def right2994 : Endpoints := rTree.get 9 180
def right2995 : Endpoints := rTree.get 9 181
def right2996 : Endpoints := rTree.get 9 182
def right2997 : Endpoints := rTree.get 9 183
def right2998 : Endpoints := rTree.get 9 184
def right2999 : Endpoints := rTree.get 9 185
def right3001 : Endpoints := rTree.get 9 186
def right3002 : Endpoints := rTree.get 9 187
def right3003 : Endpoints := rTree.get 9 188
def right3005 : Endpoints := rTree.get 9 189
def right3006 : Endpoints := rTree.get 9 190
def right3007 : Endpoints := rTree.get 9 191
def right3019 : Endpoints := rTree.get 9 192
def right3023 : Endpoints := rTree.get 9 193
def right3025 : Endpoints := rTree.get 9 194
def right3026 : Endpoints := rTree.get 9 195
def right3027 : Endpoints := rTree.get 9 196
def right3029 : Endpoints := rTree.get 9 197
def right3030 : Endpoints := rTree.get 9 198
def right3031 : Endpoints := rTree.get 9 199
def right3035 : Endpoints := rTree.get 9 200
def right3039 : Endpoints := rTree.get 9 201
def right3049 : Endpoints := rTree.get 9 202
def right3050 : Endpoints := rTree.get 9 203
def right3051 : Endpoints := rTree.get 9 204
def right3053 : Endpoints := rTree.get 9 205
def right3054 : Endpoints := rTree.get 9 206
def right3055 : Endpoints := rTree.get 9 207
def right3056 : Endpoints := rTree.get 9 208
def right3057 : Endpoints := rTree.get 9 209
def right3058 : Endpoints := rTree.get 9 210
def right3059 : Endpoints := rTree.get 9 211
def right3060 : Endpoints := rTree.get 9 212
def right3061 : Endpoints := rTree.get 9 213
def right3062 : Endpoints := rTree.get 9 214
def right3063 : Endpoints := rTree.get 9 215
def right3065 : Endpoints := rTree.get 9 216
def right3066 : Endpoints := rTree.get 9 217
def right3067 : Endpoints := rTree.get 9 218
def right3069 : Endpoints := rTree.get 9 219
def right3070 : Endpoints := rTree.get 9 220
def right3071 : Endpoints := rTree.get 9 221
def right3163 : Endpoints := rTree.get 9 222
def right3167 : Endpoints := rTree.get 9 223
def right3193 : Endpoints := rTree.get 9 224
def right3194 : Endpoints := rTree.get 9 225
def right3195 : Endpoints := rTree.get 9 226
def right3197 : Endpoints := rTree.get 9 227
def right3198 : Endpoints := rTree.get 9 228
def right3199 : Endpoints := rTree.get 9 229
def right3211 : Endpoints := rTree.get 9 230
def right3215 : Endpoints := rTree.get 9 231
def right3217 : Endpoints := rTree.get 9 232
def right3218 : Endpoints := rTree.get 9 233
def right3221 : Endpoints := rTree.get 9 234
def right3222 : Endpoints := rTree.get 9 235
def right3227 : Endpoints := rTree.get 9 236
def right3231 : Endpoints := rTree.get 9 237
def right3241 : Endpoints := rTree.get 9 238
def right3242 : Endpoints := rTree.get 9 239
def right3243 : Endpoints := rTree.get 9 240
def right3245 : Endpoints := rTree.get 9 241
def right3246 : Endpoints := rTree.get 9 242
def right3247 : Endpoints := rTree.get 9 243
def right3248 : Endpoints := rTree.get 9 244
def right3249 : Endpoints := rTree.get 9 245
def right3250 : Endpoints := rTree.get 9 246
def right3252 : Endpoints := rTree.get 9 247
def right3253 : Endpoints := rTree.get 9 248
def right3254 : Endpoints := rTree.get 9 249
def right3257 : Endpoints := rTree.get 9 250
def right3258 : Endpoints := rTree.get 9 251
def right3259 : Endpoints := rTree.get 9 252
def right3261 : Endpoints := rTree.get 9 253
def right3262 : Endpoints := rTree.get 9 254
def right3263 : Endpoints := rTree.get 9 255
def right3291 : Endpoints := rTree.get 9 256
def right3295 : Endpoints := rTree.get 9 257
def right3321 : Endpoints := rTree.get 9 258
def right3322 : Endpoints := rTree.get 9 259
def right3323 : Endpoints := rTree.get 9 260
def right3325 : Endpoints := rTree.get 9 261
def right3326 : Endpoints := rTree.get 9 262
def right3327 : Endpoints := rTree.get 9 263
def right3403 : Endpoints := rTree.get 9 264
def right3407 : Endpoints := rTree.get 9 265
def right3409 : Endpoints := rTree.get 9 266
def right3410 : Endpoints := rTree.get 9 267
def right3411 : Endpoints := rTree.get 9 268
def right3413 : Endpoints := rTree.get 9 269
def right3414 : Endpoints := rTree.get 9 270
def right3415 : Endpoints := rTree.get 9 271
def right3419 : Endpoints := rTree.get 9 272
def right3423 : Endpoints := rTree.get 9 273
def right3433 : Endpoints := rTree.get 9 274
def right3434 : Endpoints := rTree.get 9 275
def right3435 : Endpoints := rTree.get 9 276
def right3437 : Endpoints := rTree.get 9 277
def right3438 : Endpoints := rTree.get 9 278
def right3439 : Endpoints := rTree.get 9 279
def right3440 : Endpoints := rTree.get 9 280
def right3441 : Endpoints := rTree.get 9 281
def right3442 : Endpoints := rTree.get 9 282
def right3443 : Endpoints := rTree.get 9 283
def right3444 : Endpoints := rTree.get 9 284
def right3445 : Endpoints := rTree.get 9 285
def right3446 : Endpoints := rTree.get 9 286
def right3447 : Endpoints := rTree.get 9 287
def right3449 : Endpoints := rTree.get 9 288
def right3450 : Endpoints := rTree.get 9 289
def right3451 : Endpoints := rTree.get 9 290
def right3453 : Endpoints := rTree.get 9 291
def right3454 : Endpoints := rTree.get 9 292
def right3455 : Endpoints := rTree.get 9 293
def right3457 : Endpoints := rTree.get 9 294
def right3458 : Endpoints := rTree.get 9 295
def right3459 : Endpoints := rTree.get 9 296
def right3461 : Endpoints := rTree.get 9 297
def right3462 : Endpoints := rTree.get 9 298
def right3463 : Endpoints := rTree.get 9 299
def right3467 : Endpoints := rTree.get 9 300
def right3471 : Endpoints := rTree.get 9 301
def right3473 : Endpoints := rTree.get 9 302
def right3474 : Endpoints := rTree.get 9 303
def right3475 : Endpoints := rTree.get 9 304
def right3477 : Endpoints := rTree.get 9 305
def right3478 : Endpoints := rTree.get 9 306
def right3479 : Endpoints := rTree.get 9 307
def right3483 : Endpoints := rTree.get 9 308
def right3487 : Endpoints := rTree.get 9 309
def right3488 : Endpoints := rTree.get 9 310
def right3489 : Endpoints := rTree.get 9 311
def right3490 : Endpoints := rTree.get 9 312
def right3491 : Endpoints := rTree.get 9 313
def right3492 : Endpoints := rTree.get 9 314
def right3493 : Endpoints := rTree.get 9 315
def right3494 : Endpoints := rTree.get 9 316
def right3495 : Endpoints := rTree.get 9 317
def right3497 : Endpoints := rTree.get 9 318
def right3498 : Endpoints := rTree.get 9 319
def right3499 : Endpoints := rTree.get 9 320
def right3501 : Endpoints := rTree.get 9 321
def right3502 : Endpoints := rTree.get 9 322
def right3503 : Endpoints := rTree.get 9 323
def right3504 : Endpoints := rTree.get 9 324
def right3505 : Endpoints := rTree.get 9 325
def right3506 : Endpoints := rTree.get 9 326
def right3507 : Endpoints := rTree.get 9 327
def right3508 : Endpoints := rTree.get 9 328
def right3509 : Endpoints := rTree.get 9 329
def right3510 : Endpoints := rTree.get 9 330
def right3511 : Endpoints := rTree.get 9 331
def right3513 : Endpoints := rTree.get 9 332
def right3514 : Endpoints := rTree.get 9 333
def right3515 : Endpoints := rTree.get 9 334
def right3517 : Endpoints := rTree.get 9 335
def right3518 : Endpoints := rTree.get 9 336
def right3519 : Endpoints := rTree.get 9 337
def right3531 : Endpoints := rTree.get 9 338
def right3535 : Endpoints := rTree.get 9 339
def right3537 : Endpoints := rTree.get 9 340
def right3538 : Endpoints := rTree.get 9 341
def right3539 : Endpoints := rTree.get 9 342
def right3541 : Endpoints := rTree.get 9 343
def right3542 : Endpoints := rTree.get 9 344
def right3543 : Endpoints := rTree.get 9 345
def right3547 : Endpoints := rTree.get 9 346
def right3551 : Endpoints := rTree.get 9 347
def right3561 : Endpoints := rTree.get 9 348
def right3562 : Endpoints := rTree.get 9 349
def right3563 : Endpoints := rTree.get 9 350
def right3565 : Endpoints := rTree.get 9 351
def right3566 : Endpoints := rTree.get 9 352
def right3567 : Endpoints := rTree.get 9 353
def right3568 : Endpoints := rTree.get 9 354
def right3569 : Endpoints := rTree.get 9 355
def right3570 : Endpoints := rTree.get 9 356
def right3571 : Endpoints := rTree.get 9 357
def right3572 : Endpoints := rTree.get 9 358
def right3573 : Endpoints := rTree.get 9 359
def right3574 : Endpoints := rTree.get 9 360
def right3575 : Endpoints := rTree.get 9 361
def right3577 : Endpoints := rTree.get 9 362
def right3578 : Endpoints := rTree.get 9 363
def right3579 : Endpoints := rTree.get 9 364
def right3581 : Endpoints := rTree.get 9 365
def right3582 : Endpoints := rTree.get 9 366
def right3583 : Endpoints := rTree.get 9 367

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
