import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,66,26⟩
def factors := Factors.ofNum 4265 5142 4425

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d342fc2fd453a9c00d342fc2fd453a9c0000000000000000000d542fc2fd453a9c00d542fc2fd453a9c0000000000000000000d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨48,65538,0xd5d43d71b7494a4000000000000000000000000000000000000d731277dbf6a29a000000000000000000000000000000000000d764a30bbafecde00d910473eae4394c00d5089734b94213700d96b6eeeb0e1a3d00d56150e3cb6cff700d9e49db7a5b7c3600d5d4bf27947f6d600db424b5bb6de39300d732ca555507fdb00dba4f6094fb1f3000d770c30ce7185e100dbc2f080051f77a00d30660ffa259b00000000000000000000000000000000000000d7212da108bc436000000000000000000000000000000000000d778ad139cae897000000000000000000000000000000000000d7b7098505e5dd100d574eaca24237b300d5470208a63662500d5f1b88c3613e3600d5b48fb6faee55600d74bb2c9f83ebfa00d7217f0be0062e900d7b89ab54ff4b2e00d77abae100218b900d91dda40358df1d00d7c642327ea274600d91ec2059ac3bb700d31a6845d8d805b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨139,65538,0xd79f28f7323d56200d756895e98c405800d7c409125f61f7c00d772100d35cef5800d7d9828af56f0c800d778b4497cbc3c100d7cd2815249100500d755f7c6e80e76a00d76c64dfbe7d7c700d57ece0520c07f900d38a9604c56cf5500cfa9718c42c17e6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68892,0xd5f560db309ab6800d5fc0b1b31d3be100d70035dc78dd49000d5339f49746df3000d54bcce76b7e7b500d55993a9d0669d400cf8cec7bf7f7c2300d1a0cb3a4a7157300d30ba59ab7deba400db894b4f9dd6cee00d7586715e24964400db6c5a38daa8b7100d73a534c3096eb000db3a5aac6f863b800d701b3986ab726500d9e2d21f3a70e2000d562519e4ca80f400d91b9cceac537af00d32fe88a720df9b00d39918625baa96600c9ad868d5dbcc8100d5f1fe57e7e3c2e00d5f8a897e91cca600d5fd0935a9039e700d5310b02ddf8c7a00d54938a0d5094ff00d556ff6339f171c00cf80c38b5b8dd1100d19ab6c1fc3c5ea00d3089b5e90c43df00d91334ed7e6dadb00d75648965bfc0a100d7ff651e569a3e400d7385cee4b1480900d7ba66f3b57473c00d7000256c65bac700d754ff9219bf2d700d55fbd57b632e3c00d590e1551f184a700d32cde4e4af37d700d10b2cb1b231ca500c9929202f234dcc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨630,75997,0xd3f90857134d23900d5000cefbc2b13a0000000000000000000d30dbf6ca321ed500d32224a88ff8b480000000000000000000cd22f13044e040000cf16a066057ce2a00db0466b6ab0d42400d5b8874cf5db00d00d9b31279f12f0b500d568b08fbcdb13c00d94d3a0faef8b1600d5027c7dd6227c600d7bf4b1a32803b900d32f874965b4bab00d5b74ebc3a4bc0400cf80c2f800422ed00cf1fb9b8fd6ebd200c70280943728b4a0000000000000000000d3f13748a18eaa600d3f83ecc27ee4d00000000000000000000d3082f151c6acca00d31c79d9678f3090000000000000000000cd0bb3fbc58aa3000cf0a12161d9683e00d76ede28893b60600d5b2c83443a630b00d733a06b10493e800d563c121d02903800d5d890385320e6f00d3fd1714ee248cc00d53e816cd76d1a100d329cbaeaaa3bc600d3399fbd21d668200cf73a1f3cd601e800cb8c44c59a71e9f00c59e16cc056d63e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨493,81159,0xd1aab2ba5134fb5000000000000000000000000000000000000cf9ea4dccd07a1b000000000000000000000000000000000000c9ebe2d0b296c2100d908c48c5deef2b00d3b537c7a441d0a00d79ccae74097c2700d34c99972777ee100d72299a828e89d700d1b01499a5c346400d55f1c3afac31e300cfbb028481a1e5200d327461539fa5ed00cba79a114a6baff00cb606a7b38340cd00c30738edccfc21e000000000000000000000000000000000000d19e81118c6ed80000000000000000000000000000000000000cf8e4c0da8dc14f000000000000000000000000000000000000c9b0b556a30804800d576b2be407f02200d3ab7a18fef090b00d52562060d3a7b500d34489d8a26cfb400d39e7153ee99b3c00d1a3d13010dd32300d1f76f433ba147400cfaa4e3ecc2d54b00cfa97e1fc15272700cb86c4219317bf600c7ea42e3858bfc600c1a09e6cfaa295e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨418,85369,0xd34048b612e7fbf00d160792b1bc2c4a00d1dbaa7e7c65ee900cff7c5dd772611b00d139b48ae44927800cf2a7eed3234e8900cf5c02d5c4558d000cd08cda851dbaac00cbfda72d4daa37200c75aa7b0a4ab89100c51bd447e77f5e400bd68a09ed19c962⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨286,89154,0xcb654d5f35fedb400cb6fdd651a4f32e00cb76cd51e574d2300c7d9af2efed461a00c91249787b82e6700c9279f5fa5ca72a82c11e6da3ee5a92200c34a98805a5e4ae00c3b5e7bd30f79dc00d340eaac33957e300cdfe983a707dc0400d1c221ec174a53900cd59ceea655d61900d1135b1d5e8ee4a00cb7b873ee61a92e00cf129bba869084a00c935294d28e411300cb519c5f061f0c100c3f7945d775407f00c33c28c8267db7900bb0ccc7548f1d6c00cb662f5c7111df900cb70bf62556237200cb77af4f2087d6800c7db58c6c6edad200c9131e445f8f8c100c928742b89d718582c1239aebb85fe3500c34c4eedb6019a500c3b79e2a8c9aed300d19ab12cc6aab1500cdffaabec79d58800d121c263e87b64b00cd5a8b486d0114f00cf644d29d791f7800cb7c693c212d97200cd66de57cef986800c935fe190cf0b6f00c9c2ed65d62cb4b00c3f94acad2f757600c1a233aa0c8476700bb0f6f840add5ef⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨395,91913,0xc7bacdc7253314800c7c7188e0bfdaeb0000000000000000000c530bd150f73a5200c55cb472987d1de0000000000000000000bdef061d983b57300bfd036615b73f1200cfa6976607f3f7a00cb4c0e56765052000cf1f9d062dfc15100c9b40fca577083a00cd55b8767b9c55800c7cfa5b7dbc3fa400cb51a563e4dfca400c579fa01fc0b86500c7bffb1b212064100c143cdc2ce0677400bfc32f096c7a09200b76fa18a3b49c500000000000000000000c7bca878984f13c00c7c8f8795921a910000000000000000000c531f8264077a4100c55e00932539a210000000000000000000bde99e56af29be300bfd0fdb1b88689000cf0efcc7890b6e800cb4d7346d9b92eb00cd731ca0fa7a7c000c9b5de8476a411600cbbad92d8666e2700c7d18932a1120c900c9b8e981f678ba900c57b50f5e73c41200c72806e56fe532300c1445abddc54c9800bf2ca5c233a82e900b754eedadf7ea27⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨467,93061,0xc5168ccfd08edf4000000000000000000000000000000000000c19e92dfdb6b48a000000000000000000000000000000000000bbacba31616a7ff00cd0865db2da88d000c79d666e0f9c07500cb64238f702223200c70cdd4c4b49fee00c9a4572c3af5bfb00c51c7acc55346d200c7a066537f92cad00c1cda46e388bcb700c51881e64cd8aaf00bd67f11ac49a7a200bd1cc7d8970fd5000b3a91b4b93c730d000000000000000000000000000000000000c51dca622496652000000000000000000000000000000000000c1ab1821087adc7000000000000000000000000000000000000bbc12210dcae52900cf2a285c9a0d02a00c7a77aea64228c600cd919cd9d0c37f000c713647e8a927b000cbda030db0bd00d00c523bd25aa06bd400c9d5916448ecd9100c1da45f63bc65b000c73c52fc64c895400bd73da96c24d2c700bf41249d0ed9aa900b39c51e09083f9c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨956,93470,0xcb6eff334d4308600c509aed5bd0ab6400c9ec0288e670df800c3585fa33f3227800c92051591a6c4c300c16a85af32f84b000c7191725a66af9f00bf1e0eddc6f45a000c369b2b63a5e61f00b98ddf7463be91300bb6d5dfae921aeb00b10097cf3305f7f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨594,98991,0xbdd38895176095800bde2041b59e520000bdeb871a54d29cd00bb25919b0ea3cff00bb516d0c5c2747d00bb6a6a4ab9a04db00b3a35b8a75a80cc00b5a6eb32037c8d800b71395191d1ccc900c72c6c3b4902d3a00c19d515b4a148ab00c57be3089d8e59100bff80d159bf707a00c3a2c6100ed1ba200bdf2020ca12ea5800c17e1bc572c7eea00bb7a45c0d81877200bdc87744a72cddb00b73ad3855ea9ca900b5ec55efd5e035b00ad8377d0faf25c6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,100099,0xbb2779cdecd794600bb2fa4e383f6d1d0000000000000000000b78a4cf39dbd8d700b7bf1799a6951320000000000000000000b14f71c6bbcef2800b32c3668fa4fd5200c37e8911627518000bf023363482827800c1df4f922bac29000bd388f018629dcf00c107b1b61c4af1400bb3554937c8191100bdea5736df8db0a00b7e232fb3cbc23f00bb3cc73ebff130700b39c6c4df9945aa00b3504c148283c9400a9def56395f23ea⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨374,100250,0xb78145a4d7ede26000000000000000000000000000000000000b514dc73362c1a1000000000000000000000000000000000000af2033793c4123300bfe5c5c24d1443600bb4528a485db2fc00bf3072dee88fc6900b98a62fbed222b800bd50a4ea3dabafd00b7892c0a2c718bc00bb3bd7140bc1bb500b531d775fb98d3600b79a915ee61151400afd54dcf75d881e00afa5b266a55ccbc00a7136b3ab031cd4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,100488,0xbd39570db057e0f00b79f51fed6ee6d900bb8784ab52b934e00b5f5e371550478100b9ae286485382bf00b3ef7675aabd06200b78c15ea5f4a1ba00b17111f98a0d24200b3e7f96945ea0a800abe1d6a3361778500abede988b1c1ee800a31eefb3df1b847⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨301,101593,0xb11e1f99f85cdb300b126e3c20b3f83100b12ca5a7e32cf5f00ad5eb33f7246a3d00ad92e39612c0e3000adb0a01ff0898db82a5dffc6d17eeb3100a7e789182897a2d00a93e58942efb3df00b996519181253aa00b5094215678564a00b7f4dc68d6a181b00b33b82405d79e9c00b70d6eb52402f6500b13091d001d081a00b3dff60bf6d724900adc37ec4ccb1de000b11701d0c14339c00a96bfd0fa4ff6bf00a92c87b51c67680009fb81447406db2c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨280,102447,0xad6aed03204009600ad74e2fa68fb30e0000000000000000000a9d9d00e55c965600ab0c5f068a728690000000000000000000a395dcbd3421f1900a562ef0ce14e71700b700d9aa6d65d4000b14bc8d14f880dc00b53a8e603d98da300af889146e6eba2000b352515e654c7cf00ad7bd1d62b504f000b1335d78ba1375800ab214b41c256cfd00ad83e13c99cac3f00a5e507f5f0826de00a5a49eb606031c7009d24fc9fe0fbdec⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨337,102483,0xa9db8858fa055df000000000000000000000000000000000000a74fbf4dab11b93000000000000000000000000000000000000a16436aa1265a2300b3466ec6c657fec00ada2c24465755a400b19060633da932500abf104eff6f96c100afb15904b73f69f00a9e53512d6e939b00ad8e4a0c61f038900a77263be162fcf200a9fd11cda47dc7100a31afc05ae224b800a3106d5603287df00995a0437746a90d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102587,0xafa5dacdd17c9ae00ab0c47e41b4871d00af024a106fc872600a93dcdf13cc319100ad1669439bbdce100a7341f0fc39f0b400a9f837878a52d8c00a3c52dde787902c00a733d92ceea79fb009f2d13814770e51009f444a451702a67009558e6c2003f7d5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103208,0xa359f99c15e2a4900a36469d05af63ba00a36b611bce4e52b009fa19c87ed3b5c9009fdf6b75a7ad16800a1012e3e7adb53a00978e66c8a54499d009b11117ff84b776009b67fa95bc253ff00ad05aaa89faa79900a74b7583f09093800ab3cf7fc4381e5b00a58368217ff750e00a94f599f28e836500a36ffe0feeee96500a725d471b9aeddb00a10c290077cbbd300a34f5a99e2e8f63009b9f19f6fe68f2a0099d639695ec0df4008dac9e67bf1207a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103831,0x9f8f3100175d478009f9af866904d9bf00000000000000000009be97c9bda6c3c2009d19ba170a2106c000000000000000000093640ff415c5d0100971fa43ae99747600a92e5636aa3ac3200a37d8ffb8d52b6700a76c2dcd6a4a9c700a1bbb30a2911b4c00a57ff552b6f9d6d009fa30c9200df27800a35338f8fd90da7009d31f55476309a3009f9192f0e4a237c0097b6191f3bd03ef0093290906be38eba00871c7d0ff31e85a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104131,0x9bcc2398ce26af4000000000000000000000000000000000000992095caf92db430000000000000000000000000000000000008f6733c864c73c700a5594849f2ccfbd009fb333aa799c4a100a39e50befbbd032009df7e75eba73d9d00a1b1ecdcd5530f3009bd6c951795c90f009f7921fac23fcf70099474a27648e07a009ba56b5f2689f0f009350c29b453c33d008b072afe156e72500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105093,0xa182e9476a134f6009be5cca9324d5e1009fca3037ee08357009b1499951b76167009dd34371066b6bd0097f08eb51141a5a009b7e6020a3b537900952ffbee06637e300976725c871fc9f8008ba1755bc572ec90000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107615,0x93a325728aeae2d0093ba1ad9f24688a0093c71aa811a34fd008f3911a8f7e6c1f008fa0a3f8c6d9d44008fd3a176ef3cb4e008301ea1ee06b73900873b6406f6604a30087afc2f1dcd3897009d9c1672efc49d900990020fb8fec0f3009bd8b725f5f0e5e00971864685ecea540099c60480fb6f40f0093cff627cb9023b00974aae67316c161008ff3d80851110920091b71d1b086c7970087f48f24eaed8fa0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110975,0x8f72cad6da4d9be008f8672455d54e97000000000000000000089fb1a6094ff7c5008b5d48781c9830400000000000000000007d848b58b6099270083453897f868649009991ba9eae0e2320093ecd6c694f204a0097bd340a06f2d7e00930364b8bd9ed750095986e2b4e7f6fd008f93795b54c487100931d0f0106c7666008b983a87469cf9a008d987c09b28dc54008502149a7dfd35e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113635,0x8b45acc0d4532df00000000000000000000000000000000000085e3dabd7558bf90000000000000000000000000000000000007990a79ec9b0b9800956ca9a804989a1008fbac6767be08ae00938a3d374d8603f008dc5adb196c1d5a00915f4fb0115d875008b541417af20cd7008ddfc5abd1b8a2f008744aab1253c09600896bb312cc200eb007f84cb58a9127680000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115559,0x913b57ba6d0404c008b7c11e7ff81462008f4ebea26b6426700897d828c29d3fdf008d22e044ac42bc1008713dbd9cc59c2700897e6f77a3a78670081ca706851568e0008513c4ab3b370f30075def93c3ee9d460000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 376619079715941890733994359125564932208644195525440030477140654769

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
