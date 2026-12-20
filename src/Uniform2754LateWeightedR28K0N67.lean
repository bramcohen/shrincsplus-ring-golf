import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,67,28⟩
def factors := Factors.ofNum 4263 5128 4421

private def p28 : Recipe := ⟨0,65537,0xcf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨37,65538,0xd713e1c6bb86cf300d714982526fa9e900d7150feb751840400d7532d908780c1600d758df17b3e8ea300d75c1d9279c908f00d72fa16d6e38fb000d75d8f0538004fa00d7767c779bddd6300d94ec1c0555b34500d54480b40ba179200d9b942c84fca64900d5ab5e7cc42712400db2086abd02406800d71561857b043c300db740418dfe772500d75e2c90926468d00dbcc2669cb0723000d785bdf73e6a82a00dbbb8bb933ad78b00d1b6be8bcd2dcbd00d7107ea6a263f9b00d71135050dd7c9100d711accb5bf56ab00d74ebc8fb77905f00d7546e16e3e12eb00d757ac91a9c14d700d729e9b42e524b700d757d74bf819a0100d770c4be5bf726a00d5c97d90a81f02300d540ae6175abdbb00d72d94801b8b3b400d5a6430f51b36e200d78a61eab275d8900d711fe6561e166c00d7fc1d83b0bb13800d759bb8fc25cad600d93838ac1655e1800d780063dfe83d3100d918f9618306ef400d17da0ebb37a8f6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨59,65538,0xd75367549fdc12800d755110706992ed0000000000000000000d7216338e499f5100d729229599976950000000000000000000d3a5afc1a72e23f00d5172f92d94cb3200db61678423f415900d743643ec0c0a5800db7a18241437dc700d757778ec2b781800db83bcc564a40ef00d75633d0bfd4f6c00db6f93fcb0aad6c00d72e1a824a869a100db19336154f961300d54632252c1b2c800d71ea702e94691b00cf789975fa38a350000000000000000000d7492b605f5a26800d74ad00f6ead04a0000000000000000000d715d50c8c9031c00d71d7d9f64f30890000000000000000000d3720accad2e30900d3f8f756abe921100d7e8f9d5f21924200d73b428170b9a8e00d905f6ded77136f00d74e500ef38f8af00d90d19b1a2522f500d74bef6ed2ee75300d7ff83e530a9e5a00d72267162042d0a00d786c6a7107e00400d52af447417a23200d37dcd2caf0f78c00cd7fb65b9ff428b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,69870,0xd5d08a2755b1172000000000000000000000000000000000000d535c451803044c000000000000000000000000000000000000d19a19a9af1fefd00db6bf33b7bd3b2b00d73dee0f36c981200db4e39ab8cd737f00d71f894b481ef4300db1e0f914da092100d5d38b27b3eda0e00d9b59a5ea98965500d53fe8b9432b61000d902b0c3fbd7ee800d3077a4ad46c63000d3bb0aba6fe221800cb755be0f2e1eef000000000000000000000000000000000000d5af8f7ec2c1fa1000000000000000000000000000000000000d514da6009265e2000000000000000000000000000000000000d12b3870a3997b900d7fc4b6b946e8a700d72e5ca8c8c3f2100d7d42c0fd05a27e00d70f5e215062a3a00d791caf0b5d811600d5b27adcc5dad5b00d73470d9f2087a300d51eab5a9b5176100d56c8e796768e7900d19a36e272afd4400d128d9623015e4e00c995ab403d3a270⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,77185,0xd74d1e67145d05300d56cbd288440fd300d7169fd1695b85500d5248bb8f3748b000d5abbafe5a022a600d39580da662b53800d521a4c1047e39c00d1c0a6dbd5a1e2f00d323f4c8d959d4400cde2ad08a1aa42400cd4cfd7c447f2d200c5b59e571e05f9e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨386,82583,0xd12f7928a15904500d136a5da0ca425000d13b5c23a36e4f400cdf929ce7692f7400cf1c4d7fa6f226f00cf2e6080cbb7ecb00c778e97ae7dde5300c9cfbfd2d5b01e400cb3295209b59a9900d7a1b0b0278d63700d35670df7f7791600d73e99e32c546b300d1fc74a1fb3c60b00d5b309f8149166800d13e91f98b0cbc700d3f77046f6b1feb00cf39d8a25cab88700d190422c6a6286a00cb604deb2175e5b00cb16cdfe44f37b800c1bca94ee78978a00d12d4bf8c38bfe400d13478aa2ed71ef00d1392ef3c5a149300cdf448d7fb16fce00cf19dd04693429d00cf2bf0058df9ef800c76a689ffe7c20900c9c87f6560ff3c000cb2ef4e9e10138600d52721ab3d3838500d3544ccfec0f6e100d3c46aecfdb342e00d1f93bef0a5e9dd00d33613cb9cd940800d13c64c9ad3fb6500d169416262f5b6f00cf3768271eed8b400cf221610ed3194e00cb5cadb4671d74800c77ccb03dc8d1c300c1ab7b2dd870c0d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨443,86257,0xcdbc8175e17b95100cdc642b1c0dc2d40000000000000000000cb700aece64303500cb9973de5013f6c0000000000000000000c544ee1c077aad100c740d8421a823ff00d5526f48ed0c68000d110d3b67a6a9ac00d3ee4ff09e7345900cf833c0f1f8ea0800d3424be7d81485400cdcd06cd8674a6200d16757e306aca8300cbb4e4747b53fda00cf1b07427dd92ad00c7c0d8ab0e509a700c745080a501010100bf16fc1e53044650000000000000000000cdb53e3658ce34100cdbef28faedf8c10000000000000000000cb67944173b0b2900cb90cb223b5d1010000000000000000000c52998a078a17c200c7320f9c7c557f800d1dfb6f1084a40a00d10d3476cd35aeb00d16017fa940a50d00cf7dcf2b81b018700cfccb289969047900cdc5ade42f2931d00cf02441189fde4100cbac1bf36cc505500cb99750573cb1d100c7b1610b6c6b50800c3c5904504b900500bdd1f2452c7d74e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,88371,0xcb3ad4805d4166a000000000000000000000000000000000000c908a4586eca98f000000000000000000000000000000000000c31dc28de41144700d1f5a49100dfd7f00cd90a7b92fb82ef00d165cabf401b9cc00cd1570497bf32d400cfc63cf6522bf4d00cb4044e80cd011300cdeac44d52aea3600c920de6cd9018ba00cb6e8009565dd0600c3ef150c3fa22a300c39612871985eb500bb2fe7bf6dc14e3000000000000000000000000000000000000cb31a3be0e673fc000000000000000000000000000000000000c7fba2ca84b8ca7000000000000000000000000000000000000c1f7ca7b519165100cf641cce553bf3c00cd87a3fd0885de100cdfe984dbde6e8200cd0ea2d796a416700cd453447c3b821000cb3702f12e30c2e00cb615c60b7d057d00c915c263f2b670600c909b1bcc0dcea000c3c9619c14fe95700c11ca354290d7c400b9e32c21e2eb816⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨423,90060,0xcbf3eda3ac8154800cb0d0d025dad95f00cb5f73850c9730f00c96ae189afa4e1900c9b33e53612d51400c79047bb5b8209000c7c4226c14085e500c5485881c40963f00c536e7af7614d8a00bf99d85daf8d08700bd535048b19fef800b5a9b27a833fc42⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,92082,0xc3c51108ca31ee400c3d33b1adf701bf00c3dc889abd59fc900c12175b08bae7a900c14fe3cd54a393700c16a5858c6b9ae784b957d6c9518fce500bb8af0b52a6e6f900bd04e7c663ad9d300cbbea0cfd58384600c75eaaba093b72100cb2f0caf8411f4300c5cab835143664d00c96520399b37aad00c3e2df1aa620f0000c7571506eb8497400c17b21f5f725d8500c398554a2da117500bd2bba6f930d14400bb7915862006bdd00b33f73c59cb60b800c3ceb9661d4c15700c3dce378328a43300c3e630f8107423d00c12a339f2243b2b00c158a1bbeb38cb900c17316475d4ee6984b98b91843a63e0c00bb9c4f78c0b706300bd0d97282ed1e8900cdd058e1145403f00c764fb019a099a700cd3b12885aa74a700c5d3155a0d1286800cb734b48e44818300c3ec8777f93b17400c964b17479cc91e00c183dfe48dbb10700c5a8886c670083900bd3469d15e315f800bd880b48ba3c02400b359c070aaa68a3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93650,0xc11229425a44a8100c11a19fc0a2ebfa0000000000000000000bd71657323045f500bda79325e37e7c50000000000000000000b727911a4aa9efb00b9170de802556e200c913b9f78e02aef00c3adfb65372e8cf00c7704c5274f965100c314ce70b9abe7e00c5ac85e68691e1300c11fa13af1f71c200c39efd3f7da42aa00bdcba7f8661e2d800c10e3996e27a31c00b983da09bf0b9f000b90ab1bc8a9b55100afa0f86172644a60000000000000000000c11ef284359a92d00c126ffd4127d62e0000000000000000000bd89ce3f6e6f8b800bdc0af5cb324dbe0000000000000000000b7674d9d19950d600b936ea192d5da3d00cb1eaa50483cfa200c3be4bdc70b2ece00c97ee8d99a6d69d00c31fd46c50bcd0a00c7bd861673d89ab00c12c9a8ccd3c0f200c5af73fb8a7835f00bde53609119e7f400c318f20fc6e65ad00b9a5595b8a0e38d00bb154659ad7b0eb00b1083875f84d72c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨706,94045,0xbd54c7b83f05b4d000000000000000000000000000000000000b9f527d1437013e000000000000000000000000000000000000b500e606914d36300c54cf3614c0b5c700c1032731a71cdba00c3bbbc88e89f77600bf4d615935a0dfa00c302d4620b7df3000bd5c40f73823cea00bffb2fa86a8ca6b00bb176c33a7f26de00bd523d85dc7b26000b5b0ddf0419418900b54fae560f9047600abd7f0f10540ebd000000000000000000000000000000000000bd6f7925f83127f000000000000000000000000000000000000bb155475e15d942000000000000000000000000000000000000b545bd3c72acffd00c75a28e92037aff00c11352fb1ce570500c5cd573bb71a0ad00bf63b6c100cc9c000c50d191f0f42aa400bd773151e287bdf00c307a762388365900bb330c1b9945ea500bf5fa8c6b40268b00b5fbb4b9a4016d000b75cff98a99e58c00ad440c872a69c9a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨788,94025,0xc3a1dc165b9b20900bd5632d76c2a41300c3167489cd1febe00bbbb9952d98a4b000c14446d70d2325d00b9d4dc8d5d6e98400bf3a4a0aea8b0bc00b777df6ca31fafc00bb9233406ac618600b316783b5ea654100b3887f3290383fd00a9640050f17388f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨477,98899,0xb7344ef98e98c8300b73da922261c75800b743cd8c5ab158800b38c1d64bea290200b3c5b01fb7cdaf900b3e67e0d276e7d084ad24745c274aca000af2391ff72c9ec700af7d4982c7be3ef00bf88d720762b92100bb0cf9257cd077800bdf1cc33ed064e800b94914d66507d4f00bd13f12e40139e900b747fcd2f00800300b9fd92095f96cec00b3fb4f1335105c900b738a1691f8406300afb431d1e9e12da00af5b8f0879e5b1600a70a5c602c6963c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,99758,0xb38cb4fe5f0114a00b3976784ce455780000000000000000000b10dcaec7bb249b00b130dfb423c47f40000000000000000000a9d27bae4dfe1fc00ab9edee8d27921a00bbf9a00e2d3ec4100b75500d511ae01b00bb3e2e432d7f3f100b59f078011ad76700b960b4516869a1900b39ed95a7be10dc00b74ba07164bc45a00b14830a94d1f03200b3b3d106573a0b100ad1d87a6ef8fd3800abd293bb244a26100a35148a5b52d1cb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨372,99872,0xb1063b435876656000000000000000000000000000000000000ad7d91e3aaad653000000000000000000000000000000000000a7925be1969f2b500b94662bc9a5409800b3b4a09b0c0837200b79aed4c479539400b30a256e5d1b79f00b5c9493a7922e3800b10b7b33b03cc9e00b3b083b8dd066bc00ada47b4a223490f00b11bedd3595c06900a945a0a3c1402ac00a92924a82c720ba009f84b6a523efa3a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,100198,0xb5ab4addb37684c00b11ae3450937ed400b50bd22ee0c194d00af571b42f2891d900b3278e12a52c1b600ad5499298c7e55400b111926be61bbd500a9ff0dba7f24ab400ad5323ed94df6ab00a5515fe5ce6340b00a55d7ab25e7fe75009b99032c2940415⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,101409,0xa98cc56c88fccf400a998d2d8a425a0600a9a0bd436bd1c4c00a5e958b01ee6c1400a718ce698d1798700a72d64f99c6f077849f53056c81b5f4d00a1572c00461080800a1bf9bcb9df34d100b3183d56c33d44800ad6d5e9cd78cc2f00b15a2a36eafe12100abb39f92090978c00af758d5e63082f900a9a621d9075d83c00ad4e0a2e830b39f00a73a757c337883d00a986e76d403376100a1ff8652f22c9be00a1ab2e04ff0fc1d00993a8094815d848⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,102339,0xa5fab0226b8003700a7043b08807455e0000000000000000000a34c9b1bc82dea100a378532f5b23d1400000000000000000009d1fb0d0ebf6e86009df61d07642809300af657f814aab33700a9ccf93c2d95eee00adb662cab0831b500a9112305e9601ab00abd87fb8328465f00a70905f76ad0b8500a9ae905bcf941c300a3956446f986a0600a711133d194bd6e009f5651a54f37b64009f2c4da326433950095a47210ac02b86⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨337,102420,0xa34df450da5e2800000000000000000000000000000000000009fd9bc03bdd09ba00000000000000000000000000000000000099fbc086bba275600abc9c6736437a1000a7250a87654c16c00ab18f9529fda78000a55c2e759b6242400a93098424b9b39200a354ae70e350a5e00a718a16be776a1300a105058833ff66d00a3683c50edcc799009b91f4cba8bb6d8009b881cc13f8ca190091f3bf3404efd20⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102551,0xa929c2f395e797d00a379ee740749e9900a76cd52663436db00a1c00d503f1054b00a589c3865e48fb6009fb3436f41ef17300a3655bc449c6526009d415426ba68e73009fb6524f14e6f450097aeebd0d9d7e1c0097d5bccb1be2731008df6537061a3245⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103185,0x9beb80a979d84b2009bfa3f83d332fd2009d020b54bcbf89e009929ecb657e89f5009955c007c7fba3200996e868af3463c10091208f3f75b99da0093888f283c3362100950279cbe421b2a00a5737702ad46503009fd58804f2ca55a00a3c22dde9e921ff009f1294d6f84b58300a1dcdba9a7b701b009d054d75c5d37e0009fa2c1dd795945400997e1880e126983009be0502bd39db15009529ec63d3f1096009357ed4b366650d00873e828b4d0b798⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103818,0x991cbe6655907be0099251825e8209e00000000000000000000955e9322fc779fe00959328ee571c77b00000000000000000008d032ce742520b0008f9e5e0f8a313ec00a1af3196e442265009d0f7f71a51c9ff00a103c9d1782bd17009b3be3e5b9c1cc8009f122dcce61742f00992ad22d24939a1009be56300e20ac3e0095b59c133f7561b00992062f3a388ce400913b03095f9ee62008bba478a1138640007facdcb01639794⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104131,0x954957c2afd0d13000000000000000000000000000000000000919e536fa1503a40000000000000000000000000000000000008905ba0b42839a7009dee8c30e26378c009936f88e2211a6f009d28c2cc5e58eb00097682f9d1577325009b37063d2ce12d8009550eabce03b76a00990eab66ffa79730091d57b63e75cf9100952f3320bc7e689008be54bf38ef6a7d00838dd912eccdd5b00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105116,0x9b161a43690e4fd00955c5df842af00c0099494d18956df0a00938cb734e4371e700974fed8a3cb28880091645b3e5ea3dcc0095131dcf45151d9008db52074e1b544b009102e02d51fd36c0085302c925568cad0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107663,0x8d2d8f4f5dbb071008d3e0940917e5d1008d475d76fb731080087c36e69a7a34a100892c2ee4d4dc3f9008950d84dfee2cd6007b77d9a87d8953e007fcb9bbe083650500813a9886778939900972911b44109eb8009170631528194a5009554a85229079ff008f9332ba573fbfd009347325a5683b3d008d4db8be8e6719c008fdce8460711b4b008968018e18f7f29008b3d9df19c5761300816cb95c27130470000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111043,0x890b4ec334e0d810089196ea725846680000000000000000000836ed1460b349500083f8951bc8ecd310000000000000000000771b1b382691756007bd9ef0cea1d967009322478be56a562008d633abdbb6088800914187a12e2adb5008b75ca73383d8a9008f26f0a0345529b008922cb8a66b3800008b9bee273dc779e008526b4a2f84fd930087282160b76c702007d781791294817d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113710,0x83d68bba9ff67660000000000000000000000000000000000007f5ee787f99c3b30000000000000000000000000000000000007323ee2e95c2da9008f0809d7ebd9c1b00893fcbc7eae9741008d1d4d40dcb987f0087478bb4c85b7d50089fc70a3e9c8b0f0083eb4736153ac6e00875b6f15a4a4ea9007fd613434fcdc9d0083082d82326120900791b49da0a9e4bf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115630,0x89c999c23418abe008513149e444a12f0087e585f521b057a00831409c391f2a4a0085a5e9a8bc1ae28007f8f71cc179b3cc008315983863a9c93007b4cf3a69c9a4ca007d91273051d5b7b006f5cfeffb412c440000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 35885485885013839709232415561028172981157622022221542760470986914

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
