import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,54,26⟩
def factors := Factors.ofNum 4297 5341 4484

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34f7c238a8bdf900d34f7c238a8bdf90000000000000000000d54f7c238a8bdf900d54f7c238a8bdf90000000000000000000d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨65,65538,0xd5ccfe6e6ee1fba000000000000000000000000000000000000d72c10daaa15d65000000000000000000000000000000000000d75ccd57fd2ffba00d90c2a9ae8da50900d5049b83c947b4b00d965ed105ebb01800d55bf9ce5ceb90900d9dd25ec99f397d00d5cd80244c181ec00db3d0f2368d939700d72db3b23fb3aa600db9cef26616e26a00d768ed5929498bc00dbb3f9a0351709200d196feae60f7679000000000000000000000000000000000000d72894bf4d8dabe000000000000000000000000000000000000d781ddc397c0b24000000000000000000000000000000000000d7bf79bd1b4991c00d57d7fc945725a000d54f85af132816600d5fd261fb084d8d00d5bfe599198ec0500d753394ec93ff7d00d728e950c7cf3fb00d7c235819a412a600d783ffea54888f600d92334c7be86b1a00d7cf4938a29aa7000d91f365a570fd3800d1c2dbe5ff83436⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨176,65538,0xd7a306dbf98e27300d75a175e4bac92000d7c750a9d2ccbbb00d7750151063ff0500d7db1a6051f8b2100d779dc02d20ca7c00d7caeb92d67064c00d7531d8a0f5b01b00d761cf839de9b0d00d567a2705ea9d2100d3304d373885c4300cf28bc37ea8e8d2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,69235,0xd5e24bb908003cc00d5e8fb347e2079100d5ed5f41f588af300d51de906b7b03d900d535e30362482c300d5438c5abdd912300cf2944ff807e37c00d161c06b2502e2900d1d1143c94ae3b000db836cf14bcccd100d752b01340f496c00db6492373c8221b00d732ced8ca92bc400db30667bce4e5d500d5f05d113199e1c00d9cae08be789bb600d54c37a44d1f94600d9029269dbaa8bb00d30a9b2e670baca00d31f7d8eadefe4e00c926935ede9ea2200d5dfc7aad08e95c00d5e6772646aed2000d5eadb33be1708300d51c06b434a52e900d53400b0df3d1d300d541aa083ace03400cf20c5d4aa2d64600d15d80d5b9da78e00d1ccd4a72985d1500d919b0089123d0e00d751183d37f06bd00d9040dc71c9937700d7315679904f55c00d7bd4f0e34da43a00d5edd902fa283ab00d7510b80b4285dd00d54a5551ca1485500d57c94cd298301600d3087b63b17777e00cf8734ca117890300c91618f3aa41239⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨581,76631,0xd3ce6cb39a9a50300d3d546bf8b309830000000000000000000d1db08ca989f78400d300f99ae10eaa60000000000000000000cba635b9037e9f800cdc1a6301e58e1d00d9edbb5a4172c0b00d5a05994130fa5500d99842d15a2d16200d55101703b4bd8e00d9340a31883fa0400d3da00199012a7200d794388c7cb482f00d30dc2f9deabc8f00d57d6b45863f02200cf40f8a8c2643fd00cd8c4a137d71fbd00c555590d6247a4f0000000000000000000d3c8e5a5604d09c00d3cfb83eeaed57c0000000000000000000d1d3669353afb4b00d1fa2a537a68c270000000000000000000cb8854d584fb8bd00cdb166bfd7a9a1a00d7697830fb4caa500d59c2d26374b3e900d72c148054d3e8300d54d74943b2f0ce00d5c636bde450b0400d3d46c861ed0e8a00d52b64d00faec3800d309d243f37bdcf00d31b78448bf523700cf38726e278fee300cb1c4f624a4aee800c51a506f1e4c7c4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,81935,0xd174d70d378169d000000000000000000000000000000000000cf5ccdf534319b2000000000000000000000000000000000000c95a46676722a9b00d7e07b0cef6941e00d38b39c5fd40eaa00d77242f492e191900d328d4edd57b20500d700790fc3ff41100d179d7faa6c10ef00d52eb9d08be53cf00cf76db87c53047700d1e82489c73612a00cb479b67559e9e800c9d2023c4a73e6300c146234d2645fde000000000000000000000000000000000000d16caaca6bbb338000000000000000000000000000000000000cf52340eff720e9000000000000000000000000000000000000c93648acbc5eb5100d56163c56d141db00d3847801b5dc60500d51195cb5173a2a00d3235044d45f6e500d37c56184e11fce00d1719f17923d9da00d1c38023ed91b2c00cf6c020aa49372500cf6e2d1130a43c500cb337715befe57a00c752f06343ecbd300c10c62e28f1ed12⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨467,86201,0xd320f19cf3b115900d1334cbd4e8ead900d1a7fc23db469a300cfb1a5c7efcf55600d112be673973f9100cdf733dd6a3570600cf28b76f332879700cbadbc96a1bc3f900cb9b7823bf6310300c5e50ecc47df5da00c36bcc8f1ce323700bb9c3ff48eb1d30⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨324,90112,0xcb1d48d301306cb00cb263009af9b17800cb2c08f5cb82f5200c762b874aa33bf500c79f7ceb5d423ab00c7c21cc7b86653c6abf5ff83c1a2a69500c1b9981a89c34ac00c327dfa5559dd2100d30cf6ff2eb69e700cdaa11de3bc268900d1746d4094d761e00cd1c536f06da96c00cfbebc781e2b57e00cb3004cda366b0c00cdaf47958b964e200c7d81577e62699c00c9eb0877983c8aa00c355d23283f39cd00c171302e671199f00b9203f77f01a58d00cb1dfb5b19fc41200cb26e291c866ebf00cb2cbb7de44ec9900c763fd1083f90c300c7a0c187370787b00c7c36163922ba0b6abf67295cd298cb900c1bbec57bf144d000c32909c3f04653100d15fe47da3be25900cdaaf0fc062396900cfea52b16e9aca100cd1ceaec84fd86c00cf27ac4d34e1d5900cb30b755bc3285300cd2090aa8e9bc8600c7d95a13bfebe6c00c9515990a97005200c356fc511e9c1df00bff4c2a2388228a00b92344455fc97fa⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨441,93095,0xc74dccebda3e12100c757cb4b5f32a980000000000000000000c3ab77c3e42284000c3f07140c4a44c90000000000000000000bd1ebe79b395d0700bf268ccaba1afed00cf51ac7828aa81900cb07ec40d014d4000cdc48e9dbe02a0200c9546f290296be800cd068747915ce7400c75ec077bc478bc00c9f400f0d7a663200c50f381789c2e1300c735951ee7a99c500bfa4e11a10b824000bded6f956f63ca400b56edd15734b21a0000000000000000000c74f48189c303aa00c7594a99088841f0000000000000000000c3ad92eb88f978800c3f2a66e9120b960000000000000000000bd1fe720ab3e2f000bf27d19173ea9be00cdbacdf1f75f0f600cb0905b737863a800cd2aa414e5008a700c955dc5ae0b6e3a00cb5c217432e7aed00c7604295755d0b600c94e5a1893b059900c5105af038456da00c5a43906d9356eb00bfa65e13883f9f000bd50c32ca73317d00b569dc3f3197b48⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨449,94448,0xc38c5c4a5a2d135000000000000000000000000000000000000c11407584dea376000000000000000000000000000000000000b9deeec166a5be700cb907f78b5db10700c737271a572a5bf00cb08fde19b0d20200c58c9ad6d9d198000c930b0986e0711e00c39596e2f26fdbf00c722a75b4084ec700c137a98195ff8f700c36fb697a49236200bbb51053d9d21a800bb2bf9c94f0ef7f00b19d8af75cd63da000000000000000000000000000000000000c395cc71f6d525c000000000000000000000000000000000000c11c1a1a569aec2000000000000000000000000000000000000b9fdb88767846b400cdcd5d58263e63400c73dde77a33e3d700cd3143b72c8596c00c5953a62085a44100cb5efeef187fd5100c39f0ea7b63434800c94ed39a76cb1fe00c13fd352058f2d700c5a798efa06d0e900bbc5584279db56800bd5990b78f3ad6500b19cb169d7129ca⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1013,94978,0xcb0c1847f4e0f2e00c3777f479c4aba300c960bc16ff2664900c1dc8a917aaa0ae00c792546ad29712100bfe45ef302695e400c579445f7d4242100bd684136b33343600c1c5f439eb2d92900b7b19cf8c407db800b96d01641b1eeec00adc3f84286c7406⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨578,101166,0xbd28b226762e1e600bd32972848b24d400bd3916c3947f36e00b957aecaaeb7f1d00b98fbf56b6aad9e00b9afb13964d3a486ab1a602b9ba961ea00b3b48d96b23de9600b520af1a059fdd500c5a0b4a23f15f9600c11af443156f22900c500fbbbe774b4100bf4f9b2a335870b00c311a38b8cafb9700bd3d842b0471b1600bfdb54f0e759a0700b9c3f69df82d8d300bd037b276a1a5da00b54bc620b36077000b3d79d5ed50603e00ab466ec22b39ed2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,102296,0xb95ddc5300962c800b9687f127a9b9650000000000000000000b5ae1c61012574700b5ef103a9f0b2080000000000000000000af3e49e28b2633a00b125d80699554bf00c1eee1e0a2f40f200bd49dab6a49cde900c12e68d81ce2db300bb844e86f9fc52700bf41649b6319f1400b96fe87bbb2345400bd1cdbdcef6be6700b70d2ad55b9e38600b954920f6ec2d7e00b19e6e15b519fdd00b129636c2d63c3300a7801f4079ed671⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨355,102436,0xb5ab00732ce61ba000000000000000000000000000000000000b31d71fcc4a1ed7000000000000000000000000000000000000ad011d610736cc100bf24b2231869d0000b983272860b2fc800bd65f8fec92545900b7c8e48576ae03100bb7ebd984f6631000b5b4bd1e0e253e200b95763eb24a874e00b33fb3befa4eb8900b5a0d4e46467b4f00adb717debf22e1b00ad58c3e4866e02c00a399fb933a87b0e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨438,102590,0xbb5fc8e94c987b700b5cd12b4df6409d00b9ad5358ffe8d7100b50f63e005690a400b7c8c1223bcfcd400b3014196a30443700b592974e64ba03900af67595d323287100b1ce0d5d80d079300a999ccbc969bd4d00a9702221af79934009f815187b5e81ad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,103662,0xaf13c17364d4ca100af1cdbe4254f74b00af22d6753381bb800ab396a6fd9c0dbc00ab6c3adecacdbab00ab892ee5ecaddca6aa35d88d0d64af4300a5825339fec584700a700973c036796400b7a962d51312c5100b312ad0513b3ae400b7002782dc0b4b300b13e4c4d494362100b50abee28ec9a3e00af26e938fcbc39d00b1c5d24c03d466d00ab9b8e4e242f6b900ade5dea55f0ddaa00a72768cb30c7c1300a59f2b9c02dfc31009d0f2213a72ed16⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,104534,0xab4671158a79a6300ab504a96e2f0c2b0000000000000000000a789d8d9378feac00a7c4dee26afb0640000000000000000000a11be749c95d18400a306e2758f2cac300b3f5f6c3d5363e600af409f28f2c202300b32c49a08bfa2c100ad719323edf6b4900b1389a019a1916f00ab572780b62c9ff00af0f7aff388066700a7ec2fe97b85d7400ab3debb835dfa7800a372dcaf046926500a3113a32acce9ad009955c9f46dbd430⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨318,104582,0xa78fc7b2f6ed615000000000000000000000000000000000000a5065f3a6eba5230000000000000000000000000000000000009dd37a95e3555bc00b1295a393cd3d5100ab7951f6a801be100af644894e31599d00a9b4494c444855f00ad755025cc1950700a798d5f854ada5d00ab48504d635a71700a52593fd1f2bff900a786eb907a23536009f8cf1c00442400009f47f6aafe2502b0095785c5bb24bc3e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104676,0xad65caac550ffeb00a7c2623ba75872800abac0d3def0963600a703e6f239e05b400a9be9d70810ad6400a3e3738fa3bd48000a7825dff374630b00a14bf75319ccdf000a3b45c9f24e98d2009b7836f6ad3c549009b614308aaeae5a00914c0e11b52579d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105365,0xa106df1aee9a2d100a10f0f7d12d82d100a11486826a54c96009d2d5003c2e8c08009d5a96bddd21e75009d742f3818f460f00954c897fe9611f700977f074036f1ea10097eba0f5e7ac16500a9aaf09d25d7d9600a50bff83061794300a7fa0bf3840389b00a331ad578c4680900a703d5e7c4976c900a11824fc2077e1800a3b4cfee9e60313009d844521f519891009fd2a245bac7d080099184108998535400976db4995142769008de31f350097cec⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105657,0x9d2da6f182a50c1009d36b39e1acd5c3000000000000000000099681a33c53062300999def3b32c416800000000000000000009189e9b66e865150093c9174905ec55e00a5e39213587cf1900a12eb5a38cb423c00a51dcf26dd63c3a009f58c038499128300a326401a9898774009d3ce9b5b5557a7009ff951daa14cb570099c136e2a812efa009d237a3d3eb6dc4009546558831570710093397aed48f18a20085879da09e536f8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105456,0x9956c9ed613fd4200000000000000000000000000000000000095ae10002cb932e0000000000000000000000000000000000008daab22e6f4365e00a30a5949f601834009d4d5660ea3703300a13b9bdaaa601cf009b7ce91b9fdb549009f462d53f82e11200995ee4f1941908c009d18e7a6782d94d0095e695b1629b81800993d3d3e853be86009113ab67a05305e008b1b074fda85c5e007ddb9b7c4356bae⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105715,0x9f24bd507d2efed00996df71fa1aabbc009d58f91cb22d73400979ef40bdd5edc6009b5f1b54b55d006009574ae7857f8b040099219e77f5b39da0091d3130d707a71800951d234f09896050089f407aa78ce1870081b9012632a345700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107513,0x9144c31495e0129009155fe405fbd24100915fbfdeedf4ddc008d09912b7ad3b26008d5922ea0db71a1008d804f5245a7eb8008134edcee6d0d49008579c610364ef7f00870294bfcea149d009b37dc81090c1600095831a331fcae18009966d69cbebfa100093a9d99c0f9228b00975c286cf48a97c00916665b2aedebef0095053b440d13cfb008d990ec92e52768008f8c37eaba014fc00872bc8a8844b9970000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110086,0x8d2eb9dce667a93008d3dbe201d0ea21000000000000000000087deef20915127a00893b1ba2ea05d5b00000000000000000007bd1659138bdbcb0081858c655e5a2c10097360f3fbefb22300917cfeb19684f7300955b8afbfe58e71008f96faad34871f7009346386dca78723008d47b38e65fbf22008fde1c1365eeea0008969b76a5cc925f008b8b8cbff2f4c8400833520b1aafc2f00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111939,0x891ba3ec248b81e00000000000000000000000000000000000083ed7cae328b7e700000000000000000000000000000000000077dfe70fe2995970093247902ddbf009008d64cceaa64bd4d0091425c613a3f08e008b766c23cbfcd18008f293ef3d3fbc1d008926fda858e63a7008bafc2ecce619fd00853a2f977416e1c008774f238b45c1b1007dd1b239d8d0bcf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113195,0x8f0b0155e20bf5d00894426e352eb8ab008d22acdb566f72900874f70e8b2825fc008b073197e31bbc70085013388c259ddd00877192131f36541007fe6ebd59515af7008325a1a92ac952700751edb33ffc08560000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 14462840473244737510627357807187249593895055067535192134783036589

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
