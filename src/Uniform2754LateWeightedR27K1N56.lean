import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,56,27⟩
def factors := Factors.ofNum 4291 5303 4473

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34d1917bca7bb900d34d1917bca7bb900d34d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d54d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨62,65538,0xd5cd74a7b76b33200d5ce330b2bd74cc0000000000000000000d72a5498a9a9fd400d72ce8a4aea0b660000000000000000000d74a464374e0a0400d75e1618f1a6e3400d90cda188e66b6300d50545829559bcc00d966d7fd3cf28fd00d55cdd97f59204b00d9de63fe8739fd900d5ceb4c1090d6fe00db3ded286fe951500d72e8b7c443e8a700db9e3ff04e745a800d76a361a1dc073600dbb660f63472c0500d1a9eb9752802e50000000000000000000d7269d73ecf4b6200d72718b2de7a1050000000000000000000d77caaeed38d1aa00d780017b233a47f0000000000000000000d7a4077cb01cd8500d7bdade0a5d7c7c00d57bc0d58c5dae500d54dd210f7681ff00d5fad29380fea2600d5bda142e380fe300d751b0119ccb8b600d7276caa50c4f3d00d7c03b14348be1800d7821fbf1ffece400d922103801edb1900d7cd60902a6020500d91eddc5ba62e5f00d1d537a7db08127⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨80,65538,0xd72c2ad08a42915000000000000000000000000000000000000d70b2170ac0491b000000000000000000000000000000000000d3f982b4f75c1cf00db2b3795977489100d713010c170265400db44edd899a883900d728aafb0fe19d100db52eac76d4339200d72d1ce9f0960ff00db47438646b803900d70f633de48a98400d9fcd8ee335887d00d5270fcf8b86e5300d5f04e0f290600f00cf12d2e6ab79134000000000000000000000000000000000000d77f3c536fa214a000000000000000000000000000000000000d754a5bcf79f3e7000000000000000000000000000000000000d53f1674c189d9700d7abbef13a8806500d75f60a4fb08cc300d7d12430af6438900d77af83649c88cb00d7e5efeece13c2500d78075c4320ccde00d7d663ee326459500d75a28ae197d43a00d76d1a332899cd100d575dc68703e26100d35276e4ec0f22000cf52cbc4c5ba213⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨197,69130,0xd7bde71dd89628800d75b68dbd3f9d2e00d79d121cc372daa00d73bf03173ed73a00d763ea606bb11a000d70171051e9e0c300d710d254044c1ba00d55d411152af12500d53b5795d6df21600d30bd53f327172e00cf94744d1077bcf00cb03cdc8e13585f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨328,76436,0xd3dd6dcecb1456000d3e689ed384195400d3ec859879232b500d1d80c7fe0a545100d304b7bfa82778200d312c9a7098aab000cb6dd0192dd3c0c00cde86c2acccc92300cf471ef0f7bc18700db018346cbd0e3000d5b2ace6604f21800d9aab74328d2fdb00d5607e88ecf4daf00d94251eeb5d77fa00d3f0991c84d2bc200d7a672d522918d400d31bb74a9fd311900d58f79bc955bb8600cf79dcbb17b01c800cf23ba755d8761500c58b12a94be0f5200d3dac1d33aa0f8700d3e3ddf1a7ce37a00d3e9d99ce8afcdb00d1d498f5b4c6e9e00d302fdfa92384a900d3110fe1f39b7d700cb61090a285bf9300cde208a34a10ae700cf43ed2d365e26900d77650cbd0b9ba000d5b08774d200d3700d7375ee3631318800d55eb92365c742200d5d7e68500d30ae00d3eded20f45f5e800d536cff514383ae00d319fd8589e3e4000d3275b60f8bac9d00cf76aaf756522aa00cb942c838175c9a00c579053af7ffbc5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨460,81629,0xd189b9670c7a6de00d190fb6d20b7af80000000000000000000cf694ca683c016300cf8cb1a56181bba0000000000000000000c92215554ecacd100cb3cc494445465b00d7f9e06e88418f700d3a09cb265d780c00d787a28119cd8d300d33aac76a21136800d711d7878881d0700d19600d057a5b7300d54a51d60d888ca00cfa40f1a5499b6900d31b09886f3630700cbc8594f5da97e000cb187a05087183600c1de3077d4c71870000000000000000000d184b5e01ae74a800d18beffd9a16e980000000000000000000cf62f8b01b8402000cf863a443f2f9380000000000000000000c90bf191f83dfd100cb30b6cfee5dc3e00d5715722d2cdee400d39c3b2ff05259900d51f3445816611d00d33730370c9417c00d392e5f2052e68b00d190effd7b6ef0f00d1e86ef5c584d6900cf9d813fc6d15f800cfa4931a7dc162f00cbbbb16319f292300c7964ccb4b7d50000c1952a91f5b80e0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,85212,0xcf25e62432f66f5000000000000000000000000000000000000cd024a53c3fc82d000000000000000000000000000000000000c5ecfe81bffbf7300d5a7721fa8608b700d15710de5a787e800d53964bcb7e2ce400cfedf057e1fe35d00d39ea66ccd5b1d500cf2a712da5d236300d1d2370f22b265a00cd182fb1e1174ca00cf655d9b3c45dc300c7d397eabea6d5200c751f3eb6bd07f800bddd41cf7b8688f000000000000000000000000000000000000cf1f24e19f6eaf7000000000000000000000000000000000000cbf408b2bea0f24000000000000000000000000000000000000c5b89d78810df9300d33612daecd661500d150f0a2441e1cc00d1cd37e9edff19d00cfe4585cb48b46200d1322b3ecec503f00cf23a43c8e7918400cf5a3f3822abbb400cd0fb3cbeb38a0c00cd0b312c15b37f300c7b634fd8b0abfd00c3ef0b0be5aae8000bd8812be2640605⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨463,88249,0xcfd0d4e43ae0bd700cdebfaf46e1080d00cf4d07273ac54b900cd528328f3453c000cda41cc5c23179100cb7cef0ec29341300cbb955e394c00b400c93ab198f74a29d00c92a66ce0b7b61f00c35daeb41c4dc8900c10dae6e3c3a91600b9319fa6befc102⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨318,91359,0xc7a6f1e9eb0256400c7b46cba902ec4c00c7bd47201802e4f00c5039860cd9d8c400c5301849e68f4ee00c549733e6efbf6f6ebd0724295b4017b00bf427fb62401c7400bfaebedc2d5a57700cf9e7e41292104d00cb4679131af815c00cf1aff88fb6303100c9ad63bcf6a1bef00cd4e37fb204b21100c7c34f34c91870800cb3dd95ec4df32600c5598a2bda4fa1000c7661b64a1eee9600bff0fe5049d983f00bf14dc0a23e49bb00b5b3a8259d807e800c7a7fc4a06804dd00c7b5771aabacbc600c7be51803380dc700c504868dfd0722900c531067715f8e5300c54a616b9e658d36ebd0c54513baa95100bf442fdd3bb1b3500bfb06f03450a43900cf0e50b677bffc100cb4724f629fb2e100cd737931d4476cf00c9ae498c399a40900cbb91285ce9d31400c7c45994e49668200c9a80ce42e737c300c55a785909b937500c5ea70e80b9703e00bff2ae77618970100bd767104b3b7d6d00b5b8213c345668e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,93805,0xc3ebd30c2f594f700c3fabf5235940e10000000000000000000c13974bb7b1a71200c16bf3d51e98f190000000000000000000b9c2967ab98e64b00bbb304b5d19eca900cbfb948d03af05600c78b7ab1846e4bf00cb51983a13d8f1d00c5fa2d7fd6eed8a00c98492cb36c239100c50291eb83cbbc100c76f86b5a7bf5da00c18da0676ffcecc00c3c56e57c87776e00bd34f8e62d9f45200bb85a8c5dc8091600b32543a81adeecb0000000000000000000c3f7510390da45000c50321b943889bc0000000000000000000c14360d9784c4de00c175f30b5ba96750000000000000000000b9e1a6c9b4fe25800bbc7423898cd97000cf232eec1548fb700c7937563cc9b2a500cd8355dfe27590d00c7024349c2d74e400cbbdd34c17bba6b00c5085614da39cc100c9a5ad56bb8e97a00c197abbb9575b4300c7041e98e3c468800bd3f40630b2ae5d00bdbf123bc395a2c00b3254e1da019dce⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94809,0xc123e5c27f1a910000000000000000000000000000000000000bd96c5ab9d5c08c000000000000000000000000000000000000b77550c3002d26c00c9298339afc86e200c3cd8dc0bfbc00b00c788490d46a37d700c32516988e148d200c5c182a05d5789a00c12abc5f8d3391a00c3abf24ed4e5efc00bdcaf8fa31e5ca200c10f490e501717900b94634d1aee68c300b7ca4bdf08905d600af2a1ed841b853e000000000000000000000000000000000000c131ff7100d805b000000000000000000000000000000000000bdb166e74ef106f000000000000000000000000000000000000b7afb3ffb678cae00cb55590757a6bdf00c3e01983c22f28c00c9c21590b363e4300c3316d06b47f04300c901decbb70c23c00c138ee741b1537e00c5eaffea625430b00bde62924c998fd500c3374199e3f3fea00b967853224a4b4f00bb06e91e668db1600af82ae769a98b76⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨925,95113,0xc78b33a4f9174e100c11c26f009b4aad00c703b3c9fc7adf900bf694bfdf6d8c3400c5281cd010b4ebc00bd715828ca63a1700c3161e6399891d600bb17474331837b600bf51496770b5ab900b56b3609c65c9aa00b7108692b5259f700ab871a7264be10c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨520,100850,0xb9ccf84d4b0d4a900b9dbff1979b792300b9e5dd90ee9f8e700b713414fd5b3e7800b73e98b5c7be51800b7574ab7741bc296eaf64ddfd910cde000b16d32c351a946300b1e2fc4ebb8d80000c33e06cc84135cd00bdaf878f1975f7500c189f8700a36fdd00bd01520529f9def00bfa6f653b470c2000b9ec96d4b81015100bd751e0bab944c500b766f66f6d9e18700b9a6c55bd84b64c00b31589438ea752600b1947281646922000a9197e82a79bc6a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨305,101746,0xb716417cfa1522800b71e73b5bd2e5eb0000000000000000000b3607cc9292547c00b393777cf2a1fca0000000000000000000ad0d18d8dbaa83f00adeed995dcd017c00bf7fc5986c4995600bb002cffb1887d900bdd830aedd8d7e500b92ffbc2701992500bbfb406cf8f123100b724296d1ab875d00b9c9205ff65f47d00b3b567a05960f5b00b71910c24c118c600af5c4b7c8d10e0500adfd31b12c81ffe00a550b2f3c4eaf51⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,101790,0xb35ac8a03f37f80000000000000000000000000000000000000afda6a611c8fed0000000000000000000000000000000000000a9b74defa054ff600bbcfe4edbc6665900b73355d337271d800bb1dc83e9b6c8c400b56dc7a526a12c500b934d32cb43fc5200b3626c6798d4c4e00b71910abdc3432300b1087960a778d6b00b35c16a40ee5af600ab745f264e2ca9700ab2afa8e789b38b00a16a53a6365fe2c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,101990,0xb91cdd573310ec700b375ea7b5c8f07000b75df7a2cd9e66c00b1bb7629e5d9c9d00b577b431b74747b00afa92a40b90509500b34efb462c1cb4000ad2dd43e1adb81400af867b1135cbcd400a760bef493f3f6800a744e8590205de5009d59a0a98b7b763⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨301,103158,0xabcf3ff4f2ce10f00abde4b7480c76e900abe82d024cdaed600a90b11f3bae999800a935c02968c1a5a00a94e11c458114ca6ea135dad8e93a4e400a3500dd3c26247800a3bd3fbf18b889000b55f150020e1b2500afc5def31c322e200b3a926aaf6a4acf00af0899fea57d2ca00b1be12431074a5500abeee8608a70c8500af7f2d4bcaa874700a95d8050137eb4300aba0775ec20843100a50009e38c7072c00a373e90816997590099ee0c9f6e7abc3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,104119,0xa915b969b47bc0c00a91df3479ddbd900000000000000000000a553b1969d1d1b400a585937172d024b00000000000000000009dfc0b274e7433f009fce18d9a4c6a6b00b1a4e758a06809700ad0d0fb41b4fa7600aff9dc3d786747500ab37b5bd615897300af08f05c6d269ac00a923ae3e73982de00abcfed1e5e7ae6200a5a6cb2a49f9af200a91325376ce65ff00a14452ffd3be1e3009fef7d32ed58aea00973ac9774f86444⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,104230,0xa5580ebd7bd20ef000000000000000000000000000000000000a1c91bd6ccca4d90000000000000000000000000000000000009ba5142f082139f00adf98e711b4a05600a940f6ff451421a00ad300c0f3b6867900a774bd8f993786900ab404edf4eb097400a55fb36979667ce00a91bbe48b16422000a1fe33f5ef3bb4000a555c6f07221b51009d5fdd881ef8ba2009d296702688d69000935c39f2b7dce07⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104369,0xab3425bf95123a700a583feda4b9c9d600a971ec538f7477d00a3c18c1df0edbe500a783e3731232bd900a1a4d50899c895100a551f031e2d3926009f2421e6ec3b1c300a18270b53569fc1009954dd0964e2e6c009946c273d4768ca008f394e427ef9528⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105070,0x9dcfbb9951eca05009dddfd4bb6b40c5009de780eb82007a1009b0d73949ffb87e009b354b7fb83f73a009b4bd1b938e4543009333ba9173f1e5300955e4194da68fa40095c0a6e256a91ce00a7743439cddfae700a1d36188ed29a5400a5baa928a7421fa00a10b97951c45b4800a3c8ee4536b2881009dedcdddd82858d00a18322c0d2a09e1009b59f983edc5a55009da42c2304953d00095ff0f15660a5ff009557de5db38218b008bca57c33da862d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105352,0x9b0d224ad6eba95009b1514522ec8ba600000000000000000009745c6bf92d2ce200977579fd4e5b00300000000000000000008f70bdfbff2a6b10091a4fb25db4d51700a3aa581b83156b2009f0af440778e34300a1f9b85fcedc9da009d3141208a67f2d00a105b25b438be30009b1a87fe642d4e0009dc4e4e5b595f87009794ba98da372f9009b08b6a51b8daef00932b61c2e7eb1c400912aa8f38bb56e30083853d90d65d995⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105152,0x9734a34ca6ef4f40000000000000000000000000000000000009387b1a21c01bcd0000000000000000000000000000000000008b91576fa7774fd009fda738cfc0b631009b28f68e66c1739009f1a0df6b633ec9009954ab9744671d8009d24f0ab854f53600973bd165da102950099fc01b39fc714a0093ba1936ac50191009721d7dacada1c8008dfd0b007526fce008918e4ff09b325a007be74efcafed35d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105442,0x9d0739c92dcf81d0097491be90716166009b371c9106a1c6a0095766c9b363b31e00993df84d365b7f00093521989a498a01009707c4d93aa6262008fab6c331786305009305f03efd29fe70087d6aaec0ac14c5007fc46828b115cb800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107285,0x8f28ca690bc1e97008f386c42da63f53008f41461f3efd50a0089e9c5ed7ffcdfb008b3db370f651a1f008b618c7f6e4d256007f22c9ce93312f20083639725babdcb30083e6cb36c5c76a900991ab7460a8c7ab00935ee7409a4c19c009746185242a1e770091831d3c0886e3e00953d847d633d4b4008f474e08a164c310091deeda9252c12c008b78321eb6ec81d008d6f287693a6c3400851a2e21bb36b910000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109897,0x8b163b92884f4e9008b23e993d431a63000000000000000000085bced0a270304b008723d69d2ea22ba000000000000000000079b6117331d5cb1007f6eac79aab8b7000951afce34070209008f5ba73c2c5e45300933dd5f0d9f22d4008d743e05cf7570100912b429bf164357008b2cfc4b32daf6f008db8abf155e813700874e96ac47888d000897040285f2efd8008122f9b4655bb960000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111768,0x870616108e2e40400000000000000000000000000000000000081cca7f1320f8e100000000000000000000000000000000000075c3b8e26c5844200910c85665c8ae52008b477c0780e0ac8008f2881120db96130089586a5ac6390c7008d1236689f360af008710784b27c104f0089901ef81307f1500832455637d86f4100855c6f70a391bf1007bb6599b71038ab0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113031,0x8bed05a269cdee700872b2ca3ca32ab6008b0cd4a2841b5890085363e4f8aa6f9f0087e830aaa3d72250081dda551c7638700085582a0edd2ebb9007dc79cba88611ba008112f08a71f578100730e0302e32dcf10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 7313517825588994633639151113725662067301257023029598831508015888

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
