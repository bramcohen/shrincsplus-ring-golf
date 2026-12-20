import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,62,30⟩
def factors := Factors.ofNum 4275 5201 4442

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d346b0ea93fffca00d346b0ea93fffca0000000000000000000d546b0ea93fffca00d546b0ea93fffca0000000000000000000d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨53,65538,0xd5d1d25c0c8ad57000000000000000000000000000000000000d72f7344fb1075a000000000000000000000000000000000000d761fdc395901e300d90ee88599bab9300d5074375f15929100d96998feb32b5fe00d55f893462c891200d9e21fb1cc4424500d5d25411e9c0f8a00db408a8dd497b3e00d731161c90ae49b00dba24019188af6b00d76e1dc4c1a9ae500dbbdceb14309d2200d1e462eb49ac516000000000000000000000000000000000000d72343c1c2589ea000000000000000000000000000000000000d77b3d4805d6074000000000000000000000000000000000000d7b9415dcddc16000d5774c458b7e30200d5496aa655e6bef00d5f4e3927dc104e00d5b7c411d2915ad00d74dc7370a27ba300d723961bc0f265a00d7bb3b3df4d872300d77d511de440bf600d91f41486d4c35800d7c8a6c14aeb4ba00d91e7e63912b6d400d306e56457aa6ec⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨150,65538,0xd79fee5e60d298400d7574a52f22b98500d7c48f122a5c67c00d772929466ba9e900d7d96ebf3943b3000d77899a7086f0e200d7cbcb3b1f4207a00d7548d4b328795500d768514cba63bab00d57673983636e5b00d36b314a4383cb200cf7b7faef71d23a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69008,0xd5ee3c5705fb3a800d5f4e61e639796300d5f9466ce80552c00d52bcb358f8797100d543df3294ae8b600d551975aa35554100cf6976a8fa02b5c00d18a4cab2f173bb00d1fe36af5b139b600db86cf73433b83000d75607d1ae1356900db693fa01db36cd00d7375f368af78a200db369070ba817aa00d5fc41aed0ba81a00d9da0418350c72300d55a4c0ae8a8d8e00d9129eb34d702f400d32293b707ac82100d36d9a6fa8147bc00c97c379fb40403f00d5eb268da04bcd000d5f1d054fde828c00d5f630a38255e5400d52974ff708dbfe00d54188fc75b4b4300d54f4124845b7ce00cf5e9bf81dc581500d184df52c0f8a1800d1f8c956ecf501200d914a36aba7c5c700d7541741da31dcc00d90078f00ce036700d73594033dcf1fb00d7ba3225f358ccd00d5f92be56b0b14200d752c2d3141f48a00d557f5d4c9af01b00d588f29b7285fa400d31fdd0ad09d35000cfe3723dc57c61900c96511bab278cfa⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨616,76210,0xd3e9b1af08c31ec00d3f0adfc06dbad10000000000000000000d302362806aebc800d316428224602fd0000000000000000000cd063647c4901e900cf034ad22cb4d2a00d9fee2642d356e200d5afb18010d107c00d9a9528fb207cc100d560191ee4b6c3f00d944214c927b26d00d3f57ea01dccd7900d7afd0ff8e024c200d3236c44003e95400d5a28c0c47059fd00cf69d92e798f25c00cdfde83099d418c00c5c416c54d335680000000000000000000d3e2aff39ca2d3a00d3e9a31ed7de9680000000000000000000d1fa8c320adda9100d3113a7866095ef0000000000000000000cbe405f13258b3900cdf0b66406b6be100d76c14fd08b1a7100d5aa7ec418cd03500d73043ce35002de00d55ba6081a44a1100d5d11874cc9dd8a00d3ee6d8a3b58a9d00d537285f5e2ee7a00d31e5502d5832e700d32e73ffb24cbe900cf5e669a97aabf000cb63819355f2fda00c56d866c18b6eac⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨489,81417,0xd1975c64d8056be000000000000000000000000000000000000cf86f92b27123ad000000000000000000000000000000000000c9b6e8708bcc53e00d7ffe414fcf6a6900d3a61edb356674900d78d82a06e6f76b00d33fc0804b445ba00d716581d53871bc00d19c9b1e01051b900d54db90de4dc17000cfa280c4b5b3e0b00d314ce8d174eff000cb84cc56e9f69da00cb3430a556f34c200c1c2ac9c617bad3000000000000000000000000000000000000d18c9f14f0bb016000000000000000000000000000000000000cf78ba66d009092000000000000000000000000000000000000c9845d1c41969ce00d56e742210ffaa100d39d71925b20ff300d51dd92d46bb47100d3389a50adc3a9300d391a9513e59e1a00d191cddc7dae23300d1e438a4d215c0400cf93f07a84d3f6200cf93c3bd65a097e00cb68add65a0870300c7b206a9363814f00c16928a9d03559f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨433,85643,0xd334a4c69d2ec4b00d1503dfe9a6048200d1c88efdf4f64ec00cfde8fee378de0d00d12b5dc5489446300cf199d44310f38200cf4933ec5b438b000cbed8a57786ab3000cbd9b3143c8cd1b00c734972e3b61f5a00c3eab8d3dd3ba4b00bd2d47474b3ccd7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨298,89467,0xcb4b2e0aa329bd300cb552523574032200cb5bb0a01133c3700c7ae34e098f579500c7f3ff0904550ed00c90de176d0acad37abfe8e55e0ac89dd00c321ceb0e6c2f8500c38155726007aa300d32e2c6c422daab00cde01618929eb9a00d1a60f035a9b6a500cd4394bd095464f00d100880a169bfdb00cb60261f9c4e2d100cdfa58d89aa1c6500c91a7f5c95bd4a400cb2fd81d36dfca300c3bbcbf5f8d340100c309928f4ae117200b9b75ef2e1dc98a00cb4bfefa55971e800cb55f61309ad93600cb5c818fc3a124d00c7afb9ea11b386000c7f584127d131b800c90ea3fb8d0bb397abff217de5928f0300c3235196464059100c382d857bf850b000d18546052d6299600cde11653553a53400d111845320d10cb00cd4443ed078abeb00cf4e3724e4f2a9900cb60f70f4ebb8e600cd4d393f5b1a28500c91b41e1521c50a00c9994ca493b48ac00c3bd4edb5850a0f00c161f31e27f73d400b9bbc793643f7af⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨409,92295,0xc792da0a4ecbea300c79e4fd55cfc1ec0000000000000000000c50f0d3019d606400c53792ecf942b010000000000000000000bd9e9d263e852e200bf900aa5bdfe74000cf87b7d18fc29fc00cb334456ec4a25e00cf0943c6920012d00c9912e80abeee1300cd38c47218fea0700c7a64954cc449d900cb316e7f67916f300c552911cc2da89c00c78c95ef558714f00c11939fe7870d2c00bf7305a91df49c400b72562b399ff75a0000000000000000000c7949355bfa045c00c7a00df5b3f7dbf0000000000000000000c5103a92877bd9f00c538cfe7a152dbd0000000000000000000bd9bef77b70bf3d00bf911269b9957cf00cdf9bd42a47ed1200cb348e3622fb7aa00cd589a53ae31aa500c992da6cc9dbc7e00cb98222a100ac8c00c7a80abfd427bfa00c991b7743e4335500c553d7fcbe142c500c7082c49402adec00c119e257eea76fd00bdf2122cb2e6afd00b715a462f6ca025⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨463,93503,0xc3f17103994434a000000000000000000000000000000000000c16a913284c1f48000000000000000000000000000000000000bb62b11a1fcedaf00cbe1a9ddfc31fd300c777ccfa3102e1400cb428e8005ad0c300c5e5a93de3b59a300c9798b182c7283d00c3fc573e6d5090200c7718e3676b7d2a00c195731070104b600c3e8156ceb26db300bd319d51208ec4600bbca9d40fd5c5d800b3504298b9eea5a000000000000000000000000000000000000c3fe04deab5f11d000000000000000000000000000000000000c1756aa240e8cee000000000000000000000000000000000000bb7572522783cea00cf115127dacf4db00c7809d77fde4ab600cd6e10c8ba710bf00c5f10bd3d6173c600cbac7823473156500c50479fc5935c5f00c9a3676d3f6b4e500c1a067077cf231000c714f5c8621f78700bd3c33d26de9b1700bf043ce394c49d800b348ac083f09cad⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨971,93949,0xcb4a301a13b11f300c3d9350ced9be8900c9b8035a5069f3100c3309fbf15c0ab900c7ff3ecc820f67700c13d1fc879808b300c5ec45ef892fe2900bdeb2f8fd0a202e00c335f69ed71a4c300b9463f711a1871400bb231915111755200af889bcd78c6d6c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨592,99680,0xbd91fe4d8e61a0d00bd9ec06820b50e600bda7217d8486c7a00b9ebd5793855ddc00bb1bbf392af33c500bb314d4fc6c3e5b00b34ee1d3b6ebff400b55435ab64ea2d800b5bd9d8e4521abd00c709c0f698ebe7c00c16c1d1c7a830ba00c54d612e696f14f00bfb81d183a369e000c36b7228b2a306200bdacd6ebde686f700c14668489efbba700bb3efae4818a15c00bd7accd573722e000b5fe1feb2f7fa5200b582bc47b93638d00ad23e246b3c3431⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨318,100804,0xb9f06bc984a76eb00b9fe958ff5ee1390000000000000000000b7428b311aded6c00b76f7e9565df7e50000000000000000000b104f92af6e9b6700b1d9dbe8933996900c34ab79db1f2dbe00bdbc9c5d2ad9d0900c19b0bb8e9ede7400bd0aaea8713a82a00bfbf35d353ff1ac00bb04393d18a952d00bd99635ce423fbc00b78d67af37d012a00bb01eb4ff77b1f100b34875914c1ac1400b3009111e9207ce00a9615653c4dd540⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨375,100962,0xb73c5a5378c81a5000000000000000000000000000000000000b3bbf3057e1ab23000000000000000000000000000000000000adb667b8472708900bf9a1490033e23000bb115d92956f36a00bdfddeda7d683ca00b948975411774d100bd16ca2a76b8c6b00b7431393ded546000bb01bb05ec0cb6100b3eca167d907cac00b74777583275d4800af6be5c089f8a3100af363662d26a95200a58951f24b6dcb2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨455,101191,0xbd0214881f9b43a00b754aa7eb05762c00bb3fe6af56a51f500b598083e4f3902700b95ba298ab83f9a00b38d4062e29971100b73b4ffac8137a300b1215e12402233d00b37ac7b62bf855400ab66ce508ab7d3400ab5dddb777b05cc00a1846ff591cbf1d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,102325,0xafbd0bc78ab96a600afcb1a69e679fe400afd455e4c92691a00ad089af22e9b04800ad31860bb059adb00ad48d69d515e6607aa54d0b49644ef7a00a75d6336e99d06700a7cc755e36dc38f00b946087d39f7aec00b3a7ba1d850537500b78e81e11697f3300b1f33cd43d304e400b5a79fb45c633b300afdaa01de6d57e200b372d0d45f114b400ad57a20de69d08600afa1360317d6e3200a90837a73f88d1800a797d1c59993765009f1b0933967e8a4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,103256,0xad11da26bc35b6600ad19ade7123c2cc0000000000000000000a9599f3acc8afdb00a98a219278244110000000000000000000a312901b573242a00a3ea589a5fc30cc00b59121d9cd2e01400b101bae8730eb6800b3e6b5f19e26dcd00af2dc8a03421a4800b3024ff56aa08da00ad1f212dc5427ca00afccb02818baf9100a9aa69b459e178000ad1989bd0ee324f00a554c38577098c900a5137047a24d5e3009b6c3ce3eb764c4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨351,103375,0xa95bdceb57d3715000000000000000000000000000000000000a5db28648ad8c260000000000000000000000000000000000009fd04738e05780000b1ef208398b2fe100ad3bc426cc7a1c700b12c92a6c65c16e00ab728c04ae3119400af40bc4388e310900a9634968c257d5d00ad21080bb73659e00a707c8ad515327c00a9657fafd76f32d00a17bbfdc9271bde00a150e8641650ba300979b787c647006c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨425,103562,0xaf3648880f6ad9300a98824ad7cc8cd300ad77ca2c8075c5d00a7cad90180a90bb00ab8edd063617b1d00a5b434f3eaad24b00a9615235790702a00a33654aed464aee00a59f2f143bf4579009d7e05d2a53e7f6009d80aa03358594b0093a03eeba65f944⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,104616,0xa1e9f98b180a7c100a1f969113ed05c900a301c6285c89c39009f1ed1a11481119009f4ab399e11d7ef009f63b490a3ef64d7a976b9ac5c42bc4f0099780291d8f10be0099ee44940b1a08800ab86ded659d4b3b00a5e6ef9dd76c85400a9d36407ab0fe5d00a518a485e33b47e00a7e6423975507a900a3053a385e475e700a5a1382443666e1009f7392631d9ca3b00a1ceff40f100870009b1b524302216f30099caacec58fc8290091335a85dcc55f5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,105411,0x9f2f53beb070e9e009f37efcbf27671200000000000000000009b79fc274d8ddad009bae409ffabe2450000000000000000000952f05119c7f3d700970a79d293fc35000a7e0eac7200b2f800a3288efe0b47ba900a71de910cb0d7bc00a1545f05774d87e00a529ae8fd3ae6e7009f3dee7dbf21b0800a304de3738af7ee009bd10719f3fd371009f3abf42e436535009770a15a5ac0a7a0097384fa43351d35008d8f7a1b1203a90⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨328,105393,0x9b8414aba15bf5d0000000000000000000000000000000000009905d663466c0d5000000000000000000000000000000000000930192b8399793100a529bc9f1ca1b4b009f6cdf21af8e7be00a362bab0081508e009da44c185bf15e700a173da4c8ec927e009b8c479bb1bbd6e009f49c2d1b05dbc500992236fd1afb15b009b92ee4e8b17e6200939fd8f6f76da6e00938118acabe474b0089c863b1dfbea03⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105483,0xa177023f3d69015009bc7c97fd153e78009fbe1b9e2b2b384009b06027617c8698009dd1a0863d6249a0097ea6a7f7b96ed9009b965c2d4f57fce009558c631a51e03d0097d8a2db64189a9008fa9cb9d58f6695008fbbb316760808b0085b040a4897bfbb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106154,0x95189125a2f87f4009520dfbb1a04d7d0095266ae7f0a297200914c6259820bfa000917b68469e431c2009195fd90764517200899a3b2ef545abc008bc2711661a511a008d1ead5e19f259a009dd46a48e1d3bbd00991bee720f1e138009d14272d4659e72009742d223e27cd60009b1c05c1973bf3600952a16ba6e83d980097e3284e79149cc0091a6b25b734391900950c9e11f70df19008d45a7d6bc9489d008be7e651419b3440083418c09df28d65⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106397,0x915f3304d71e74a009168b0b05c8c20400000000000000000008dbc8b6c94802c6008df5efd21d7ba390000000000000000000875c1556b7b9c21008943aafc22f9fa8009b1d55b607d12d0009559949f60477450099506892cc1215e00938986f4ac41e7e00975c75f5db889de00916f326a8103a57009530bbe9c1eca9e008f0dc144c3297e90091722bbe26e91470089b3e097ee68acd0089537e46f0f2f37007fac5f00b4b7be4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105809,0x8db4ae3f8fc75960000000000000000000000000000000000008b25d8a08e83d6e00000000000000000000000000000000000083eae6f4729a26b009754e2a7cae6e0400919d24d3383971b0095940f07fa1852f008fd9a322c2e90440093a61a8592472af008dbdb2881152e180091752bbca3ee4b6008b456ddedbdfd94008dc4f72b2b060d80085c2dc9bd7e40cc00852605e253b466b0077a6f054d2ec14b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105696,0x938ce67db7ae384008de0aea1e927ab70091d5d801a23ec94008d12ce194f757b1008fe69f7dcd2dce70089fc7bfa2c79404008da1ea4fbc76bb40087596071f4922570089ca55de47d6d1a00813206f67fe7218007d37a950031dc4d00711cc40eb1bea74⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107014,0x85e89ce27dbaf570087000fbaa8f2fdb008706b798d9def840081d022fa11f4d9c008322e7d53d5287e00833fdf4ebecb4c300778e649b19eb4ae007bd378bdf6f9554007d3f0b4439ec662008fc4443d04a84c4008b106fc4d4a590b008f06bb473e896470089302e56274c16f008d05debf786b3cd00870b4093ff9ed100089a192c891509600083522c0c1738c290085804b27c5d928b007d717a480eaa40a007513bb61fd027c800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109030,0x81f90af746704130083075c11451a4ff00000000000000000007de278f43ab0617007f2c274bee0afeb0000000000000000000732c16244d89b740077e20acafaaf6a7008be6d7a66b48d42008722f8a5fa89bcf008b152427e8cfe3100853db281ce1853900890db345a879aa600830e8ee0ea1c10c0085a8b9757da8814007f5080f201fc60f0081a1f0d9425341800797d68e7f334bbe0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110348,0x7f0606afc75755d0000000000000000000000000000000000007b0e2ec003e56240000000000000000000000000000000000006f357097b5fa26e0087f75dd8fa2e35d00832b50f319e2b4600871b2a351d59868008142d242d08507c008510381db2ea1df007f0ed2d286176aa0081a90ecf43cb584007b459ab48d0ad4e007da2a9f39218e48007520229a5a5d34a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111397,0x83fb0a1ac1fda2d007f2c48e34c209c1008319f88d8f5106d007d3f7e7c292c8cc008109b897163c734007b0407553cb635e007d8d11d76d8b84200771570300ea262b0079563f3e6bf2d57006b71ed9e2c7a38d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 129279610399238083962732431817233810609820496861390819665930874

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
